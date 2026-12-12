/-
  ThreeStateHypercontractivity.lean
  Standalone Init-only Lean 4.36.0 formalization (0 Mathlib, 0 sorryAx,
  0 Classical.choice, 0 Lean.ofReduceBool) of the exact algebraic core of:
  "Local Versus Non-Local Phase Transitions in Optimal Hypercontractivity
   and Exact Logarithmic Sobolev Rigidity on Three-State Markov Chains".
-/

namespace ThreeStateHypercontractivity

/-- Helper: square of any integer is nonnegative. -/
theorem sq_nonneg (x : Int) : 0 <= x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h2 : 0 <= -x := by omega
    have h3 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← h3]
    exact Int.mul_nonneg h2 h2

/-! ### Part 1: Exact Dirichlet Splitting for the Two-Parameter TMV Family Q_{a,c} -/

/-- Theorem 1 (Exact Dirichlet splitting, cleared denominator by 4):
    For Q_{a,c} with nu_c = (1-c, c/2, c/2) and any f = (x, y, z),
    2<f, -Q_{a,c} f> = 2 a c(1-c)(x - (y+z)/2)^2 + (c/2)(y - z)^2. -/
theorem dirichlet_splitting_Qac (a c m x y z : Int) :
    2 * m * a * c * ((x - y) * (x - y) + (x - z) * (x - z))
      + c * (1 - a * m) * (y - z) * (y - z)
    = a * c * m * (2 * x - (y + z)) * (2 * x - (y + z)) + c * (y - z) * (y - z) := by
  have hpar : 2 * ((x - y) * (x - y) + (x - z) * (x - z))
      = (2 * x - (y + z)) * (2 * x - (y + z)) + (y - z) * (y - z) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    have h1 : 2 * (x * (2 * x)) = 4 * (x * x) := by
      have : 2 * (x * (2 * x)) = (2 * 2) * (x * x) := by ac_rfl
      rw [this]; rfl
    have h2 : y * (2 * x) = 2 * (x * y) := by ac_rfl
    have h3 : z * (2 * x) = 2 * (x * z) := by ac_rfl
    have h4 : y * x = x * y := by ac_rfl
    have h5 : z * x = x * z := by ac_rfl
    have h6 : z * y = y * z := by ac_rfl
    have h7 : 2 * (x * (y + z)) = 2 * (x * y) + 2 * (x * z) := by rw [Int.mul_add, Int.mul_add]
    rw [h1, h2, h3, h4, h5, h6]
    omega
  have h1 : 2 * m * a * c * ((x - y) * (x - y) + (x - z) * (x - z))
      = a * c * m * (2 * ((x - y) * (x - y) + (x - z) * (x - z))) := by
    have : 2 * m * a * c = a * c * m * 2 := by ac_rfl
    rw [this, Int.mul_assoc]
  rw [h1, hpar, Int.mul_add]
  have h2 : c * (1 - a * m) * (y - z) * (y - z)
      = c * (y - z) * (y - z) - a * c * m * ((y - z) * (y - z)) := by
    have ha : c * (1 - a * m) = c - a * c * m := by
      rw [Int.mul_sub, Int.mul_one]
      have : c * (a * m) = a * c * m := by ac_rfl
      rw [this]
    rw [ha, Int.mul_assoc, Int.sub_mul, ← Int.mul_assoc]
  rw [h2]
  have h3 : a * c * m * ((2 * x - (y + z)) * (2 * x - (y + z)))
      = a * c * m * (2 * x - (y + z)) * (2 * x - (y + z)) := by
    ac_rfl
  rw [h3]; omega

/-! ### Part 2: Exact 4th-Order Gross q-LSI Polynomial Identities (Theorem 1.3) -/

/-- Theorem 2 (Exact Gross q-LSI polynomial at lower endpoint a = 4/(1+3c),
    cleared denominator by (1+3c)^2, with s = q - 1):
    (1+3c)^2 * P(4/(1+3c); c, 1+s) = -24 (1-c) (3c-1) (s-1)^2. -/
theorem gross_qlsi_lower_endpoint (c s : Int) :
    3 * (1 - c) * (4 * (s - 1) - 2 * (1 + 3 * c) * s) * (4 * (s - 1) - 2 * (1 + 3 * c) * s)
      - 4 * (3 * (1 - c)) * (1 + 3 * c) * ((3 * c - 1) * s * s + 2)
    = -24 * (1 - c) * (3 * c - 1) * (s - 1) * (s - 1) := by
  have hinner :
      (4 * (s - 1) - 2 * (1 + 3 * c) * s) * (4 * (s - 1) - 2 * (1 + 3 * c) * s)
        - 4 * (1 + 3 * c) * ((3 * c - 1) * s * s + 2)
      = -8 * (3 * c - 1) * (s - 1) * (s - 1) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
               Int.mul_one, Int.one_mul, Int.neg_mul, Int.mul_assoc]
    have h1 : c * (s * (c * s)) = c * (c * (s * s)) := by ac_rfl
    have h2 : c * (s * s) = c * (s * s) := rfl
    have h3 : s * (c * s) = c * (s * s) := by ac_rfl
    have h4 : s * c = c * s := by ac_rfl
    have h5 : 2 * (3 * (c * (s * (4 * s)))) = 24 * (c * (s * s)) := by
      have : 2 * (3 * (c * (s * (4 * s)))) = (2 * 3 * 4) * (c * (s * s)) := by ac_rfl
      rw [this]; rfl
    have h6 : 4 * (s * (2 * (3 * (c * s)))) = 24 * (c * (s * s)) := by
      have : 4 * (s * (2 * (3 * (c * s)))) = (4 * 2 * 3) * (c * (s * s)) := by ac_rfl
      rw [this]; rfl
    have h7 : 2 * (3 * (c * (s * (2 * (3 * (c * s)))))) = 36 * (c * (c * (s * s))) := by
      have : 2 * (3 * (c * (s * (2 * (3 * (c * s)))))) = (2 * 3 * 2 * 3) * (c * (c * (s * s))) := by ac_rfl
      rw [this]; rfl
    have h8 : 4 * (3 * (c * (3 * (c * (s * s))))) = 36 * (c * (c * (s * s))) := by
      have : 4 * (3 * (c * (3 * (c * (s * s))))) = (4 * 3 * 3) * (c * (c * (s * s))) := by ac_rfl
      rw [this]; rfl
    have h9 : 4 * (s * (4 * s)) = 16 * (s * s) := by
      have : 4 * (s * (4 * s)) = (4 * 4) * (s * s) := by ac_rfl
      rw [this]; rfl
    have h10 : 4 * (s * (2 * s)) = 8 * (s * s) := by
      have : 4 * (s * (2 * s)) = (4 * 2) * (s * s) := by ac_rfl
      rw [this]; rfl
    have h11 : 2 * (s * (4 * s)) = 8 * (s * s) := by
      have : 2 * (s * (4 * s)) = (2 * 4) * (s * s) := by ac_rfl
      rw [this]; rfl
    have h12 : 2 * (s * (2 * s)) = 4 * (s * s) := by
      have : 2 * (s * (2 * s)) = (2 * 2) * (s * s) := by ac_rfl
      rw [this]; rfl
    have h13 : 2 * (s * (2 * (3 * (c * s)))) = 12 * (c * (s * s)) := by
      have : 2 * (s * (2 * (3 * (c * s)))) = (2 * 2 * 3) * (c * (s * s)) := by ac_rfl
      rw [this]; rfl
    have h14 : 2 * (3 * (c * (s * (2 * s)))) = 12 * (c * (s * s)) := by
      have : 2 * (3 * (c * (s * (2 * s)))) = (2 * 3 * 2) * (c * (s * s)) := by ac_rfl
      rw [this]; rfl
    have h15 : 4 * (3 * (c * (s * s))) = 12 * (c * (s * s)) := by
      have : 4 * (3 * (c * (s * s))) = (4 * 3) * (c * (s * s)) := by ac_rfl
      rw [this]; rfl
    have h16 : 8 * (3 * (c * (s * s))) = 24 * (c * (s * s)) := by
      have : 8 * (3 * (c * (s * s))) = (8 * 3) * (c * (s * s)) := by ac_rfl
      rw [this]; rfl
    have h17 : 8 * (3 * (c * s)) = 24 * (c * s) := by
      have : 8 * (3 * (c * s)) = (8 * 3) * (c * s) := by ac_rfl
      rw [this]; rfl
    have h18 : 2 * (3 * (c * (s * 4))) = 24 * (c * s) := by
      have : 2 * (3 * (c * (s * 4))) = (2 * 3 * 4) * (c * s) := by ac_rfl
      rw [this]; rfl
    have h19 : 4 * (2 * (3 * (c * s))) = 24 * (c * s) := by
      have : 4 * (2 * (3 * (c * s))) = (4 * 2 * 3) * (c * s) := by ac_rfl
      rw [this]; rfl
    have h20 : 4 * (3 * (c * 2)) = 24 * c := by
      have : 4 * (3 * (c * 2)) = (4 * 3 * 2) * c := by ac_rfl
      rw [this]; rfl
    have h21 : 8 * (3 * c) = 24 * c := by
      have : 8 * (3 * c) = (8 * 3) * c := by ac_rfl
      rw [this]; rfl
    have h22 : 4 * (s * 4) = 16 * s := by
      have : 4 * (s * 4) = (4 * 4) * s := by ac_rfl
      rw [this]; rfl
    have h23 : 2 * (s * 4) = 8 * s := by
      have : 2 * (s * 4) = (2 * 4) * s := by ac_rfl
      rw [this]; rfl
    have h24 : 4 * (2 * s) = 8 * s := by
      have : 4 * (2 * s) = (4 * 2) * s := by ac_rfl
      rw [this]; rfl
    rw [h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24]
    omega
  have hl : 3 * (1 - c) * (4 * (s - 1) - 2 * (1 + 3 * c) * s) * (4 * (s - 1) - 2 * (1 + 3 * c) * s)
      - 4 * (3 * (1 - c)) * (1 + 3 * c) * ((3 * c - 1) * s * s + 2)
      = 3 * (1 - c) * ((4 * (s - 1) - 2 * (1 + 3 * c) * s) * (4 * (s - 1) - 2 * (1 + 3 * c) * s)
          - 4 * (1 + 3 * c) * ((3 * c - 1) * s * s + 2)) := by
    have ha : 3 * (1 - c) * (4 * (s - 1) - 2 * (1 + 3 * c) * s) * (4 * (s - 1) - 2 * (1 + 3 * c) * s)
        = 3 * (1 - c) * ((4 * (s - 1) - 2 * (1 + 3 * c) * s) * (4 * (s - 1) - 2 * (1 + 3 * c) * s)) := by
      rw [Int.mul_assoc]
    have hb : 4 * (3 * (1 - c)) * (1 + 3 * c) * ((3 * c - 1) * s * s + 2)
        = 3 * (1 - c) * (4 * (1 + 3 * c) * ((3 * c - 1) * s * s + 2)) := by ac_rfl
    rw [ha, hb, ← Int.mul_sub]
  rw [hl, hinner]
  have h3 : 3 * (1 - c) * (-8 * (3 * c - 1) * (s - 1) * (s - 1))
      = (3 * (-8)) * (1 - c) * (3 * c - 1) * (s - 1) * (s - 1) := by ac_rfl
  rw [h3]; rfl

/-- Theorem 3: Non-positivity of the Gross q-LSI lower endpoint for 1/3 <= c <= 1. -/
theorem gross_qlsi_lower_endpoint_nonpos (cn d s : Int)
    (hc1 : d <= 3 * cn) (hc2 : cn <= d) :
    -24 * (d - cn) * (3 * cn - d) * (s - 1) * (s - 1) <= 0 := by
  have h1 : 0 <= d - cn := by omega
  have h2 : 0 <= 3 * cn - d := by omega
  have h3 : 0 <= (s - 1) * (s - 1) := sq_nonneg (s - 1)
  have h4 : 0 <= 24 * (d - cn) * (3 * cn - d) := Int.mul_nonneg (Int.mul_nonneg (by omega) h1) h2
  have h5 : 0 <= 24 * (d - cn) * (3 * cn - d) * ((s - 1) * (s - 1)) := Int.mul_nonneg h4 h3
  have h6 : -24 * (d - cn) * (3 * cn - d) * (s - 1) * (s - 1)
      = -(24 * (d - cn) * (3 * cn - d) * ((s - 1) * (s - 1))) := by
    have ha : -24 * (d - cn) * (3 * cn - d) * (s - 1) * (s - 1)
        = (-24 * (d - cn) * (3 * cn - d)) * ((s - 1) * (s - 1)) := by ac_rfl
    rw [ha]
    have hb : -24 * (d - cn) * (3 * cn - d) = -(24 * (d - cn) * (3 * cn - d)) := by
      rw [Int.neg_mul, Int.neg_mul]
    rw [hb, Int.neg_mul]
  rw [h6]; omega

/-- Theorem 4 (Exact Gross q-LSI polynomial at upper Markov boundary a = 1/(1-c),
    cleared denominator by (1-c), with s = q - 1):
    (1-c) * P(1/(1-c); c, 1+s) = -((8c - 3)s^2 + 6(2c - 1)s + (8c - 3)). -/
theorem gross_qlsi_upper_boundary (c s : Int) :
    3 * ((s - 1) - 2 * (1 - c) * s) * ((s - 1) - 2 * (1 - c) * s)
      - 4 * c * ((3 * c - 1) * s * s + 2)
    = -((8 * c - 3) * s * s + 6 * (2 * c - 1) * s + (8 * c - 3)) := by
  have hlin : (s - 1) - 2 * (1 - c) * s = (2 * c - 1) * s - 1 := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_assoc]
    omega
  rw [hlin]
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul,
             Int.mul_one, Int.one_mul, Int.mul_assoc]
  have h1 : 3 * (2 * (c * (s * (2 * (c * s))))) = 12 * (c * (c * (s * s))) := by
    have : 3 * (2 * (c * (s * (2 * (c * s))))) = (3 * 2 * 2) * (c * (c * (s * s))) := by ac_rfl
    rw [this]; rfl
  have h2 : 4 * (c * (3 * (c * (s * s)))) = 12 * (c * (c * (s * s))) := by
    have : 4 * (c * (3 * (c * (s * s)))) = (4 * 3) * (c * (c * (s * s))) := by ac_rfl
    rw [this]; rfl
  have h3 : 3 * (2 * (c * (s * s))) = 6 * (c * (s * s)) := by
    have : 3 * (2 * (c * (s * s))) = (3 * 2) * (c * (s * s)) := by ac_rfl
    rw [this]; rfl
  have h4 : 3 * (s * (2 * (c * s))) = 6 * (c * (s * s)) := by
    have : 3 * (s * (2 * (c * s))) = (3 * 2) * (c * (s * s)) := by ac_rfl
    rw [this]; rfl
  have h5 : 3 * (2 * (c * s)) = 6 * (c * s) := by
    have : 3 * (2 * (c * s)) = (3 * 2) * (c * s) := by ac_rfl
    rw [this]; rfl
  have h6 : 6 * (2 * (c * s)) = 12 * (c * s) := by
    have : 6 * (2 * (c * s)) = (6 * 2) * (c * s) := by ac_rfl
    rw [this]; rfl
  have h7 : 4 * (c * 2) = 8 * c := by
    have : 4 * (c * 2) = (4 * 2) * c := by ac_rfl
    rw [this]; rfl
  rw [h1, h2, h3, h4, h5, h6, h7]
  omega

/-- Theorem 5 (Exact SOS decomposition of the upper-boundary Gross q-LSI quadratic):
    (8c - 3)((8c - 3)s^2 + 6(2c - 1)s + (8c - 3)) = ((8c - 3)s + 3(2c - 1))^2 + 4 c(7c - 3). -/
theorem gross_qlsi_upper_sos (c s : Int) :
    (8 * c - 3) * ((8 * c - 3) * s * s + 6 * (2 * c - 1) * s + (8 * c - 3))
    = ((8 * c - 3) * s + 3 * (2 * c - 1)) * ((8 * c - 3) * s + 3 * (2 * c - 1))
      + 4 * c * (7 * c - 3) := by
  have hdisc : (8 * c - 3) * (8 * c - 3) - 9 * ((2 * c - 1) * (2 * c - 1)) = 4 * c * (7 * c - 3) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_assoc]
    have h1 : 8 * (c * (8 * c)) = 64 * (c * c) := by
      have : 8 * (c * (8 * c)) = (8 * 8) * (c * c) := by ac_rfl
      rw [this]; rfl
    have h2 : 8 * (c * 3) = 24 * c := by
      have : 8 * (c * 3) = (8 * 3) * c := by ac_rfl
      rw [this]; rfl
    have h3 : 3 * (8 * c) = 24 * c := by
      have : 3 * (8 * c) = (3 * 8) * c := by ac_rfl
      rw [this]; rfl
    have h4 : 9 * (2 * (c * (2 * c))) = 36 * (c * c) := by
      have : 9 * (2 * (c * (2 * c))) = (9 * 2 * 2) * (c * c) := by ac_rfl
      rw [this]; rfl
    have h5 : 9 * (2 * c) = 18 * c := by
      have : 9 * (2 * c) = (9 * 2) * c := by ac_rfl
      rw [this]; rfl
    have h6 : 4 * (c * (7 * c)) = 28 * (c * c) := by
      have : 4 * (c * (7 * c)) = (4 * 7) * (c * c) := by ac_rfl
      rw [this]; rfl
    have h7 : 4 * (c * 3) = 12 * c := by
      have : 4 * (c * 3) = (4 * 3) * c := by ac_rfl
      rw [this]; rfl
    rw [h1, h2, h3, h4, h5, h6, h7]; omega
  have hr : ((8 * c - 3) * s + 3 * (2 * c - 1)) * ((8 * c - 3) * s + 3 * (2 * c - 1))
      = (8 * c - 3) * ((8 * c - 3) * s * s) + (8 * c - 3) * (6 * (2 * c - 1) * s)
        + 9 * ((2 * c - 1) * (2 * c - 1)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : ((8 * c - 3) * s) * ((8 * c - 3) * s) = (8 * c - 3) * ((8 * c - 3) * s * s) := by ac_rfl
    have h2 : ((8 * c - 3) * s) * (3 * (2 * c - 1)) + (3 * (2 * c - 1)) * ((8 * c - 3) * s)
        = (8 * c - 3) * (6 * (2 * c - 1) * s) := by
      have ha : ((8 * c - 3) * s) * (3 * (2 * c - 1)) = 3 * ((8 * c - 3) * (2 * c - 1) * s) := by ac_rfl
      have hb : (3 * (2 * c - 1)) * ((8 * c - 3) * s) = 3 * ((8 * c - 3) * (2 * c - 1) * s) := by ac_rfl
      have hc : (8 * c - 3) * (6 * (2 * c - 1) * s) = 6 * ((8 * c - 3) * (2 * c - 1) * s) := by ac_rfl
      rw [ha, hb, hc]; omega
    have h3 : (3 * (2 * c - 1)) * (3 * (2 * c - 1)) = 9 * ((2 * c - 1) * (2 * c - 1)) := by
      have : (3 * (2 * c - 1)) * (3 * (2 * c - 1)) = (3 * 3) * ((2 * c - 1) * (2 * c - 1)) := by ac_rfl
      rw [this]; rfl
    rw [h1, h3]; omega
  rw [hr, Int.mul_add, Int.mul_add]
  omega

/-- Theorem 6: Positivity of the SOS form for c = cn/d >= 3/7 (d > 0). -/
theorem gross_qlsi_upper_sos_nonneg (cn d s : Int) (hd : 0 < d) (hc : 3 * d <= 7 * cn) :
    0 <= ((8 * cn - 3 * d) * s + 3 * (2 * cn - d)) * ((8 * cn - 3 * d) * s + 3 * (2 * cn - d))
         + 4 * cn * (7 * cn - 3 * d) := by
  have hsq : 0 <= ((8 * cn - 3 * d) * s + 3 * (2 * cn - d)) * ((8 * cn - 3 * d) * s + 3 * (2 * cn - d)) :=
    sq_nonneg _
  have hcn : 0 <= cn := by omega
  have h7 : 0 <= 7 * cn - 3 * d := by omega
  have hrem : 0 <= 4 * cn * (7 * cn - 3 * d) := Int.mul_nonneg (Int.mul_nonneg (by omega) hcn) h7
  omega

/-- Theorem 7: Exact corner vanishing at c = 3/7, s = 1 (q = 2). -/
theorem gross_qlsi_corner_c37 :
    ((8 * 3 - 3 * 7) * 1 * 1 + 6 * (2 * 3 - 7) * 1 + (8 * 3 - 3 * 7) : Int) = 0 := by
  decide

/-! ### Part 3: Local Discriminant Collapse and Never-Sharp Obstruction -/

/-- Theorem 8: Exact cancellation of cp in the q = 2 local discriminant numerator. -/
theorem local_disc_q2_collapse (c p : Int) :
    (3 - p + 3 * c * (p - 1)) - 3 * (1 - c) * (2 - p) = 2 * p + 3 * c - 3 := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.mul_assoc]
  have h1 : 3 * (c * 2) = 6 * c := by
    have : 3 * (c * 2) = (3 * 2) * c := by ac_rfl
    rw [this]; rfl
  rw [h1]; omega

/-- Theorem 9: Exact M = 1/(1-c) equivalence (cleared by M with M*(1-c) = 1). -/
theorem local_disc_M_num_den (M c p : Int) (hM : M * (1 - c) = 1) :
    M * (2 * p + 3 * c - 3) = 2 * M * p - 3 ∧
    M * (3 - p + 3 * c * (p - 1)) = 2 * M * p - 3 * (p - 1) := by
  have hMc : M * c = M - 1 := by
    rw [Int.mul_sub, Int.mul_one] at hM; omega
  constructor
  · rw [Int.mul_sub, Int.mul_add]
    have h1 : M * (2 * p) = 2 * M * p := by ac_rfl
    have h2 : M * (3 * c) = 3 * (M * c) := by ac_rfl
    rw [h1, h2, hMc]; omega
  · rw [Int.mul_add, Int.mul_sub]
    have h1 : M * (3 * c * (p - 1)) = 3 * (M * c) * (p - 1) := by ac_rfl
    rw [h1, hMc]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.mul_assoc]
    have h2 : M * 3 = 3 * M := by ac_rfl
    rw [h2]; omega

/-- Theorem 10: Exact never-sharp square identity (cleared by r^2):
    r^2 * ((1 - ra)^2 - (1 - r^2)*(1 - ra^2/r^2)) = (r^2 - ra)^2 >= 0. -/
theorem never_sharp_square_identity (r ra : Int) :
    r * r * ((1 - ra) * (1 - ra)) - (1 - r * r) * (r * r - ra * ra)
    = (r * r - ra) * (r * r - ra) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_assoc]
  have h1 : r * (r * (ra * ra)) = r * (r * (ra * ra)) := rfl
  have h2 : ra * (r * r) = r * (r * ra) := by ac_rfl
  rw [h2]; omega

theorem never_sharp_square_nonneg (r ra : Int) :
    0 <= r * r * ((1 - ra) * (1 - ra)) - (1 - r * r) * (r * r - ra * ra) := by
  rw [never_sharp_square_identity]
  exact sq_nonneg _

/-! ### Part 4: Entropy Chain-Rule & Quadratic-Completion Proof Core (Theorem 1.2) -/

/-- Theorem 11 (Quadratic completion discriminant, cleared by 3):
    For A = 6 a c m s^2 + 8 c, B = 6 a c m s + 8 c, C = 6 a c m + 8 c,
    A * C - B^2 = 48 a c^2 m (s - 1)^2. -/
theorem quadratic_completion_disc (a c m s : Int) :
    (6 * a * c * m * (s * s) + 8 * c) * (6 * a * c * m + 8 * c)
      - (6 * a * c * m * s + 8 * c) * (6 * a * c * m * s + 8 * c)
    = 48 * a * (c * c) * m * ((s - 1) * (s - 1)) := by
  let K := 6 * a * c * m
  have hLHS : (K * (s * s) + 8 * c) * (K + 8 * c) - (K * s + 8 * c) * (K * s + 8 * c)
      = 8 * c * K * ((s - 1) * (s - 1)) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
               Int.mul_one, Int.one_mul, Int.mul_assoc]
    have h1 : K * (s * (s * K)) = K * (s * (K * s)) := by ac_rfl
    have h2 : K * (s * (s * (8 * c))) = 8 * (c * (K * (s * s))) := by ac_rfl
    have h3 : K * (s * (8 * c)) = 8 * (c * (K * s)) := by ac_rfl
    have h4 : 8 * (c * (K * (s * 1))) = 8 * (c * (K * s)) := by rw [Int.mul_one]
    rw [h1, h2, h3]; omega
  change (K * (s * s) + 8 * c) * (K + 8 * c) - (K * s + 8 * c) * (K * s + 8 * c)
      = 48 * a * (c * c) * m * ((s - 1) * (s - 1))
  rw [hLHS]
  have hK : 8 * c * K = 48 * a * (c * c) * m := by
    show 8 * c * (6 * a * c * m) = 48 * a * (c * c) * m
    have : 8 * c * (6 * a * c * m) = (8 * 6) * a * (c * c) * m := by ac_rfl
    rw [this]; rfl
  rw [hK]

/-- Theorem 12 (Exact threshold equivalence for kappa(a,c) >= 1):
    4a >= 3a(1-c) + 4 ↔ a(1+3c) >= 4. -/
theorem kappa_threshold_equiv (a c : Int) :
    4 * a >= 3 * a * (1 - c) + 4 ↔ a * (1 + 3 * c) >= 4 := by
  have h1 : 4 * a - 3 * a * (1 - c) = a * (1 + 3 * c) := by
    simp only [Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_assoc]
    have : 3 * (a * c) = a * (3 * c) := by ac_rfl
    omega
  constructor <;> intro h <;> omega

/-- Theorem 13 (Exact derivative positivity identity for s >= 1, u >= 1):
    s(u*s - 1) = u(s - 1)^2 + s(u - 1) + u(s - 1). -/
theorem derivative_s_ge_1_identity (u s : Int) :
    s * (u * s - 1) = u * ((s - 1) * (s - 1)) + s * (u - 1) + u * (s - 1) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
  have h1 : s * (u * s) = u * (s * s) := by ac_rfl
  have h2 : s * u = u * s := by ac_rfl
  rw [h1, h2]; omega

theorem derivative_s_ge_1_ge (u s : Int) (hu : 1 <= u) (hs : 1 <= s) :
    u * ((s - 1) * (s - 1)) <= s * (u * s - 1) := by
  rw [derivative_s_ge_1_identity]
  have h1 : 0 <= s * (u - 1) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 <= u * (s - 1) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- Theorem 14 (Exact 2-point symmetric slack polynomial factorization):
    (u + 1)^2 (6 - u^2) - 20 = (u - 1)(14 + 2u - 3u^2 - u^3). -/
theorem psi_poly_factorization (u : Int) :
    (u + 1) * (u + 1) * (6 - u * u) - 20
    = (u - 1) * (14 + 2 * u - 3 * u * u - u * u * u) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
             Int.mul_one, Int.one_mul, Int.mul_assoc]
  have h1 : u * (u * 6) = 6 * (u * u) := by ac_rfl
  have h2 : u * 6 = 6 * u := by ac_rfl
  have h3 : u * (2 * u) = 2 * (u * u) := by ac_rfl
  have h4 : u * (3 * (u * u)) = 3 * (u * (u * u)) := by ac_rfl
  have h5 : u * 14 = 14 * u := by ac_rfl
  rw [h1, h2, h3, h4, h5]; omega

/-- Theorem 15 (Constructive positivity of 14 + 2u - 3u^2 - u^3 on u in [1, 3/2],
    covering [1, sqrt(2)] since sqrt(2) < 3/2). -/
theorem psi_poly_positive_on_1_to_3_2 (n d : Int) (hd : 0 < d) (hlo : d <= n) (hhi : 2 * n <= 3 * d) :
    0 < 14 * d * d * d + 2 * n * d * d - 3 * n * n * d - n * n * n := by
  have hn : 0 < n := by omega
  have hd2 : 0 < d * d := Int.mul_pos hd hd
  have hd3 : 0 < d * d * d := Int.mul_pos hd2 hd
  have h2n2 : (2 * n) * (2 * n) <= (3 * d) * (3 * d) :=
    Int.mul_le_mul hhi hhi (by omega) (by omega)
  have h4n2 : 4 * (n * n) <= 9 * (d * d) := by
    have ha : (2 * n) * (2 * n) = 4 * (n * n) := by
      have : (2 * n) * (2 * n) = (2 * 2) * (n * n) := by ac_rfl
      rw [this]; rfl
    have hb : (3 * d) * (3 * d) = 9 * (d * d) := by
      have : (3 * d) * (3 * d) = (3 * 3) * (d * d) := by ac_rfl
      rw [this]; rfl
    rw [← ha, ← hb]; exact h2n2
  have h24 : 24 * (n * n * d) <= 54 * (d * d * d) := by
    have hmul := Int.mul_le_mul_of_nonneg_right h4n2 (by omega : 0 <= 6 * d)
    have ha : 4 * (n * n) * (6 * d) = 24 * (n * n * d) := by
      have : 4 * (n * n) * (6 * d) = (4 * 6) * (n * n * d) := by ac_rfl
      rw [this]; rfl
    have hb : 9 * (d * d) * (6 * d) = 54 * (d * d * d) := by
      have : 9 * (d * d) * (6 * d) = (9 * 6) * (d * d * d) := by ac_rfl
      rw [this]; rfl
    rw [← ha, ← hb]; exact hmul
  have h3d2_nn : 0 <= (3 * d) * (3 * d) := sq_nonneg (3 * d)
  have h8n3 : 8 * (n * n * n) <= 27 * (d * d * d) := by
    have hmul := Int.mul_le_mul h2n2 hhi (by omega) h3d2_nn
    have ha : (2 * n) * (2 * n) * (2 * n) = 8 * (n * n * n) := by
      have : (2 * n) * (2 * n) * (2 * n) = (2 * 2 * 2) * (n * n * n) := by ac_rfl
      rw [this]; rfl
    have hb : (3 * d) * (3 * d) * (3 * d) = 27 * (d * d * d) := by
      have : (3 * d) * (3 * d) * (3 * d) = (3 * 3 * 3) * (d * d * d) := by ac_rfl
      rw [this]; rfl
    rw [← ha, ← hb]; exact hmul
  have h16 : 16 * (d * d * d) <= 16 * (n * d * d) := by
    have hmul := Int.mul_le_mul_of_nonneg_right hlo (by omega : 0 <= 16 * (d * d))
    have ha : d * (16 * (d * d)) = 16 * (d * d * d) := by ac_rfl
    have hb : n * (16 * (d * d)) = 16 * (n * d * d) := by ac_rfl
    rw [← ha, ← hb]; exact hmul
  have h8pos : 0 < 8 * (14 * d * d * d + 2 * n * d * d - 3 * n * n * d - n * n * n) := by
    have hexp : 8 * (14 * d * d * d + 2 * n * d * d - 3 * n * n * d - n * n * n)
        = 112 * (d * d * d) + 16 * (n * d * d) - 24 * (n * n * d) - 8 * (n * n * n) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
      have h1 : 8 * (14 * d * d * d) = 112 * (d * d * d) := by
        have : 8 * (14 * d * d * d) = (8 * 14) * (d * d * d) := by ac_rfl
        rw [this]; rfl
      have h2 : 8 * (2 * n * d * d) = 16 * (n * d * d) := by
        have : 8 * (2 * n * d * d) = (8 * 2) * (n * d * d) := by ac_rfl
        rw [this]; rfl
      have h3 : 8 * (3 * n * n * d) = 24 * (n * n * d) := by
        have : 8 * (3 * n * n * d) = (8 * 3) * (n * n * d) := by ac_rfl
        rw [this]; rfl
      rw [h1, h2, h3]
    rw [hexp]; omega
  omega

/-! ### Part 5: L'Hopital Monotone Rule Derivative Identities (Theorem 1.1) -/

/-- Theorem 16: Exact cancellation of theta in the numerator of f'(theta) for a_loc(c, p). -/
theorem lhopital_loc_numerator_collapse (M th : Int) :
    2 * M * (2 * M + (2 * M - 3) * th) - (2 * M - 3) * (2 * M - 3 + 2 * M * th)
    = 3 * (4 * M - 3) := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  have h1 : 2 * (M * (2 * (M * th))) = 4 * (M * (M * th)) := by
    have : 2 * (M * (2 * (M * th))) = (2 * 2) * (M * (M * th)) := by ac_rfl
    rw [this]; rfl
  have h2 : 2 * (M * (3 * th)) = 6 * (M * th) := by
    have : 2 * (M * (3 * th)) = (2 * 3) * (M * th) := by ac_rfl
    rw [this]; rfl
  have h3 : 3 * (2 * (M * th)) = 6 * (M * th) := by
    have : 3 * (2 * (M * th)) = (3 * 2) * (M * th) := by ac_rfl
    rw [this]; rfl
  have h4 : 2 * (M * (2 * M)) = 4 * (M * M) := by
    have : 2 * (M * (2 * M)) = (2 * 2) * (M * M) := by ac_rfl
    rw [this]; rfl
  have h5 : 2 * (M * 3) = 6 * M := by
    have : 2 * (M * 3) = (2 * 3) * M := by ac_rfl
    rw [this]; rfl
  have h6 : 3 * (2 * M) = 6 * M := by
    have : 3 * (2 * M) = (3 * 2) * M := by ac_rfl
    rw [this]; rfl
  have h7 : 3 * (4 * M) = 12 * M := by
    have : 3 * (4 * M) = (3 * 4) * M := by ac_rfl
    rw [this]; rfl
  rw [h1, h2, h3, h4, h5, h6, h7]; omega

/-- Theorem 17: Exact substitution identity for a_nl(c, p): (1 + th)^2 - (1 - th)^2 = 4 th. -/
theorem lhopital_nl_substitution (th : Int) :
    (1 + th) * (1 + th) - (1 - th) * (1 - th) = 4 * th := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
  omega

/-! ### Part 6: Universal Kurtosis Law and Non-Odd Branch (Theorem 1.4) -/

/-- Theorem 18: Universal local LSI threshold equivalence in terms of kurtosis k4:
    2(a - 1)(k4 + 3) >= 6(k4 - 1) ↔ a(k4 + 3) >= 4 k4. -/
theorem universal_aloc_kurtosis_equiv (a k4 : Int) :
    2 * (a - 1) * (k4 + 3) >= 6 * (k4 - 1) ↔ a * (k4 + 3) >= 4 * k4 := by
  have h1 : 2 * (a - 1) * (k4 + 3) - 6 * (k4 - 1) = 2 * (a * (k4 + 3) - 4 * k4) := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.mul_assoc]
    have ha : 2 * (a * 3) = 6 * a := by
      have : 2 * (a * 3) = (2 * 3) * a := by ac_rfl
      rw [this]; rfl
    have hb : 2 * (4 * k4) = 8 * k4 := by
      have : 2 * (4 * k4) = (2 * 4) * k4 := by ac_rfl
      rw [this]; rfl
    rw [ha, hb]; omega
  constructor <;> intro h <;> omega

/-- Theorem 19 (Universal strict upper bound k4^{no}(c) < 2 < 3 for all c in (1/2, 1)):
    Exact SOS identity: 7 * (2c(2-c) - (14c - 9c^2 - 4)) = (7c - 5)^2 + 3. -/
theorem nonodd_kurtosis_lt_two_sos (c : Int) :
    7 * (2 * c * (2 - c) - (14 * c - 9 * c * c - 4))
    = (7 * c - 5) * (7 * c - 5) + 3 := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  have h1 : 7 * (c * (7 * c)) = 49 * (c * c) := by
    have : 7 * (c * (7 * c)) = (7 * 7) * (c * c) := by ac_rfl
    rw [this]; rfl
  have h2 : 7 * (c * 5) = 35 * c := by
    have : 7 * (c * 5) = (7 * 5) * c := by ac_rfl
    rw [this]; rfl
  have h3 : 5 * (7 * c) = 35 * c := by
    have : 5 * (7 * c) = (5 * 7) * c := by ac_rfl
    rw [this]; rfl
  have h4 : 7 * (2 * (c * 2)) = 28 * c := by
    have : 7 * (2 * (c * 2)) = (7 * 2 * 2) * c := by ac_rfl
    rw [this]; rfl
  have h5 : 7 * (2 * (c * c)) = 14 * (c * c) := by
    have : 7 * (2 * (c * c)) = (7 * 2) * (c * c) := by ac_rfl
    rw [this]; rfl
  have h6 : 7 * (14 * c) = 98 * c := by
    have : 7 * (14 * c) = (7 * 14) * c := by ac_rfl
    rw [this]; rfl
  have h7 : 7 * (9 * (c * c)) = 63 * (c * c) := by
    have : 7 * (9 * (c * c)) = (7 * 9) * (c * c) := by ac_rfl
    rw [this]; rfl
  rw [h1, h2, h3, h4, h5, h6, h7]; omega

/-- Theorem 20: Positivity of cleared-denominator 2 - k4^{no}(cn/d) for any cn, d > 0. -/
theorem nonodd_kurtosis_lt_two_pos (cn d : Int) (hd : 0 < d) :
    0 < 2 * cn * (2 * d - cn) - (14 * cn * d - 9 * cn * cn - 4 * d * d) := by
  have hsos : 7 * (2 * cn * (2 * d - cn) - (14 * cn * d - 9 * cn * cn - 4 * d * d))
      = (7 * cn - 5 * d) * (7 * cn - 5 * d) + 3 * (d * d) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    have h1 : 7 * (cn * (7 * cn)) = 49 * (cn * cn) := by
      have : 7 * (cn * (7 * cn)) = (7 * 7) * (cn * cn) := by ac_rfl
      rw [this]; rfl
    have h2 : 5 * (d * (5 * d)) = 25 * (d * d) := by
      have : 5 * (d * (5 * d)) = (5 * 5) * (d * d) := by ac_rfl
      rw [this]; rfl
    have h3 : 7 * (cn * (5 * d)) = 35 * (cn * d) := by
      have : 7 * (cn * (5 * d)) = (7 * 5) * (cn * d) := by ac_rfl
      rw [this]; rfl
    have h4 : 5 * (d * (7 * cn)) = 35 * (cn * d) := by
      have : 5 * (d * (7 * cn)) = (5 * 7) * (cn * d) := by ac_rfl
      rw [this]; rfl
    have h5 : 7 * (2 * (cn * (2 * d))) = 28 * (cn * d) := by
      have : 7 * (2 * (cn * (2 * d))) = (7 * 2 * 2) * (cn * d) := by ac_rfl
      rw [this]; rfl
    have h6 : 7 * (2 * (cn * cn)) = 14 * (cn * cn) := by
      have : 7 * (2 * (cn * cn)) = (7 * 2) * (cn * cn) := by ac_rfl
      rw [this]; rfl
    have h7 : 7 * (14 * (cn * d)) = 98 * (cn * d) := by
      have : 7 * (14 * (cn * d)) = (7 * 14) * (cn * d) := by ac_rfl
      rw [this]; rfl
    have h8 : 7 * (9 * (cn * cn)) = 63 * (cn * cn) := by
      have : 7 * (9 * (cn * cn)) = (7 * 9) * (cn * cn) := by ac_rfl
      rw [this]; rfl
    have h9 : 7 * (4 * (d * d)) = 28 * (d * d) := by
      have : 7 * (4 * (d * d)) = (7 * 4) * (d * d) := by ac_rfl
      rw [this]; rfl
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]; omega
  have hsq : 0 <= (7 * cn - 5 * d) * (7 * cn - 5 * d) := sq_nonneg _
  have hd2 : 0 < d * d := Int.mul_pos hd hd
  omega

/-- Theorem 21 (Exact rational non-odd TMV impossibility witness at t = 23/40, c = 3187/3200):
    Proves TMV (E[h1] = 0, E[h1^3] = 0), 2*Q_{01}(a_max) = 3187/680 < 5, and
    3^5 = 243 < 3200/13 = 1/(1-c) (hence e^5 < 1/(1-c), forcing rho_LS < 1 for ALL a <= a_max!). -/
theorem nonodd_impossibility_witness_23_40 :
    (1600 + 3 * 23 * 23 = 3187) ∧
    (3 * 23 * 23 < 1600) ∧
    (26 * 3187 + 3187 * 1827 + 3187 * (-1853) = 0) ∧
    (26 * (3187 * 3187 * 3187) + 3187 * (1827 * 1827 * 1827) + 3187 * ((-1853) * (-1853) * (-1853)) = 0) ∧
    (3187 < 5 * 680) ∧
    (3 ^ 5 * 13 < 3200) := by
  refine ⟨rfl, by omega, rfl, rfl, by omega, by omega⟩

/-- Theorem 22 (Exact rational non-odd TMV witness at t = 1/2, c = 7/8, k4 = 29/21, a_loc = 29/23 < 13/10 < 5/2). -/
theorem nonodd_witness_t_half :
    (2 * 7 + 7 * 3 + 7 * (-5) = 0) ∧
    (2 * (7 * 7 * 7) + 7 * (3 * 3 * 3) + 7 * ((-5) * (-5) * (-5)) = 0) ∧
    (2 * 49 + 7 * 9 + 7 * 25 = 336) ∧
    (2 * 2401 + 7 * 81 + 7 * 625 = 9744) ∧
    (16 * 9744 * 21 = 29 * 336 * 336) ∧
    (29 * 10 < 13 * 23) ∧ (13 * 2 < 5 * 10) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega⟩

/-- Theorem 23: Exact phase-diagram ordering witness
    1/3 < 3/7 < 1/2 < 4/5 < 8087/10000 < 81/100 < 8114/10000 < 99/100 < 1. -/
theorem phase_diagram_ordering :
    (1 * 7 < 3 * 3) ∧
    (3 * 2 < 7 * 1) ∧
    (1 * 5 < 2 * 4) ∧
    (4 * 10000 < 5 * 8087) ∧
    (8087 * 100 < 10000 * 81) ∧
    (81 * 10000 < 100 * 8114) ∧
    (8114 * 100 < 10000 * 99) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Theorem 24: Exact denominator identity for H_loc(c, theta) - 1 in s = (1 - theta)/(1 + theta):
    2M(2M-3) * 2(1 + s^2) + (4M^2 + (2M-3)^2)*(1 - s^2) = (4M - 3)^2 - 9 s^2. -/
theorem hloc_s_denominator_collapse (M s : Int) :
    2 * M * (2 * M - 3) * (2 * (1 + s * s)) + (4 * M * M + (2 * M - 3) * (2 * M - 3)) * (1 - s * s)
    = (4 * M - 3) * (4 * M - 3) - 9 * (s * s) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.mul_assoc]
  have h1 : 2 * (M * (2 * (M * 2))) = 8 * (M * M) := by
    have : 2 * (M * (2 * (M * 2))) = (2 * 2 * 2) * (M * M) := by ac_rfl
    rw [this]; rfl
  have h2 : 2 * (M * (2 * (M * (2 * (s * s))))) = 8 * (M * (M * (s * s))) := by
    have : 2 * (M * (2 * (M * (2 * (s * s))))) = (2 * 2 * 2) * (M * (M * (s * s))) := by ac_rfl
    rw [this]; rfl
  have h3 : 2 * (M * (3 * 2)) = 12 * M := by
    have : 2 * (M * (3 * 2)) = (2 * 3 * 2) * M := by ac_rfl
    rw [this]; rfl
  have h4 : 2 * (M * (3 * (2 * (s * s)))) = 12 * (M * (s * s)) := by
    have : 2 * (M * (3 * (2 * (s * s)))) = (2 * 3 * 2) * (M * (s * s)) := by ac_rfl
    rw [this]; rfl
  have h5 : 2 * (M * (2 * M)) = 4 * (M * M) := by
    have : 2 * (M * (2 * M)) = (2 * 2) * (M * M) := by ac_rfl
    rw [this]; rfl
  have h6 : 2 * (M * (2 * (M * (s * s)))) = 4 * (M * (M * (s * s))) := by
    have : 2 * (M * (2 * (M * (s * s)))) = (2 * 2) * (M * (M * (s * s))) := by ac_rfl
    rw [this]; rfl
  have h7 : 2 * (M * 3) = 6 * M := by
    have : 2 * (M * 3) = (2 * 3) * M := by ac_rfl
    rw [this]; rfl
  have h8 : 2 * (M * (3 * (s * s))) = 6 * (M * (s * s)) := by
    have : 2 * (M * (3 * (s * s))) = (2 * 3) * (M * (s * s)) := by ac_rfl
    rw [this]; rfl
  have h9 : 3 * (2 * M) = 6 * M := by
    have : 3 * (2 * M) = (3 * 2) * M := by ac_rfl
    rw [this]; rfl
  have h10 : 3 * (2 * (M * (s * s))) = 6 * (M * (s * s)) := by
    have : 3 * (2 * (M * (s * s))) = (3 * 2) * (M * (s * s)) := by ac_rfl
    rw [this]; rfl
  have h11 : 4 * (M * (4 * M)) = 16 * (M * M) := by
    have : 4 * (M * (4 * M)) = (4 * 4) * (M * M) := by ac_rfl
    rw [this]; rfl
  have h12 : 4 * (M * 3) = 12 * M := by
    have : 4 * (M * 3) = (4 * 3) * M := by ac_rfl
    rw [this]; rfl
  have h13 : 3 * (4 * M) = 12 * M := by
    have : 3 * (4 * M) = (3 * 4) * M := by ac_rfl
    rw [this]; rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]; omega

/-- Theorem 25: Exact Dirichlet scaling monotonicity for subcritical LSI constant:
    if 0 < a <= b and 0 <= D1, 0 <= D2 then a*(b*D1 + D2) <= b*(a*D1 + D2). -/
theorem subcritical_lsi_dirichlet_scaling (a b D1 D2 : Int)
    (hab : a <= b) (hD2 : 0 <= D2) :
    a * (b * D1 + D2) <= b * (a * D1 + D2) := by
  rw [Int.mul_add, Int.mul_add]
  have h1 : a * (b * D1) = b * (a * D1) := by ac_rfl
  have h2 : a * D2 <= b * D2 := Int.mul_le_mul_of_nonneg_right hab hD2
  rw [h1]; omega

/-! ### Part 7: Universal Fifth-Order Obstruction & Generalized-Binomial r-LSI Dominance -/

/-- Theorem 26 (Universal fifth-order obstruction exact SOS identity):
    6*(k4 - 1)^2 - 10*(k4 - 1)*(k4 + 3) + 5*(k4 + 3)^2 = (k4 - 1)^2 + 80 > 0. -/
theorem fifth_order_obstruction_sos (k4 : Int) :
    6 * ((k4 - 1) * (k4 - 1)) - 10 * ((k4 - 1) * (k4 + 3)) + 5 * ((k4 + 3) * (k4 + 3))
    = (k4 - 1) * (k4 - 1) + 80 := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
  have h2 : 10 * (k4 * 3) = 30 * k4 := by
    have : 10 * (k4 * 3) = (10 * 3) * k4 := by ac_rfl
    rw [this]; rfl
  have h3 : 5 * (k4 * 3) = 15 * k4 := by
    have : 5 * (k4 * 3) = (5 * 3) * k4 := by ac_rfl
    rw [this]; rfl
  have h4 : 5 * (3 * k4) = 15 * k4 := by
    have : 5 * (3 * k4) = (5 * 3) * k4 := by ac_rfl
    rw [this]; rfl
  rw [h2, h3, h4]; omega

/-- Helper: symmetric fifth-power binomial sum (a+b)^5 + (a-b)^5 = 2a(a^4 + 10 a^2 b^2 + 5 b^4). -/
private theorem sym_fifth_sum (a b : Int) :
    (a + b) * (a + b) * (a + b) * (a + b) * (a + b)
      + (a - b) * (a - b) * (a - b) * (a - b) * (a - b)
    = 2 * a * (a * a * a * a + 10 * (a * a) * (b * b) + 5 * (b * b) * (b * b)) := by
  have hsq : ∀ (P Q : Int), (P + 2 * Q) * (P + 2 * Q) = P * P + 4 * (P * Q) + 4 * (Q * Q) := by
    intro P Q
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
    have h1 : Q * P = P * Q := by ac_rfl
    have h2 : P * (2 * Q) = 2 * (P * Q) := by ac_rfl
    have h3 : 2 * (Q * (2 * Q)) = 4 * (Q * Q) := by
      have : 2 * (Q * (2 * Q)) = (2 * 2) * (Q * Q) := by ac_rfl
      rw [this]; rfl
    rw [h2, h3, h1]; omega
  have hsqm : ∀ (P Q : Int), (P - 2 * Q) * (P - 2 * Q) = P * P - 4 * (P * Q) + 4 * (Q * Q) := by
    intro P Q
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    have h1 : Q * P = P * Q := by ac_rfl
    have h2 : P * (2 * Q) = 2 * (P * Q) := by ac_rfl
    have h3 : 2 * (Q * (2 * Q)) = 4 * (Q * Q) := by
      have : 2 * (Q * (2 * Q)) = (2 * 2) * (Q * Q) := by ac_rfl
      rw [this]; rfl
    rw [h2, h3, h1]; omega
  have h2p : (a + b) * (a + b) = (a * a + b * b) + 2 * (a * b) := by
    simp only [Int.mul_add, Int.add_mul]
    have : b * a = a * b := by ac_rfl
    rw [this]; omega
  have h2m : (a - b) * (a - b) = (a * a + b * b) - 2 * (a * b) := by
    simp only [Int.mul_sub, Int.sub_mul]
    have : b * a = a * b := by ac_rfl
    rw [this]; omega
  have h4p : (a + b) * (a + b) * (a + b) * (a + b)
      = (a * a + b * b) * (a * a + b * b) + 4 * ((a * a + b * b) * (a * b)) + 4 * ((a * b) * (a * b)) := by
    have ha : (a + b) * (a + b) * (a + b) * (a + b) = ((a + b) * (a + b)) * ((a + b) * (a + b)) := by ac_rfl
    rw [ha, h2p, hsq]
  have h4m : (a - b) * (a - b) * (a - b) * (a - b)
      = (a * a + b * b) * (a * a + b * b) - 4 * ((a * a + b * b) * (a * b)) + 4 * ((a * b) * (a * b)) := by
    have ha : (a - b) * (a - b) * (a - b) * (a - b) = ((a - b) * (a - b)) * ((a - b) * (a - b)) := by ac_rfl
    rw [ha, h2m, hsqm]
  have hcomb : ∀ (P Q : Int),
      (P * P + 4 * (P * Q) + 4 * (Q * Q)) * (a + b) + (P * P - 4 * (P * Q) + 4 * (Q * Q)) * (a - b)
      = 2 * a * (P * P + 4 * (Q * Q)) + 8 * b * (P * Q) := by
    intro P Q
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    have h1 : P * (P * a) = a * (P * P) := by ac_rfl
    have h2 : Q * (Q * a) = a * (Q * Q) := by ac_rfl
    have h3 : 4 * (a * (Q * Q)) = a * (4 * (Q * Q)) := by ac_rfl
    have h4 : 2 * (a * (4 * (Q * Q))) = 8 * (a * (Q * Q)) := by
      have : 2 * (a * (4 * (Q * Q))) = (2 * 4) * (a * (Q * Q)) := by ac_rfl
      rw [this]; rfl
    have h5 : 4 * (P * (Q * b)) = 4 * (b * (P * Q)) := by ac_rfl
    have h6 : 4 * (Q * (Q * a)) = 4 * (a * (Q * Q)) := by ac_rfl
    rw [h1, h4, h5, h6]; omega
  rw [h4p, h4m, hcomb]
  have hbq : 8 * b * ((a * a + b * b) * (a * b)) = 2 * a * (4 * (b * b) * (a * a + b * b)) := by
    have h8 : (8 : Int) = 2 * 4 := rfl
    rw [h8]; ac_rfl
  rw [hbq, ← Int.mul_add]
  congr 1
  have hinner : ∀ (X Y : Int),
      (X + Y) * (X + Y) + 4 * (X * Y) + 4 * Y * (X + Y) = X * X + 10 * X * Y + 5 * Y * Y := by
    intro X Y
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
    have hxy : Y * X = X * Y := by ac_rfl
    rw [hxy]; omega
  have hq : (a * b) * (a * b) = (a * a) * (b * b) := by ac_rfl
  have h4q : 4 * ((a * b) * (a * b)) = 4 * ((a * a) * (b * b)) := by rw [hq]
  have ha4 : (a * a) * (a * a) = a * a * a * a := by ac_rfl
  rw [h4q, hinner (a * a) (b * b), ha4]

/-- Theorem 27 (Non-odd fifth moment exact cleared-denominator factorization):
    2*(1 - 3*t^2)*(1 + 3*t^2)^4 + (3*t^2 + 2*t - 1)^5 + (3*t^2 - 2*t - 1)^5
    = 32 * t^2 * (t^2 - 1) * (9*t^2 - 1) * (3*t^2 - 1). -/
theorem nonodd_fifth_moment_factorization (t : Int) :
    let u := t * t
    let a := 3 * u - 1
    let b := 2 * t
    2 * (1 - 3 * u) * ((1 + 3 * u) * (1 + 3 * u) * (1 + 3 * u) * (1 + 3 * u))
      + (a + b) * (a + b) * (a + b) * (a + b) * (a + b)
      + (a - b) * (a - b) * (a - b) * (a - b) * (a - b)
    = 32 * u * (u - 1) * (9 * u - 1) * (3 * u - 1) := by
  intro u a b
  rw [Int.add_assoc, sym_fifth_sum a b]
  have h1 : 2 * (1 - 3 * u) * ((1 + 3 * u) * (1 + 3 * u) * (1 + 3 * u) * (1 + 3 * u))
      = -(2 * a * ((3 * u + 1) * (3 * u + 1) * (3 * u + 1) * (3 * u + 1))) := by
    have hneg : 1 - 3 * u = -a := by show 1 - 3 * u = -(3 * u - 1); omega
    have hcomm : 1 + 3 * u = 3 * u + 1 := by omega
    rw [hneg, hcomm]
    simp only [Int.mul_neg, Int.neg_mul]
  rw [h1]
  have hcomb : ∀ (K X Y Z W : Int),
      -(K * X) + K * (Y + Z + W) = K * (Y - X + Z + W) := by
    intro K X Y Z W
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_sub]; omega
  rw [hcomb]
  have hbr : a * a * a * a - (3 * u + 1) * (3 * u + 1) * (3 * u + 1) * (3 * u + 1)
             + 10 * (a * a) * (b * b) + 5 * (b * b) * (b * b)
             = 16 * u * (u - 1) * (9 * u - 1) := by
    have hb2 : b * b = 4 * u := by
      show (2 * t) * (2 * t) = 4 * (t * t)
      have : (2 * t) * (2 * t) = (2 * 2) * (t * t) := by ac_rfl
      rw [this]; rfl
    have hdiff4 : ∀ (x : Int),
        (x - 1) * (x - 1) * (x - 1) * (x - 1) - (x + 1) * (x + 1) * (x + 1) * (x + 1)
        = -8 * x * (x * x + 1) := by
      intro x
      have h1p : (x + 1) * (x + 1) = (x * x + 1) + 2 * x := by
        simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]; omega
      have h1m : (x - 1) * (x - 1) = (x * x + 1) - 2 * x := by
        simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]; omega
      have h4a : (x - 1) * (x - 1) * (x - 1) * (x - 1) = ((x - 1) * (x - 1)) * ((x - 1) * (x - 1)) := by ac_rfl
      have h4b : (x + 1) * (x + 1) * (x + 1) * (x + 1) = ((x + 1) * (x + 1)) * ((x + 1) * (x + 1)) := by ac_rfl
      have hsub : ∀ (S : Int), (S - 2 * x) * (S - 2 * x) - (S + 2 * x) * (S + 2 * x) = -8 * x * S := by
        intro S
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
        have hx1 : S * (2 * x) = 2 * (x * S) := by ac_rfl
        rw [hx1]; omega
      rw [h4a, h4b, h1m, h1p, hsub]
    have ha4 : a * a * a * a - (3 * u + 1) * (3 * u + 1) * (3 * u + 1) * (3 * u + 1)
        = -24 * u * (9 * (u * u) + 1) := by
      show (3 * u - 1) * (3 * u - 1) * (3 * u - 1) * (3 * u - 1)
           - (3 * u + 1) * (3 * u + 1) * (3 * u + 1) * (3 * u + 1)
           = -24 * u * (9 * (u * u) + 1)
      rw [hdiff4 (3 * u)]
      have hx2 : (3 * u) * (3 * u) = 9 * (u * u) := by
        have : (3 * u) * (3 * u) = (3 * 3) * (u * u) := by ac_rfl
        rw [this]; rfl
      have hx3 : -8 * (3 * u) = -24 * u := by
        have : -8 * (3 * u) = (-8 * 3) * u := by ac_rfl
        rw [this]; rfl
      rw [hx2, hx3]
    rw [ha4, hb2]
    show -24 * u * (9 * (u * u) + 1) + 10 * ((3 * u - 1) * (3 * u - 1)) * (4 * u) + 5 * (4 * u) * (4 * u)
       = 16 * u * (u - 1) * (9 * u - 1)
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_assoc]
    have c2 : 10 * (3 * (u * (3 * (u * (4 * u))))) = 360 * (u * (u * u)) := by
      have : 10 * (3 * (u * (3 * (u * (4 * u))))) = (10 * 3 * 3 * 4) * (u * (u * u)) := by ac_rfl
      rw [this]; rfl
    have c3 : 10 * (3 * (u * (4 * u))) = 120 * (u * u) := by
      have : 10 * (3 * (u * (4 * u))) = (10 * 3 * 4) * (u * u) := by ac_rfl
      rw [this]; rfl
    have c4 : 10 * (4 * u) = 40 * u := by
      have : 10 * (4 * u) = (10 * 4) * u := by ac_rfl
      rw [this]; rfl
    have c5 : 5 * (4 * (u * (4 * u))) = 80 * (u * u) := by
      have : 5 * (4 * (u * (4 * u))) = (5 * 4 * 4) * (u * u) := by ac_rfl
      rw [this]; rfl
    have c6 : 16 * (u * (u * (9 * u))) = 144 * (u * (u * u)) := by
      have : 16 * (u * (u * (9 * u))) = (16 * 9) * (u * (u * u)) := by ac_rfl
      rw [this]; rfl
    have c7 : 16 * (u * (9 * u)) = 144 * (u * u) := by
      have : 16 * (u * (9 * u)) = (16 * 9) * (u * u) := by ac_rfl
      rw [this]; rfl
    have c9 : (-24) * (u * (9 * (u * u))) = -216 * (u * (u * u)) := by
      have : (-24) * (u * (9 * (u * u))) = ((-24) * 9) * (u * (u * u)) := by ac_rfl
      rw [this]; rfl
    rw [c9, c2, c3, c4, c5, c6, c7]; omega
  rw [hbr]
  have hfin2 : 2 * a * (16 * u * (u - 1) * (9 * u - 1)) = 32 * u * (u - 1) * (9 * u - 1) * a := by
    have : 2 * a * (16 * u * (u - 1) * (9 * u - 1)) = (2 * 16) * u * (u - 1) * (9 * u - 1) * a := by ac_rfl
    rw [this]; rfl
  exact hfin2

/-- Theorem 28 (Generalized-binomial n=2 dominance SOS for universal r-LSI lemma):
    2*((2d - p)*(3d - p) + (d + p)*(2d + p)) - 8*d^2 = (2p - d)^2 + 7*d^2. -/
theorem rlsi_binomial_n2_dominance (d p : Int) :
    2 * ((2 * d - p) * (3 * d - p) + (d + p) * (2 * d + p)) - 8 * (d * d)
    = (2 * p - d) * (2 * p - d) + 7 * (d * d) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  have h1 : 2 * (2 * (d * (3 * d))) = 12 * (d * d) := by
    have : 2 * (2 * (d * (3 * d))) = (2 * 2 * 3) * (d * d) := by ac_rfl
    rw [this]; rfl
  have h2 : 2 * (2 * (d * p)) = 4 * (d * p) := by
    have : 2 * (2 * (d * p)) = (2 * 2) * (d * p) := by ac_rfl
    rw [this]; rfl
  have h3 : 2 * (p * (3 * d)) = 6 * (d * p) := by
    have : 2 * (p * (3 * d)) = (2 * 3) * (d * p) := by ac_rfl
    rw [this]; rfl
  have h4 : 2 * (d * (2 * d)) = 4 * (d * d) := by
    have : 2 * (d * (2 * d)) = (2 * 2) * (d * d) := by ac_rfl
    rw [this]; rfl
  have h5 : 2 * (p * (2 * d)) = 4 * (d * p) := by
    have : 2 * (p * (2 * d)) = (2 * 2) * (d * p) := by ac_rfl
    rw [this]; rfl
  have h6 : 2 * (p * (2 * p)) = 4 * (p * p) := by
    have : 2 * (p * (2 * p)) = (2 * 2) * (p * p) := by ac_rfl
    rw [this]; rfl
  have h7 : 2 * (p * d) = 2 * (d * p) := by ac_rfl
  have h8 : d * (2 * p) = 2 * (d * p) := by ac_rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8]; omega

end ThreeStateHypercontractivity

#print axioms ThreeStateHypercontractivity.dirichlet_splitting_Qac
#print axioms ThreeStateHypercontractivity.gross_qlsi_lower_endpoint
#print axioms ThreeStateHypercontractivity.gross_qlsi_lower_endpoint_nonpos
#print axioms ThreeStateHypercontractivity.gross_qlsi_upper_boundary
#print axioms ThreeStateHypercontractivity.gross_qlsi_upper_sos
#print axioms ThreeStateHypercontractivity.gross_qlsi_upper_sos_nonneg
#print axioms ThreeStateHypercontractivity.gross_qlsi_corner_c37
#print axioms ThreeStateHypercontractivity.local_disc_q2_collapse
#print axioms ThreeStateHypercontractivity.local_disc_M_num_den
#print axioms ThreeStateHypercontractivity.never_sharp_square_identity
#print axioms ThreeStateHypercontractivity.never_sharp_square_nonneg
#print axioms ThreeStateHypercontractivity.quadratic_completion_disc
#print axioms ThreeStateHypercontractivity.kappa_threshold_equiv
#print axioms ThreeStateHypercontractivity.derivative_s_ge_1_identity
#print axioms ThreeStateHypercontractivity.derivative_s_ge_1_ge
#print axioms ThreeStateHypercontractivity.psi_poly_factorization
#print axioms ThreeStateHypercontractivity.psi_poly_positive_on_1_to_3_2
#print axioms ThreeStateHypercontractivity.lhopital_loc_numerator_collapse
#print axioms ThreeStateHypercontractivity.lhopital_nl_substitution
#print axioms ThreeStateHypercontractivity.universal_aloc_kurtosis_equiv
#print axioms ThreeStateHypercontractivity.nonodd_kurtosis_lt_two_sos
#print axioms ThreeStateHypercontractivity.nonodd_kurtosis_lt_two_pos
#print axioms ThreeStateHypercontractivity.nonodd_impossibility_witness_23_40
#print axioms ThreeStateHypercontractivity.nonodd_witness_t_half
#print axioms ThreeStateHypercontractivity.phase_diagram_ordering
#print axioms ThreeStateHypercontractivity.hloc_s_denominator_collapse
#print axioms ThreeStateHypercontractivity.subcritical_lsi_dirichlet_scaling
#print axioms ThreeStateHypercontractivity.fifth_order_obstruction_sos
#print axioms ThreeStateHypercontractivity.nonodd_fifth_moment_factorization
#print axioms ThreeStateHypercontractivity.rlsi_binomial_n2_dominance
