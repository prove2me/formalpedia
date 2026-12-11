-- Prove2me | solution 1 for family172_rotations_tensor_criterion_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-11T10:45:14.557788+00:00
-- url     : https://prove2.me/submissions/3cffd451-8aab-4d02-8866-3d8851c4ad4d

/-
Copyright (c) 2026 Alexander Richard Towell. All rights reserved.
Released under the MIT license in the parent packet.
Alexander Richard Towell, with substantial OpenAI Codex assistance.
-/
import Mathlib

noncomputable section

open scoped BigOperators TensorProduct

namespace Family172

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- A finite planar base with zero centroid and second moment equal to c times the identity. -/
structure IsotropicBase (x y : ι → K) (c : K) : Prop where
  sum_x : ∑ j, x j = 0
  sum_y : ∑ j, y j = 0
  sum_xx : ∑ j, x j * x j = c
  sum_yy : ∑ j, y j * y j = c
  sum_xy : ∑ j, x j * y j = 0

private def affineForm (x y : ι → K) (a : K × K × K) (j : ι) : K :=
  a.1 + a.2.1 * x j + a.2.2 * y j

private theorem sum_affine_product {x y : ι → K} {c : K} (base : IsotropicBase x y c)
    (a b : K × K × K) :
    ∑ j, affineForm x y a j * affineForm x y b j =
      (Fintype.card ι : K) * (a.1 * b.1) + c * (a.2.1 * b.2.1 + a.2.2 * b.2.2) := by
  calc
    _ = ∑ j, ((a.1 * b.1)
        + (a.2.1 * b.1 + a.1 * b.2.1) * x j
        + (a.2.2 * b.1 + a.1 * b.2.2) * y j
        + (a.2.1 * b.2.1) * (x j * x j)
        + (a.2.2 * b.2.2) * (y j * y j)
        + (a.2.1 * b.2.2 + a.2.2 * b.2.1) * (x j * y j)) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold affineForm
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, base.sum_x, base.sum_y,
        base.sum_xx, base.sum_yy, base.sum_xy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_zero, add_zero]
      ring

/-- The weights for the identity, positive rotation and negative rotation. -/
def weight : Fin 3 → K := ![-2, 1, 1]

private def pointRows (u v : K) : Fin 3 → Fin 3 → K × K × K :=
  ![![(1, 0, 0), (0, 1, 0), (0, 0, 1)],
    ![(1, 0, 0), (0, u, -v), (0, v, u)],
    ![(1, 0, 0), (0, u, v), (0, -v, u)]]

private def derivativeRows (u v : K) : Fin 3 → Fin 3 → K × K × K :=
  ![![(0, 0, 0), (0, 0, 0), (0, 0, 0)],
    ![(0, 0, 0), (0, -v, -u), (0, u, -v)],
    ![(0, 0, 0), (0, -v, u), (0, -u, -v)]]

/-- Augmented coordinates of each rotated point, in the order 1, x, y. -/
def point (x y : ι → K) (u v : K) (r : Fin 3) (j : ι) (i : Fin 3) : K :=
  affineForm x y (pointRows u v r i) j

/-- Prescribed derivatives of the augmented coordinates. -/
def pointDerivative (x y : ι → K) (u v : K) (r : Fin 3) (j : ι) (i : Fin 3) : K :=
  affineForm x y (derivativeRows u v r i) j

variable [CharZero K] in
omit [Fintype ι] in
theorem derivation_point (δ : Derivation ℚ K K) {x y : ι → K} {u v : K}
    (hx : ∀ j, δ (x j) = 0) (hy : ∀ j, δ (y j) = 0)
    (hu : δ u = -v) (hv : δ v = u) (r : Fin 3) (j : ι) (i : Fin 3) :
    δ (point x y u v r j i) = pointDerivative x y u v r j i := by
  fin_cases r <;> fin_cases i <;>
    simp [point, pointDerivative, affineForm, pointRows, derivativeRows,
      Derivation.leibniz, smul_eq_mul, hx, hy, hu, hv] <;> ring

/-- Weighted sum of the products at a pair of coordinates. -/
def moment (a b : Fin 3 → ι → Fin 3 → K) (i k : Fin 3) : K :=
  ∑ r, weight r * ∑ j, a r j i * b r j k

/-- The bottom two diagonal entries are 2c, and the other entries are zero. -/
def derivativeMoment (c : K) (i k : Fin 3) : K :=
  if i = k ∧ i ≠ 0 then 2 * c else 0

theorem rotation_moments {x y : ι → K} {c u v : K} (base : IsotropicBase x y c)
    (circle : u ^ 2 + v ^ 2 = 1) (i k : Fin 3) :
    moment (point x y u v) (point x y u v) i k = 0 ∧
    moment (pointDerivative x y u v) (point x y u v) i k = 0 ∧
    moment (pointDerivative x y u v) (pointDerivative x y u v) i k =
      derivativeMoment c i k := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [moment, point, pointDerivative, sum_affine_product base] <;>
    fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_three, weight, pointRows, derivativeRows, derivativeMoment] <;>
    ring_nf
  all_goals linear_combination (2 * c) * circle

variable [CharZero K]

/-- The linear map sending a pure tensor to the product of the two derivatives. -/
def tensorDerivative (δ : Derivation ℚ K K) : K ⊗[ℚ] K →ₗ[ℚ] K :=
  (LinearMap.mul' ℚ K).comp (TensorProduct.map δ.toLinearMap δ.toLinearMap)

omit [CharZero K] in
private theorem moment_swap (p q : Fin 3 → ι → Fin 3 → K) (i k : Fin 3) :
    moment p q i k = moment q p k i := by
  simp only [moment, mul_comm (p _ _ _) (q _ _ _)]

private theorem product_rule_sum (δ : Derivation ℚ K K) (p : Fin 3 → ι → Fin 3 → K)
    (i k : Fin 3) (a b : K) :
    ∑ r, weight r * ∑ j, δ (p r j i * a) * δ (p r j k * b) =
      moment (fun r j t => δ (p r j t)) (fun r j t => δ (p r j t)) i k * (a * b) +
      moment (fun r j t => δ (p r j t)) p i k * (a * δ b) +
      moment p (fun r j t => δ (p r j t)) i k * (δ a * b) +
      moment p p i k * (δ a * δ b) := by
  calc
    _ = ∑ r, weight r * ∑ j, (
        δ (p r j i) * δ (p r j k) * (a * b) +
        δ (p r j i) * p r j k * (a * δ b) +
        p r j i * δ (p r j k) * (δ a * b) +
        p r j i * p r j k * (δ a * δ b)) := by
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [Derivation.leibniz, smul_eq_mul]
      ring
    _ = _ := by
      simp only [moment, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add]
      simp only [← mul_assoc, ← Finset.sum_mul]

private theorem weighted_tensor_entry (δ : Derivation ℚ K K)
    {p d : Fin 3 → ι → Fin 3 → K} (i k : Fin 3) (m : K)
    (d_eq : ∀ r j t, δ (p r j t) = d r j t)
    (hm00 : moment p p i k = 0)
    (hm10 : moment d p i k = 0) (hm01 : moment d p k i = 0)
    (hm11 : moment d d i k = m) (z : K ⊗[ℚ] K) :
    ∑ r, weight r * ∑ j, tensorDerivative δ
      ((p r j i ⊗ₜ[ℚ] (1 : K)) * z * ((1 : K) ⊗ₜ[ℚ] p r j k)) =
      m * LinearMap.mul' ℚ K z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      tensorDerivative, LinearMap.comp_apply, TensorProduct.map_tmul,
      Derivation.coeFn_coe, LinearMap.mul'_apply, mul_comm b]
    rw [product_rule_sum]
    simp only [d_eq, hm00, hm10, moment_swap p d i k, hm01, hm11, zero_mul, add_zero]
  | add x y hx hy =>
    simpa only [mul_add, add_mul, map_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) hx hy

/-- The tensor-valued criterion evaluated at one augmented point. -/
def tensorEvaluation (p : Fin 3 → ι → Fin 3 → K)
    (P : Matrix (Fin 3) (Fin 3) (K ⊗[ℚ] K)) (r : Fin 3) (j : ι) : K ⊗[ℚ] K :=
  ∑ i, ∑ k, (p r j i ⊗ₜ[ℚ] (1 : K)) * P i k * ((1 : K) ⊗ₜ[ℚ] p r j k)

/-- The moment identity for an arbitrary coefficient matrix over the tensor ring. -/
theorem weighted_tensor_evaluations (δ : Derivation ℚ K K) {x y : ι → K} {c u v : K}
    (base : IsotropicBase x y c) (circle : u ^ 2 + v ^ 2 = 1)
    (hx : ∀ j, δ (x j) = 0) (hy : ∀ j, δ (y j) = 0) (hu : δ u = -v) (hv : δ v = u)
    (P : Matrix (Fin 3) (Fin 3) (K ⊗[ℚ] K)) :
    ∑ r, weight r * ∑ j, tensorDerivative δ (tensorEvaluation (point x y u v) P r j) =
      (2 * c) * (LinearMap.mul' ℚ K (P 1 1) + LinearMap.mul' ℚ K (P 2 2)) := by
  let p := point x y u v
  let entry (r : Fin 3) (j : ι) (i k : Fin 3) : K :=
    tensorDerivative δ ((p r j i ⊗ₜ[ℚ] (1 : K)) * P i k * ((1 : K) ⊗ₜ[ℚ] p r j k))
  calc
    _ = ∑ r, ∑ j, ∑ i, ∑ k, weight r * entry r j i k := by
      simp only [tensorEvaluation, entry, p, map_sum, Finset.mul_sum]
    _ = ∑ i, ∑ k, ∑ r, ∑ j, weight r * entry r j i k := by
      conv_lhs =>
        arg 2
        intro r
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs =>
        arg 2
        intro r
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ k, derivativeMoment c i k * LinearMap.mul' ℚ K (P i k) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      have ⟨h00, h10, h11⟩ := rotation_moments base circle i k
      have h01 := (rotation_moments base circle k i).2.1
      simpa only [entry, p, ← Finset.mul_sum] using
        weighted_tensor_entry δ i k (derivativeMoment c i k) (derivation_point δ hx hy hu hv)
          h00 h10 h01 h11 (P i k)
    _ = _ := by
      simp [Fin.sum_univ_three, derivativeMoment, mul_add]

/-- The rotated points admit no matrix with zero evaluations and multiplied diagonal 1,1. -/
theorem tensor_obstruction (δ : Derivation ℚ K K) {x y : ι → K} {c u v : K}
    (base : IsotropicBase x y c) (hc : c ≠ 0) (circle : u ^ 2 + v ^ 2 = 1)
    (hx : ∀ j, δ (x j) = 0) (hy : ∀ j, δ (y j) = 0) (hu : δ u = -v) (hv : δ v = u) :
    ¬ ∃ P : Matrix (Fin 3) (Fin 3) (K ⊗[ℚ] K),
      (∀ r j, tensorEvaluation (point x y u v) P r j = 0) ∧
      LinearMap.mul' ℚ K (P 1 1) = 1 ∧ LinearMap.mul' ℚ K (P 2 2) = 1 := by
  rintro ⟨P, hv0, h11, h22⟩
  have h := weighted_tensor_evaluations δ base circle hx hy hu hv P
  simp only [hv0, map_zero, Finset.sum_const_zero, mul_zero, h11, h22] at h
  have htwo : (2 : K) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero htwo hc) (by norm_num) h.symm

/-- Horizontal coordinates of the equilateral base on the unit circle. -/
def triangleX : Fin 3 → K := ![1, -(1 / 2), -(1 / 2)]

/-- Vertical coordinates, with s a square root of 3. -/
def triangleY (s : K) : Fin 3 → K := ![0, s / 2, -(s / 2)]

theorem triangle_isotropic (s : K) (hs : s ^ 2 = 3) :
    IsotropicBase (triangleX : Fin 3 → K) (triangleY s) (3 / 2) := by
  (constructor <;> norm_num [Fin.sum_univ_three, triangleX, triangleY,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]); ring_nf
  linear_combination hs / 2

/-- For the equilateral base, an identity diagonal would yield the contradiction 0 = 6. -/
theorem triangular_obstruction (δ : Derivation ℚ K K) {s u v : K}
    (hs : s ^ 2 = 3) (circle : u ^ 2 + v ^ 2 = 1)
    (hu : δ u = -v) (hv : δ v = u) :
    ¬ ∃ P : Matrix (Fin 3) (Fin 3) (K ⊗[ℚ] K),
      (∀ r j, tensorEvaluation (point triangleX (triangleY s) u v) P r j = 0) ∧
      LinearMap.mul' ℚ K (P 1 1) = 1 ∧ LinearMap.mul' ℚ K (P 2 2) = 1 := by
  have htwo : δ (2 : K) = 0 := δ.map_natCast 2
  have hthree : δ (3 : K) = 0 := δ.map_natCast 3
  have hsne : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hsδ : δ s = 0 := by
    have h := congrArg δ hs
    rw [pow_two, Derivation.leibniz, smul_eq_mul, hthree, ← two_mul] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))).resolve_left hsne
  apply tensor_obstruction δ (triangle_isotropic s hs) (by norm_num) circle _ _ hu hv
  · intro j
    fin_cases j <;>
      simp [triangleX, div_eq_mul_inv, Derivation.leibniz_inv, smul_eq_mul, htwo]
  · intro j
    fin_cases j <;>
      simp [triangleY, div_eq_mul_inv, Derivation.leibniz_inv, Derivation.leibniz, smul_eq_mul, hsδ, htwo]

end Family172

theorem solution {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    (δ : Derivation ℚ K K) (x y : ι → K) (c u v : K)
    (hx0 : ∑ j, x j = 0) (hy0 : ∑ j, y j = 0)
    (hxx : ∑ j, x j * x j = c) (hyy : ∑ j, y j * y j = c)
    (hxy : ∑ j, x j * y j = 0) (hc : c ≠ 0)
    (circle : u ^ 2 + v ^ 2 = 1)
    (hx : ∀ j, δ (x j) = 0) (hy : ∀ j, δ (y j) = 0) (hu : δ u = -v) (hv : δ v = u) :
    let p : Fin 3 → ι → Fin 3 → K := fun r j =>
      ![![1, x j, y j], ![1, u * x j - v * y j, v * x j + u * y j],
        ![1, u * x j + v * y j, -v * x j + u * y j]] r
    ¬ ∃ P : Matrix (Fin 3) (Fin 3) (K ⊗[ℚ] K),
      (∀ r j, (∑ i : Fin 3, ∑ k : Fin 3,
        (p r j i ⊗ₜ[ℚ] (1 : K)) * P i k * ((1 : K) ⊗ₜ[ℚ] p r j k)) = 0) ∧
      LinearMap.mul' ℚ K (P 1 1) = 1 ∧ LinearMap.mul' ℚ K (P 2 2) = 1 := by
  let p : Fin 3 → ι → Fin 3 → K := fun r j =>
    ![![1, x j, y j], ![1, u * x j - v * y j, v * x j + u * y j],
      ![1, u * x j + v * y j, -v * x j + u * y j]] r
  change ¬ ∃ P : Matrix (Fin 3) (Fin 3) (K ⊗[ℚ] K),
    (∀ r j, Family172.tensorEvaluation p P r j = 0) ∧
    LinearMap.mul' ℚ K (P 1 1) = 1 ∧ LinearMap.mul' ℚ K (P 2 2) = 1
  have hp : p = Family172.point x y u v := by
    funext r j i
    fin_cases r <;> fin_cases i <;>
      simp [p, Family172.point, Family172.affineForm, Family172.pointRows, sub_eq_add_neg]
  rw [hp]
  exact Family172.tensor_obstruction δ ⟨hx0, hy0, hxx, hyy, hxy⟩ hc circle hx hy hu hv
