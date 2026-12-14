-- Prove2me | Definitions.hex_21.hex_72.Def_QPCScore
-- name    : QPCScore
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:40:22.699743+00:00
-- url     : https://prove2.me/theorems/21721455-f9eb-5790-bd2f-1b3e689bf101
-- title:
--   Filtering the score of a finite game
-- statement:
--   A polynomial approximation to a spectral filter bounds the error in replacing a game score by traces of matrix words. The estimates are uniform in the size of the auxiliary register.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.FilterIdentity, Positivity.FilterNorm, Positivity.FilterVector, Positivity.FilterQuestion, Positivity.Score.

import Definitions.hex_50.hex_0b.Def_QPCCycles
import Definitions.hex_ec.hex_a9.Def_QPCGames
import Definitions.hex_de.hex_8b.Def_QPCSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Positivity.FilterIdentity -/
section
/-!
# The finite commutator identity

The first k terms of the geometric average applied to the polynomially
weighted vector split into the commutator and a diagonal multiple of Z.
-/

noncomputable section
namespace CapacityPositivity.FilterVector
open scoped Matrix

theorem a_sum {x : ℝ} (hx : 0 < x) (hx' : x < 1) (k : ℕ) :
    ∑ n ∈ Finset.range k,
      4 * Real.sqrt (1-x) * (2*x-1)^n * ((2*x-1)^n * filterPolynomial k x * (1-x)) =
    a k x := by
  rw [a, rem, ← sum_range_filterWeight_sq hx.le hx'.le, eq_div_iff hx.ne',
    Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [filterWeight, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hx.le (sub_nonneg.mpr hx'.le))]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Y_diag (s : ι → ℝ) (k n : ℕ) :
    Y s k n = diag (fun i => (2 * s i - 1)^n * filterPolynomial k (s i) * (1-s i)) := by
  have hone : (1 : Matrix ι ι ℂ) = diag (fun _ => 1) := by simp [diag]
  unfold Y
  rw [hone, diag_sub]
  change diag (fun i => (2 * s i - 1)^n) * diag _ * diag _ = _
  rw [diag_mul, diag_mul]

theorem prefix_identity {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1)
    (U : Matrix ι ι ℂ) (k : ℕ) :
    (∑ n ∈ Finset.range k, filterConjugate s U n) *
      diag (fun i => filterPolynomial k (s i) * Real.sqrt (1-s i)) =
      root (fun i => 1-s i) * Xi s (Z s U) k + amp s k * Z s U := by
  ext i j : 1
  rw [Matrix.add_apply, Xi, root, amp, diag, diag, diag, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.smul_apply, Complex.real_smul,
    Matrix.sum_apply, Matrix.sum_apply, ← a_sum (hs i) (hs' i) k, Complex.ofReal_sum,
    Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [filterConjugate_apply, Y_diag, filterPower, diag, Matrix.diagonal_mul,
    Matrix.sub_apply, Matrix.mul_diagonal, Z, root, filterWeight,
    Real.sqrt_mul (hs i).le, Real.sqrt_mul (hs j).le, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hr : (Real.sqrt (1-s j) : ℂ)^2 = ((1-s j : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr (hs' j).le)]
  ring_nf
  rw [hr]
  ring

theorem avg_split {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1)
    (U : Matrix ι ι ℂ) (k : ℕ) :
    avg s U = (∑ n ∈ Finset.range k, filterConjugate s U n) + filterTail s U k := by
  have h := (hasSum_nat_add_iff' k).mpr (hasSum_filterConjugate hs hs' U)
  exact (sub_eq_iff_eq_add'.mp (h.unique (hasSum_filterTail hs hs' U k)))

theorem avg_approx {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1)
    (U : Matrix ι ι ℂ) (k : ℕ) (v : ι → ℂ) :
    avg s U *ᵥ approx s k v =
      root (fun i => 1-s i) *ᵥ (Xi s (Z s U) k *ᵥ v) +
        amp s k *ᵥ (Z s U *ᵥ v) + filterTail s U k *ᵥ approx s k v := by
  rw [avg_split hs hs' U k, Matrix.add_mulVec, approx, Matrix.mulVec_mulVec,
    prefix_identity hs hs', Matrix.add_mulVec]
  simp only [Matrix.mulVec_mulVec]

end CapacityPositivity.FilterVector
end
end

/- Positivity.FilterNorm -/
section
/-!
# Euclidean bounds on the geometric filter and its diagonal factors
-/

noncomputable section
namespace CapacityPositivity.FilterVector
open scoped Matrix ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℝ} {k : ℕ} {η : ℝ}

omit [Fintype ι] in
theorem diag_hermitian (s : ι → ℝ) : (diag s).IsHermitian := by
  rw [Matrix.IsHermitian, diag, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]

theorem length_diag_le {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |s i| ≤ b) (v : ι → ℂ) :
    length (diag s *ᵥ v) ≤ b * length v := by
  apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg hb (length_nonneg v))).mp
  rw [length_sq, mul_pow, length_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diag_mulVec, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i) _) (sq_nonneg _)

theorem root_le (hs' : ∀ i, s i < 1) (v : ι → ℂ) :
    length (root s *ᵥ v) ≤ length v := by
  refine (length_diag_le (s := fun i => Real.sqrt (s i)) zero_le_one ?_ v).trans_eq (one_mul _)
  exact fun i => (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (sqrt_le_one (hs' i).le)

theorem psi_le (s : ι → ℝ) (v : ι → ℂ) :
    length (psi s v) ≤ 1 / 2 * length v := by
  refine length_diag_le (s := fun i => Real.sqrt (s i * (1 - s i))) (by norm_num) ?_ v
  intro i
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
  exact ⟨by norm_num, by nlinarith [sq_nonneg (s i - 1/2)]⟩

theorem amp_le (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1) (k : ℕ) (v : ι → ℂ) :
    length (amp s k *ᵥ v) ≤ 2 * Real.sqrt k * length v := by
  refine length_diag_le (s := fun i => a k (s i)) (by positivity) ?_ v
  intro i
  rw [abs_of_nonneg (a_nonneg (hs i) (hs' i) k)]
  exact (a_bounds (hs i) (hs' i) k).1

theorem amp_root_le (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1) (k : ℕ) (v : ι → ℂ) :
    length (amp s k *ᵥ (root s *ᵥ v)) ≤ length v := by
  rw [Matrix.mulVec_mulVec, root, amp, diag_mul]
  refine (length_diag_le (s := fun i => a k (s i) * Real.sqrt (s i)) zero_le_one ?_ v).trans_eq
    (one_mul _)
  intro i
  rw [abs_of_nonneg (mul_nonneg (a_nonneg (hs i) (hs' i) k) (Real.sqrt_nonneg _))]
  exact (a_bounds (hs i) (hs' i) k).2

theorem Z_le (hs' : ∀ i, s i < 1) {U : Matrix ι ι ℂ} (hu : 0 ≤ U) (hu' : U ≤ 1)
    (v : ι → ℂ) : length (Z s U *ᵥ v) ≤ length v := by
  rw [Z, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (root_le hs' _).trans ((effect_le hu hu' _).trans (root_le hs' _))

theorem amp_Z_le (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1) {U : Matrix ι ι ℂ}
    (hu : 0 ≤ U) (hu' : U ≤ 1) (k : ℕ) (v : ι → ℂ) :
    length (amp s k *ᵥ (Z s U *ᵥ v)) ≤ length v := by
  rw [Z, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (amp_root_le hs hs' k _).trans ((effect_le hu hu' _).trans (root_le hs' _))

theorem avg_le (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1) {U : Matrix ι ι ℂ}
    (hu : 0 ≤ U) (hu' : U ≤ 1) (v : ι → ℂ) : length (avg s U *ᵥ v) ≤ length v := by
  have h₀ := filterTail_nonneg hs hs' hu 0
  have h₁ := filterTail_le_power hs hs' hu' 0
  have hpow : filterPower s 0 = 1 := by simp [filterPower]
  simp only [filterTail, hpow, Matrix.one_mul, Matrix.mul_one, Nat.mul_zero] at h₀ h₁
  exact effect_le h₀ h₁ v

theorem approx_le (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1)
    (hη : 1 / Real.sqrt (k + 1 : ℝ) ≤ η) (v : ι → ℂ) :
    length (psi s v - approx s k v) ≤ η * length v := by
  rw [psi, approx, ← Matrix.sub_mulVec, diag_sub]
  apply length_diag_le (le_trans (by positivity) hη)
  intro i
  rw [Real.sqrt_mul (hs i).le, ← sub_mul]
  have hp := sub_nonneg.mpr (poly_le (hs i) (hs' i) k).2
  rw [abs_of_nonneg (mul_nonneg hp (Real.sqrt_nonneg _))]
  exact (mul_le_of_le_one_right hp (sqrt_le_one (sub_le_self _ (hs i).le))).trans
    (poly_error (hs i) (hs' i) hη)

theorem amp_vector (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1)
    (hη : 1 / Real.sqrt (k + 1 : ℝ) ≤ η) (v : ι → ℂ) :
    length (amp s k *ᵥ (diag s *ᵥ v) - psi s v) ≤ 3 * η / 2 * length v := by
  have hp : 0 ≤ η := le_trans (by positivity) hη
  rw [Matrix.mulVec_mulVec, amp, diag_mul, psi, ← Matrix.sub_mulVec, diag_sub]
  exact length_diag_le (by positivity) (fun i => a_error (hs i) (hs' i) hη) v

theorem tail_le (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1) {U : Matrix ι ι ℂ}
    (hu : 0 ≤ U) (hu' : U ≤ 1) (hη : 1 / Real.sqrt (k + 1 : ℝ) ≤ η) (v : ι → ℂ) :
    length (filterTail s U k *ᵥ approx s k v) ≤ η / 2 * length v := by
  have hp : 0 ≤ η := le_trans (by positivity) hη
  apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg (by positivity) (length_nonneg _))).mp
  rw [length_sq, mul_pow, length_sq]
  have h := filterPolynomial_tail hs hs' hu hu' k v
  have he : approx s k v =
      (fun j => ((filterPolynomial k (s j) * Real.sqrt (1 - s j) : ℝ) : ℂ) * v j) :=
    funext (diag_mulVec _ _)
  rw [he]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _))
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hη (by norm_num : (0:ℝ) ≤ 2)) 2)
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  norm_num

end CapacityPositivity.FilterVector
end
end

/- Positivity.FilterVector -/
section
/-!
# Vector and cross-term estimates for the local measurements

The finite sum, the geometric tail, and the square-root approximation
are controlled separately. Both estimates are homogeneous in the input
vector. They do not depend on the dimension or a lower spectral gap.
-/

noncomputable section
namespace CapacityPositivity.FilterVector
open scoped Matrix ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℝ} {k : ℕ} {η : ℝ}

/-- The commutator estimate for one orientation of the filter. -/
theorem vector (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1) {U : Matrix ι ι ℂ}
    (hu : 0 ≤ U) (hu' : U ≤ 1) (hη : 1 / Real.sqrt (k + 1 : ℝ) ≤ η) (v : ι → ℂ)
    (hXi : length (Xi s (Z s U) k *ᵥ v) ≤ η * length v) :
    length (avg s U *ᵥ psi s v - amp s k *ᵥ (Z s U *ᵥ v)) ≤ 3 * η * length v := by
  refine (length_sub_le _ (avg s U *ᵥ approx s k v) _).trans ?_
  rw [← Matrix.mulVec_sub, avg_approx hs hs' U k v, add_right_comm, add_sub_cancel_right]
  have h₁ := (avg_le hs hs' hu hu' _).trans (approx_le hs hs' hη v)
  have h₂ := (root_le (s := fun i => 1 - s i) (fun i => sub_lt_self _ (hs i)) _).trans hXi
  have h₃ := tail_le hs hs' hu hu' hη v
  refine (add_le_add h₁ ((length_add _ _).trans (add_le_add h₂ h₃))).trans ?_
  have h₀ : 0 ≤ η := le_trans (by positivity) hη
  linarith only [mul_nonneg h₀ (length_nonneg v)]

private theorem pair_diag (p q : ι → ℝ) (x y : ι → ℂ) :
    pair (diag p *ᵥ x) (diag q *ᵥ y) = pair x (diag (fun i => p i * q i) *ᵥ y) := by
  rw [pair_move (diag_hermitian p), Matrix.mulVec_mulVec, diag_mul]

/-- The outer square roots in the two effects give exactly the factor in
the scalar cross estimate. -/
theorem cross_amp (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1) {U V : Matrix ι ι ℂ}
    (hu : 0 ≤ U) (hu' : U ≤ 1) (hv : 0 ≤ V) (hv' : V ≤ 1)
    (hη : 1 / Real.sqrt (k + 1 : ℝ) ≤ η) (v : ι → ℂ) :
    |pair (Z s U *ᵥ v) (Z (fun i => 1-s i) V *ᵥ v) -
      pair (amp s k *ᵥ (Z s U *ᵥ v))
        (amp (fun i => 1-s i) k *ᵥ (Z (fun i => 1-s i) V *ᵥ v))| ≤
        3 * η * length v ^ 2 := by
  let t := fun i => 1 - s i
  let x := U *ᵥ (root s *ᵥ v)
  let y := V *ᵥ (root t *ᵥ v)
  have hx : length x ≤ length v := (effect_le hu hu' _).trans (root_le hs' _)
  have hy : length y ≤ length v := (effect_le hv hv' _).trans
    (root_le (s := t) (fun i => sub_lt_self _ (hs i)) _)
  have hz (r : ι → ℝ) (T : Matrix ι ι ℂ) :
      Z r T *ᵥ v = root r *ᵥ (T *ᵥ (root r *ᵥ v)) := by
    rw [Z, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hz s U, hz t V]
  change |pair (root s *ᵥ x) (root t *ᵥ y) -
    pair (amp s k *ᵥ (root s *ᵥ x)) (amp t k *ᵥ (root t *ᵥ y))| ≤ _
  have he (r : ι → ℝ) (z : ι → ℂ) :
      amp r k *ᵥ (root r *ᵥ z) =
        diag (fun i => a k (r i) * Real.sqrt (r i)) *ᵥ z := by
    rw [Matrix.mulVec_mulVec, amp, root, diag_mul]
  rw [he s x, he t y, root, root, pair_diag, pair_diag, ← pair_sub_right,
    ← Matrix.sub_mulVec, diag_sub]
  have h₀ : 0 ≤ η := le_trans (by positivity) hη
  refine (pair_bound _ _).trans ?_
  have hw := length_diag_le (s := fun i => Real.sqrt (s i) * Real.sqrt (t i) -
      a k (s i) * Real.sqrt (s i) * (a k (t i) * Real.sqrt (t i)))
    (show 0 ≤ 3 * η by positivity) (fun i => cross_error (hs i) (hs' i) hη) y
  refine (mul_le_mul hx (hw.trans (mul_le_mul_of_nonneg_left hy (by positivity)))
    (length_nonneg _) (length_nonneg _)).trans_eq ?_
  ring

omit [DecidableEq ι] in
theorem pair_close {x y x' y' : ι → ℂ} {r δ : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ δ)
    (hx : length x ≤ r) (hy' : length y' ≤ r)
    (hx' : length (x' - x) ≤ δ) (hy : length (y' - y) ≤ δ) :
    |pair x y - pair x' y'| ≤ 2 * δ * r := by
  have h₁ := (pair_bound x (y' - y)).trans
    (mul_le_mul hx hy (length_nonneg _) hr)
  have h₂ := (pair_bound (x' - x) y').trans
    (mul_le_mul hx' hy' (length_nonneg _) hd)
  rw [pair_sub_right, abs_sub_comm] at h₁
  rw [pair_sub_left, abs_sub_comm] at h₂
  exact ((abs_sub_le _ (pair x y') _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

/-- Replacing both effects by the local averages changes the real inner
product by at most nine times the prescribed tolerance on a unit vector. -/
theorem cross (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1) {U V : Matrix ι ι ℂ}
    (hu : 0 ≤ U) (hu' : U ≤ 1) (hv : 0 ≤ V) (hv' : V ≤ 1)
    (hη : 1 / Real.sqrt (k + 1 : ℝ) ≤ η) (v : ι → ℂ)
    (hXi : length (Xi s (Z s U) k *ᵥ v) ≤ η * length v)
    (hXi' : length (Xi (fun i => 1-s i) (Z (fun i => 1-s i) V) k *ᵥ v) ≤ η * length v) :
    |pair (Z s U *ᵥ v) (Z (fun i => 1-s i) V *ᵥ v) -
      pair (avg s U *ᵥ psi s v) (avg (fun i => 1-s i) V *ᵥ psi s v)| ≤
        9 * η * length v ^ 2 := by
  let t := fun i => 1 - s i
  have ht : ∀ i, 0 < t i := fun i => sub_pos.mpr (hs' i)
  have ht' : ∀ i, t i < 1 := fun i => sub_lt_self _ (hs i)
  have h₀ : 0 ≤ η := le_trans (by positivity) hη
  have hp := (psi_le s v).trans (mul_le_of_le_one_left (length_nonneg v) (by norm_num))
  have hl := vector hs hs' hu hu' hη v hXi
  have hr := vector ht ht' hv hv' hη v hXi'
  rw [show psi t v = psi s v from psi_flip s v] at hr
  have h := pair_close (length_nonneg v) (mul_nonneg (by positivity) (length_nonneg v))
    (amp_Z_le hs hs' hu hu' k v) ((avg_le ht ht' hv hv' _).trans hp) hl hr
  exact ((abs_sub_le _ _ _).trans
    (add_le_add (cross_amp hs hs' hu hu' hv hv' hη v) h)).trans_eq (by ring)

end CapacityPositivity.FilterVector
end
end

/- Positivity.FilterQuestion -/
section
/-!
# Recovery of the sum of the effects for one question

The factor `k` in the question penalty cancels the growth of the
amplifier. The estimate is homogeneous in the input vector.
-/

noncomputable section
namespace CapacityPositivity.FilterVector

open scoped Matrix ComplexOrder MatrixOrder

variable {ι α : Type*} [Fintype ι] [Fintype α]

theorem length_sum (v : α → ι → ℂ) :
    length (∑ a, v a) ≤ ∑ a, length (v a) := by
  classical
  generalize (Finset.univ : Finset α) = u
  induction u using Finset.induction_on with
  | empty => simp [length]
  | @insert x u hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (length_add _ _).trans (add_le_add le_rfl ih)

variable [DecidableEq ι] {s : ι → ℝ} {k : ℕ} {η c m : ℝ}

/-- The recovered effects sum to the identity on the weighted vector
up to the error from the commutators and the question penalty. -/
theorem question (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i < 1)
    (U : α → Matrix ι ι ℂ) (hu : ∀ a, 0 ≤ U a) (hu' : ∀ a, U a ≤ 1)
    (hc : 0 ≤ c) (hc' : c * Fintype.card α = m) (hm : 2 ≤ m)
    (hη : 1 / Real.sqrt (k + 1 : ℝ) ≤ η) (v : ι → ℂ)
    (hXi : ∀ a, length (Xi s (Z s (U a)) k *ᵥ v) ≤ η * length v)
    (hq : (k:ℝ) * length ((c • (∑ a, Z s (U a)) - diag s) *ᵥ v) ^ 2 ≤
      η ^ 2 * length v ^ 2) :
    length ((c • (∑ a, avg s (U a))) *ᵥ psi s v - psi s v) ≤ 5 * m * η * length v := by
  let e := (c • (∑ a, Z s (U a)) - diag s) *ᵥ v
  let z := fun a => avg s (U a) *ᵥ psi s v - amp s k *ᵥ (Z s (U a) *ᵥ v)
  have h₀ : 0 ≤ η := le_trans (by positivity) hη
  have h₁ : Real.sqrt k * length e ≤ η * length v := by
    apply le_of_sq_le_sq _ (mul_nonneg h₀ (length_nonneg v))
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    exact hq
  have h₂ : length (c • (∑ a, z a)) ≤ 3 * m * η * length v := by
    rw [length_smul, abs_of_nonneg hc]
    calc
      _ ≤ c * ∑ _ : α, 3 * η * length v := by
        refine mul_le_mul_of_nonneg_left ((length_sum z).trans ?_) hc
        exact Finset.sum_le_sum fun a _ => vector hs hs' (hu a) (hu' a) hη v (hXi a)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hc']; ring
  have h₃ : length (amp s k *ᵥ e) ≤ 2 * (η * length v) := by
    refine (amp_le hs hs' k e).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (by norm_num)
  have he :
      (c • (∑ a, avg s (U a))) *ᵥ psi s v - psi s v =
        c • (∑ a, z a) + amp s k *ᵥ e + (amp s k *ᵥ (diag s *ᵥ v) - psi s v) := by
    simp only [z, e, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.sum_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum, Finset.sum_sub_distrib, smul_sub]
    abel
  rw [he]
  refine (length_add _ _).trans ((add_le_add
    ((length_add _ _).trans (add_le_add h₂ h₃)) (amp_vector hs hs' hη v)).trans ?_)
  have hn := mul_nonneg h₀ (length_nonneg v)
  linarith only [mul_nonneg (sub_nonneg.mpr hm) hn, hn]

end CapacityPositivity.FilterVector
end
end

/- Positivity.Score -/
section
/-!
# The two scalar tests in Section IV

Here `B` denotes the squared norm of the input vector and `b` the squared
norm of the weighted vector. The estimates are homogeneous, so they also
cover a zero input. The hypotheses on the small-penalty branch state which
operator estimates must be supplied by recovery and normalization.
-/

noncomputable section

namespace CapacityPositivity

/-- The signed score before the error from realizing words by channels. -/
def penalizedScore (m η B b P W : ℝ) : ℝ :=
  W - 3 / 4 * b - B / 100 - (m ^ 2 + 1) / η ^ 2 * P

/-- The realization and filtering errors together leave a margin of `B/125`.
This holds with the same formula on either side of the penalty cutoff. -/
theorem penalizedScore_bound {m η B b P W val : ℝ}
    (hη : 0 < η) (hB : 0 ≤ B) (hb : 0 ≤ b) (hP : 0 ≤ P) (hW : W ≤ m ^ 2 * B)
    (hsmall : P ≤ η ^ 2 * B → W ≤ val * b + B / 1000) :
    penalizedScore m η B b P W + B / 1000 ≤ max 0 (val - 3 / 4) * b - B / 125 := by
  unfold penalizedScore
  by_cases hp : P ≤ η ^ 2 * B
  · have h₀ : 0 ≤ (m ^ 2 + 1) / η ^ 2 * P := by positivity
    have h₁ := mul_le_mul_of_nonneg_right (le_max_right 0 (val - 3 / 4)) hb
    linarith only [h₀, h₁, hsmall hp]
  · have h₀ : (m ^ 2 + 1) * B ≤ (m ^ 2 + 1) / η ^ 2 * P := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc
        _ = (m ^ 2 + 1) * (η ^ 2 * B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge hp) (by positivity)
    have h₁ := mul_nonneg (le_max_left 0 (val - 3 / 4)) hb
    linarith only [h₀, h₁, hW, hB, hb]

/-- Even value `3/4` forces nonpositivity. The upper bound is strict for `B > 0`. -/
theorem penalizedScore_low {m η B b P W val G : ℝ}
    (hη : 0 < η) (hB : 0 ≤ B) (hb : 0 ≤ b) (hP : 0 ≤ P) (hW : W ≤ m ^ 2 * B)
    (hsmall : P ≤ η ^ 2 * B → W ≤ val * b + B / 1000)
    (hG : G ≤ penalizedScore m η B b P W + B / 1000) (hval : val ≤ 3 / 4) :
    G ≤ -(B / 125) := by
  have h := hG.trans (penalizedScore_bound hη hB hb hP hW hsmall)
  rwa [max_eq_left (sub_nonpos.mpr hval), zero_mul, zero_sub] at h

section FiniteGame

/- A question index denotes a pair of questions. Each answer index denotes
a pair of answers, allowing the number of answers to depend on the question. -/
variable {Q : Type*} [Fintype Q] {A : Q → Type*} [∀ q, Fintype (A q)]

/-- Conditional score for one question pair. The scale `c` is the product
of the two question scales and `V` is the acceptance weight. -/
def questionScore {α : Type*} [Fintype α] (c : ℝ) (V u : α → ℝ) : ℝ :=
  ∑ a, c * V a * u a

/-- Expectation over the question distribution. -/
def gameAverage (μ f : Q → ℝ) : ℝ := ∑ q, μ q * f q

private theorem questionScore_le {α : Type*} [Fintype α] {m c δ : ℝ} {V u w : α → ℝ}
    (hc : 0 ≤ c) (hcard : c * Fintype.card α = m ^ 2) (hV : ∀ a, 0 ≤ V a ∧ V a ≤ 1)
    (hδ : 0 ≤ δ) (hu : ∀ a, u a ≤ w a + δ) :
    questionScore c V u ≤ questionScore c V w + m ^ 2 * δ := by
  have h : (∑ _ : α, c * δ) = m ^ 2 * δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hcard]
    ring
  rw [questionScore, questionScore, ← h, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  calc
    _ ≤ c * V a * (w a + δ) :=
      mul_le_mul_of_nonneg_left (hu a) (mul_nonneg hc (hV a).1)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc (hV a).2) hδ)

private theorem gameAverage_le {μ f : Q → ℝ} {r : ℝ}
    (hμ : ∀ q, 0 ≤ μ q) (hunit : ∑ q, μ q = 1) (hf : ∀ q, f q ≤ r) :
    gameAverage μ f ≤ r := by
  calc
    _ ≤ ∑ q, μ q * r := Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_left (hf q) (hμ q)
    _ = r := by rw [← Finset.sum_mul, hunit, one_mul]

/-- A pointwise upper bound on each answer contribution controls the full score. -/
theorem gameScore_le {m B : ℝ} {μ c : Q → ℝ} {V u : ∀ q, A q → ℝ}
    (hμ : ∀ q, 0 ≤ μ q) (hunit : ∑ q, μ q = 1) (hc : ∀ q, 0 ≤ c q)
    (hcard : ∀ q, c q * Fintype.card (A q) = m ^ 2)
    (hV : ∀ q a, 0 ≤ V q a ∧ V q a ≤ 1) (hB : 0 ≤ B) (hu : ∀ q a, u q a ≤ B) :
    gameAverage μ (fun q => questionScore (c q) (V q) (u q)) ≤ m ^ 2 * B := by
  apply gameAverage_le hμ hunit
  intro q
  have h := questionScore_le (hc q) (hcard q) (hV q) hB (u := u q) (w := fun _ => 0)
    (fun a => by simpa only [zero_add] using hu q a)
  simpa [questionScore] using h

/-- Sum the two orientation errors. The `9η` error is per answer pair,
while the `11m²η` normalization error is per question pair. -/
theorem gameScore_recovered {m η B b : ℝ} {μ c l r : Q → ℝ}
    {V u w : ∀ q, A q → ℝ}
    (hμ : ∀ q, 0 ≤ μ q) (hunit : ∑ q, μ q = 1) (hc : ∀ q, 0 ≤ c q)
    (hcard : ∀ q, c q * Fintype.card (A q) = m ^ 2)
    (hV : ∀ q a, 0 ≤ V q a ∧ V q a ≤ 1) (hB : 0 ≤ B) (hη : 0 < η)
    (hu : ∀ q a, u q a ≤ w q a + 9 * η * B)
    (hw : ∀ q, questionScore (c q) (V q) (w q) ≤
      (l q + r q) / 2 * b + 11 * m ^ 2 * η * B) :
    gameAverage μ (fun q => questionScore (c q) (V q) (u q)) ≤
      (gameAverage μ l + gameAverage μ r) / 2 * b + 20 * m ^ 2 * η * B := by
  have he : 20 * m ^ 2 * η * B = ∑ q, μ q * (20 * m ^ 2 * η * B) := by
    rw [← Finset.sum_mul, hunit, one_mul]
  unfold gameAverage
  rw [he, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have h := questionScore_le (hc q) (hcard q) (hV q) (by positivity) (hu q)
  calc
    _ ≤ μ q * ((l q + r q) / 2 * b + 20 * m ^ 2 * η * B) := by
      apply mul_le_mul_of_nonneg_left _ (hμ q)
      linarith only [h, hw q]
    _ = _ := by ring

/-- Positive realized score forces a strategy above the closed threshold.
The witness lives in the strategy type `S` used by the recovery step. -/
theorem gameScore_witness {S : Type*} {win : S → Q → ℝ}
    {m η B b P G : ℝ} {μ c : Q → ℝ} {V u : ∀ q, A q → ℝ}
    (hμ : ∀ q, 0 ≤ μ q) (hunit : ∑ q, μ q = 1) (hc : ∀ q, 0 ≤ c q)
    (hcard : ∀ q, c q * Fintype.card (A q) = m ^ 2)
    (hV : ∀ q a, 0 ≤ V q a ∧ V q a ≤ 1) (hB : 0 ≤ B) (hu : ∀ q a, u q a ≤ B)
    (hb : 0 ≤ b) (hb' : b ≤ B / 4) (hP : 0 ≤ P)
    (hη : 0 < η) (hsize : m ^ 2 * η = 1 / 100000)
    (hrec : P ≤ η ^ 2 * B → ∃ (w : ∀ q, A q → ℝ) (l r : S),
      (∀ q a, u q a ≤ w q a + 9 * η * B) ∧
      ∀ q, questionScore (c q) (V q) (w q) ≤
        (win l q + win r q) / 2 * b + 11 * m ^ 2 * η * B)
    (hG : G ≤ penalizedScore m η B b P
      (gameAverage μ (fun q => questionScore (c q) (V q) (u q))) + B / 1000)
    (hpos : 0 < G) : ∃ a : S, 391 / 500 < gameAverage μ (win a) := by
  by_contra! hn
  have hW := gameScore_le hμ hunit hc hcard hV hB hu
  have h := hG.trans (penalizedScore_bound (val := 391 / 500) hη hB hb hP hW (by
    intro hp
    obtain ⟨w, l, r, hw, hwin⟩ := hrec hp
    refine (gameScore_recovered hμ hunit hc hcard hV hB hη hw hwin).trans ?_
    have hpair : (gameAverage μ (win l) + gameAverage μ (win r)) / 2 ≤ 391 / 500 := by
      linarith only [hn l, hn r]
    apply add_le_add (mul_le_mul_of_nonneg_right hpair hb)
    rw [mul_assoc 20, hsize]
    linarith only [hB]))
  norm_num at h
  linarith only [h, hb', hpos]

end FiniteGame

/-- The high-value branch, in the variable `h = 1 / (1 + t)`. -/
theorem highScore_integral (p : ℝ) :
    (∫ h : ℝ in 0..1, (p - 3 / 4) * (h * (1 - h)) - 11 / 1000) =
      (p - 3 / 4) / 6 - 11 / 1000 := by
  have h₀ : (fun h : ℝ => h * (1 - h)) = fun h => h - h ^ 2 := by
    funext h
    ring
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, h₀,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_id, integral_pow, intervalIntegral.integral_const, smul_eq_mul]
  norm_num
  ring

theorem highScore_pos {p s : ℝ} (hp : 9 / 10 < p) (hs : 0 < s) :
    0 < s * ∫ h : ℝ in 0..1, (p - 3 / 4) * (h * (1 - h)) - 11 / 1000 := by
  rw [highScore_integral]
  exact mul_pos hs (by linarith)

end CapacityPositivity
end
end

/- Positivity.FilterScore -/
section
/-!
# Score and penalty for a finite synchronous game

Each question and answer selects one letter. The two players can use the
same alphabet since their effects are recovered from opposite sides of
the pencil. Auxiliary letters never enter the commutator penalty.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding.Table

open FilterVector
open scoped Matrix

variable (t : Table)

abbrev Letters (t : Table) (I : Type*) := Fin t.questions → Fin t.answers → I
abbrev QPair (t : Table) := Fin t.questions × Fin t.questions
abbrev APair (t : Table) := Fin t.answers × Fin t.answers

def size : ℕ := t.questions * t.answers + 2
def scale : ℝ := (t.questions : ℝ) + 2 / t.answers
def eta : ℝ := 1 / (100000 * (t.size : ℝ) ^ 2)
def degree : ℕ := 10 ^ 10 * t.size ^ 4

theorem size_ge : 2 ≤ (t.size : ℝ) := by
  unfold size
  push_cast
  exact le_add_of_nonneg_left (by positivity)

theorem scale_nonneg : 0 ≤ t.scale := by unfold scale; positivity

theorem scale_card : t.scale * Fintype.card (Fin t.answers) = (t.size : ℝ) := by
  have h : 0 < (t.answers : ℝ) := by unfold answers; positivity
  rw [Fintype.card_fin, scale, add_mul, div_mul_cancel₀ _ h.ne', size]
  push_cast
  rfl

theorem scale_sq_card : t.scale ^ 2 * Fintype.card t.APair = (t.size : ℝ) ^ 2 := by
  rw [Fintype.card_prod, Nat.cast_mul, ← sq, ← mul_pow, t.scale_card]

theorem eta_pos : 0 < t.eta := by
  have h : 0 < (t.size : ℝ) := lt_of_lt_of_le (by norm_num) t.size_ge
  unfold eta
  positivity

theorem size_eta : (t.size : ℝ) ^ 2 * t.eta = 1 / 100000 := by
  have h : 0 < (t.size : ℝ) := lt_of_lt_of_le (by norm_num) t.size_ge
  unfold eta
  field_simp

theorem degree_eta : 1 / Real.sqrt (t.degree + 1 : ℝ) ≤ t.eta := by
  have h : 0 < (t.size : ℝ) := lt_of_lt_of_le (by norm_num) t.size_ge
  apply one_div_le_one_div_of_le (by positivity)
  rw [Real.le_sqrt (by positivity) (by positivity), degree]
  push_cast
  linarith

def weights (q : t.QPair) := t.μ q.1 q.2

def acceptWeight (q : t.QPair) (a : t.APair) : ℝ :=
  if t.D q.1 q.2 a.1 a.2 then 1 else 0

theorem weights_nonneg (q : t.QPair) : 0 ≤ t.weights q := by
  unfold weights μ
  split_ifs <;> positivity

theorem weights_sum : ∑ q, t.weights q = 1 := by
  rw [Fintype.sum_prod_type]
  by_cases h : t.totalWeight = 0
  · have hq : 0 < t.questions := Nat.succ_pos _
    let x : Fin t.questions := ⟨0, hq⟩
    have he (y : Fin t.questions) : y.val = 0 ↔ y = x := by change y.val = x.val ↔ y = x; exact Fin.ext_iff.symm
    simp [weights, μ, h, he, ite_and]
  · simp only [weights, μ, if_neg h, ← Finset.sum_div, ← Nat.cast_sum]
    exact div_self (Nat.cast_ne_zero.mpr h)

theorem acceptWeight_range (q : t.QPair) (a : t.APair) :
    0 ≤ t.acceptWeight q a ∧ t.acceptWeight q a ≤ 1 := by
  unfold acceptWeight
  split <;> norm_num

variable {I ι : Type*} [Fintype ι] (x : t.Letters I)

/-- Average the two orientations before summing over the game. -/
def symmPair (p : I → I → ℝ) (q : t.QPair) (a : t.APair) : ℝ :=
  (p (x q.1 a.1) (x q.2 a.2) + p (x q.2 a.2) (x q.1 a.1)) / 2

def rawPair (A B : I → Matrix ι ι ℂ) (v : ι → ℂ) (i j : I) : ℝ :=
  pair (A i *ᵥ v) (B j *ᵥ v)

def score (A B : I → Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  gameAverage t.weights fun q =>
    questionScore (t.scale ^ 2) (t.acceptWeight q) (t.symmPair x (rawPair A B v) q)

theorem score_eq_value (A B : I → Matrix ι ι ℂ) (v : ι → ℂ) :
    t.score x A B v = t.value (fun i a j b =>
      t.scale ^ 2 * t.symmPair x (rawPair A B v) (i,j) (a,b)) := by
  simp only [score, gameAverage, questionScore, Fintype.sum_prod_type, value, weights,
    acceptWeight, mul_comm, mul_assoc]

variable [DecidableEq ι] (h j : ι → ℝ) (A B : I → Matrix ι ι ℂ) (v : ι → ℂ)

def questionError (q : Fin t.questions) : ℝ :=
  length ((t.scale • (∑ a, A (x q a)) - diag h) *ᵥ v) ^ 2 +
  length ((t.scale • (∑ a, B (x q a)) - diag j) *ᵥ v) ^ 2

def letterError (q : Fin t.questions) (a : Fin t.answers) : ℝ :=
  length (Xi h (A (x q a)) t.degree *ᵥ v) ^ 2 +
  length (Xi j (B (x q a)) t.degree *ᵥ v) ^ 2

def penalty : ℝ :=
  (t.degree : ℝ) * (∑ q, t.questionError x h j A B v q) +
    ∑ q, ∑ a, t.letterError x h j A B v q a

theorem penalty_nonneg : 0 ≤ t.penalty x h j A B v := by
  unfold penalty questionError letterError
  positivity

theorem questionError_le (q : Fin t.questions) :
    (t.degree : ℝ) * t.questionError x h j A B v q ≤ t.penalty x h j A B v := by
  unfold penalty
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ => ?_) (Finset.mem_univ q)) (by positivity)) ?_
  · unfold questionError; positivity
  · unfold letterError; positivity

theorem letterError_le (q : Fin t.questions) (a : Fin t.answers) :
    t.letterError x h j A B v q a ≤ t.penalty x h j A B v := by
  have h₁ : ∀ i b, 0 ≤ t.letterError x h j A B v i b := by
    intros; unfold letterError; positivity
  unfold penalty
  refine le_add_of_nonneg_of_le (by unfold questionError; positivity) ?_
  refine (Finset.single_le_sum (fun b _ => h₁ q b) (Finset.mem_univ a)).trans ?_
  exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun b _ => h₁ i b) (Finset.mem_univ q)

end CapacityPositivity.GameEncoding.Table
end
end

/- Positivity.WordsScalar -/
section
/-!
# Primitive recursive coefficients of the word expansion

All denominators used by the compiler are positive. The central binomial
coefficients are generated by exact integer division in a recurrence.
-/

namespace CapacityPositivity.Words

open Noncomputability GameEncoding

def fraction (m n : ℕ) : Fraction := (m,0,n-1)
def coeff (n : ℕ) := fraction (Nat.centralBinom n) (4 ^ n)
def questionScale (t : Table) := fraction t.size t.answers
def gameScale (t : Table) :=
  ((questionScale t).times (questionScale t)).times (fraction 1 (4 * t.denominator))
def penaltyScale (t : Table) : Fraction := ((t.size ^ 2 + 1) * t.degree,0,0)

theorem fraction_val (m n : ℕ) (hn : 0 < n) : (fraction m n).val = m / (n : ℝ) := by
  rw [Fraction.val_eq, fraction]
  simp only [Nat.cast_zero, sub_zero, ← Nat.cast_add_one, Nat.sub_add_cancel hn]

theorem coeff_val (n : ℕ) : (coeff n).val = filterCoeff n := by
  rw [coeff, fraction_val _ _ (by positivity), filterCoeff, Nat.cast_pow, Nat.cast_ofNat]

theorem questionScale_val (t : Table) : (questionScale t).val = t.scale := by
  have ha : 0 < t.answers := Nat.succ_pos _
  rw [questionScale, fraction_val _ _ ha, div_eq_iff (by positivity : (t.answers : ℝ) ≠ 0)]
  simpa only [Fintype.card_fin] using t.scale_card.symm

theorem gameScale_val (t : Table) :
    (gameScale t).val * (4 * (t.denominator : ℝ)) = t.scale ^ 2 := by
  have h : 0 < t.denominator := by exact_mod_cast t.denominator_pos
  rw [gameScale, RationalMatrix.val_times, RationalMatrix.val_times, questionScale_val,
    fraction_val _ _ (by positivity), Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, mul_assoc,
    div_mul_cancel₀ _ (by positivity), mul_one, sq]

theorem penaltyScale_val (t : Table) :
    (penaltyScale t).val = ((t.size : ℝ) ^ 2 + 1) / t.eta ^ 2 := by
  rw [penaltyScale, Fraction.val_eq, Table.degree, Table.eta]
  push_cast
  rw [sub_zero, zero_add, div_one, one_div, inv_pow, div_inv_eq_mul]
  ring

section Effective
open Primrec

theorem natPow_rec : Primrec₂ fun m n : ℕ => m ^ n := by
  refine ((nat_rec' (h := fun (z : ℕ × ℕ) (r : ℕ × ℕ) => r.2 * z.1)
    snd (const 1) (nat_mul.comp (snd.comp snd) (fst.comp fst)).to₂).of_eq (g := fun z : ℕ × ℕ => z.1 ^ z.2) ?_).to₂
  rintro ⟨m,n⟩
  change Nat.rec 1 (fun _ a => a * m) n = m ^ n
  induction n with
  | zero => exact (pow_zero m).symm
  | succ n ih => rw [pow_succ]; exact congrArg (· * m) ih

theorem centralBinom_rec : Primrec Nat.centralBinom := by
  let step := fun n a : ℕ => 2 * (2 * n + 1) * a / (n + 1)
  have h : Primrec₂ step :=
    nat_div.comp (nat_mul.comp (nat_mul.comp (const 2) (succ.comp (nat_mul.comp (const 2) fst)))
      snd) (succ.comp fst)
  refine (nat_rec₁ 1 h).of_eq ?_
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    change step n (Nat.rec 1 step n) = _
    rw [ih, show step n (Nat.centralBinom n) =
      2 * (2 * n + 1) * Nat.centralBinom n / (n + 1) from rfl,
      ← Nat.succ_mul_centralBinom_succ, Nat.mul_div_cancel_left _ (Nat.succ_pos n)]

theorem fraction_rec : Primrec₂ fraction :=
  fst.pair ((const 0).pair (nat_sub.comp snd (const 1)))

theorem coeff_rec : Primrec coeff :=
  fraction_rec.comp centralBinom_rec (natPow_rec.comp (const 4) .id)

theorem questions_rec : Primrec Table.questions := succ.comp fst

theorem answers_rec : Primrec Table.answers := succ.comp (fst.comp snd)

theorem size_rec : Primrec Table.size :=
  nat_add.comp (nat_mul.comp questions_rec answers_rec) (const 2)

theorem degree_rec : Primrec Table.degree :=
  nat_mul.comp (const (10 ^ 10)) (natPow_rec.comp size_rec (const 4))

theorem questionScale_rec : Primrec questionScale := fraction_rec.comp size_rec answers_rec

theorem winning_rec : Primrec Table.winning :=
  fst.comp (snd.comp (Table.game_rec.comp .id (const 0)))

theorem denominator_rec : Primrec Table.denominator := by
  refine (nat_div.comp (snd.comp (snd.comp (Table.game_rec.comp .id (const 0)))) (const 3)).of_eq ?_
  intro t
  exact Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)

theorem gameScale_rec : Primrec gameScale :=
  Fraction.times_rec.comp (Fraction.times_rec.comp questionScale_rec questionScale_rec)
    (fraction_rec.comp (const 1) (nat_mul.comp (const 4) denominator_rec))

theorem penaltyScale_rec : Primrec penaltyScale :=
  (nat_mul.comp (succ.comp (natPow_rec.comp size_rec (const 2))) degree_rec).pair (const (0,0))

end Effective

end CapacityPositivity.Words
end


