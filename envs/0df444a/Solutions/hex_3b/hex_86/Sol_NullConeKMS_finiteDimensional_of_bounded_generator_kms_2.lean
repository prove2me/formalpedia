-- Prove2me | solution 2 for NullConeKMS.finiteDimensional_of_bounded_generator_kms
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T00:51:55.600068+00:00
-- url     : https://prove2.me/submissions/41bef8b8-2ef9-41b1-9d9a-dd8b6a795479

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The bounded-generator KMS criterion on the full bounded-operator algebra.
See Sherwood, §4.1, https://doi.org/10.5281/zenodo.24572346. -/

namespace NullConeKMS
open scoped InnerProductSpace
open ContinuousLinearMap NormedSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "𝓑" => (H →L[ℂ] H)

private def basisCopy {ι : Type*} (b : HilbertBasis ι ℂ H) (j : ι ↪ ι) :
    H →ₗᵢ[ℂ] H :=
  (b.orthonormal.comp j j.injective).orthogonalFamily.linearIsometry.comp
    b.repr.toLinearIsometry

private theorem basisCopy_apply {ι : Type*} (b : HilbertBasis ι ℂ H) (j : ι ↪ ι) (i : ι) :
    basisCopy b j (b i) = b (j i) := by
  classical
  change (b.orthonormal.comp j j.injective).orthogonalFamily.linearIsometry
    (b.repr (b i)) = b (j i)
  rw [b.repr_self, OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply, one_smul]
  rfl

private theorem basisCopy_adjoint_zero {ι : Type*} (b : HilbertBasis ι ℂ H)
    (j k : ι ↪ ι) (disjoint : ∀ m n, j m ≠ k n) (i : ι) :
    star (basisCopy b j).toContinuousLinearMap (b (k i)) = 0 := by
  apply b.repr.injective
  apply lp.ext
  funext m
  simpa only [b.repr_apply_apply, star_eq_adjoint, adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap, basisCopy_apply, map_zero, lp.coeFn_zero,
    Pi.zero_apply] using b.orthonormal.inner_eq_zero (disjoint m i)

/-- An infinite-dimensional complex Hilbert space splits into two orthogonal copies of itself. -/
private theorem two_isometries (infinite : ¬ FiniteDimensional ℂ H) :
    ∃ u v : 𝓑, star u * u = 1 ∧ star v * v = 1 ∧ u * star u + v * star v = 1 := by
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  let : Infinite ι := not_finite_iff_infinite.mp fun finite => by
    let := Fintype.ofFinite ι
    exact infinite (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  have cardinality : Cardinal.mk (ι ⊕ ι) = Cardinal.mk ι := by
    simpa only [Cardinal.mk_sum, Cardinal.lift_id] using
      Cardinal.add_eq_left (Cardinal.aleph0_le_mk ι) (le_rfl : Cardinal.mk ι ≤ Cardinal.mk ι)
  let e := (Cardinal.eq.mp cardinality).some
  let left : ι ↪ ι := ⟨fun i => e (Sum.inl i), e.injective.comp Sum.inl_injective⟩
  let right : ι ↪ ι := ⟨fun i => e (Sum.inr i), e.injective.comp Sum.inr_injective⟩
  have disjoint (i j : ι) : left i ≠ right j := fun h => Sum.inl_ne_inr (e.injective h)
  let u := (basisCopy b left).toContinuousLinearMap
  let v := (basisCopy b right).toContinuousLinearMap
  have hu : star u * u = 1 :=
    u.isometry_iff_adjoint_comp_self.mp (basisCopy b left).isometry
  have hv : star v * v = 1 :=
    v.isometry_iff_adjoint_comp_self.mp (basisCopy b right).isometry
  refine ⟨u, v, hu, hv, ContinuousLinearMap.ext_on (s := Set.range b) ?_ ?_⟩
  · rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, b.dense_span,
      Submodule.top_coe]
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j with
    | inl j =>
      have hit : star u (b (left j)) = b j := by
        rw [← show u (b j) = b (left j) from basisCopy_apply b left j]
        exact congrArg (fun A : 𝓑 => A (b j)) hu
      have zero : star v (b (left j)) = 0 :=
        basisCopy_adjoint_zero b right left (fun m n => (disjoint n m).symm) j
      change (u * star u + v * star v) (b (left j)) = b (left j)
      simp only [add_apply, mul_apply_eq_comp, hit, zero, map_zero, add_zero]
      exact basisCopy_apply b left j
    | inr j =>
      have hit : star v (b (right j)) = b j := by
        rw [← show v (b j) = b (right j) from basisCopy_apply b right j]
        exact congrArg (fun A : 𝓑 => A (b j)) hv
      have zero : star u (b (right j)) = 0 := basisCopy_adjoint_zero b left right disjoint j
      change (u * star u + v * star v) (b (right j)) = b (right j)
      simp only [add_apply, mul_apply_eq_comp, hit, zero, map_zero, zero_add]
      exact basisCopy_apply b right j

/-- Positivity and a self-adjoint element of expectation one give positive mass on the unit. -/
private theorem unit_re_pos (τ : 𝓑 →ₗ[ℂ] ℂ) (positive : ∀ a, 0 ≤ (τ (star a * a)).re)
    {z : 𝓑} (hz : IsSelfAdjoint z) (normalized : τ z = 1) : 0 < (τ 1).re := by
  let expectation : 𝓑 →ₗ[ℝ] ℝ := RCLike.reLm.comp (τ.restrictScalars ℝ)
  change 0 < expectation 1
  have nonnegative (a : 𝓑) : 0 ≤ expectation (star a * a) := positive a
  have expectation_z : expectation z = 1 := by
    change (τ z).re = 1
    rw [normalized, Complex.one_re]
  have unit_nonnegative : 0 ≤ expectation 1 := by simpa using nonnegative 1
  by_contra! nonpos
  have unit_zero : expectation 1 = 0 := le_antisymm nonpos unit_nonnegative
  have square_nonnegative : 0 ≤ expectation (z * z) := by
    simpa [hz.star_eq] using nonnegative z
  let c := expectation (z * z) + 1
  have test := nonnegative (z - c • (1 : 𝓑))
  have expand : star (z - c • (1 : 𝓑)) * (z - c • (1 : 𝓑)) =
      (z * z - c • z) - (c • z - (c * c) • (1 : 𝓑)) := by
    simp [star_smul, hz.star_eq, sub_mul, mul_sub, smul_sub, smul_smul]
  rw [expand] at test
  simp only [map_sub, map_smul, expectation_z, unit_zero, smul_eq_mul, mul_one,
    mul_zero, sub_zero] at test
  dsimp [c] at test
  linarith

/-- The all-operator KMS boundary identity for the bounded self-adjoint generator `K`
at inverse temperature `β` forces the Hilbert space to be finite-dimensional.
The identity uses the dynamics `A ↦ exp(itK) * A * exp(-itK)`.
The functional is complex-linear, positive on squares, and normalized at the identity. -/
theorem _root_.solution (K : 𝓑) (selfAdjoint : IsSelfAdjoint K)
    (β : ℝ) (ω : 𝓑 →ₗ[ℂ] ℂ) (normalized : ω 1 = 1)
    (positive : ∀ a, 0 ≤ (ω (star a * a)).re)
    (kms : ∀ a b, ω (a * b) = ω (b * exp (-(β • K)) * a * exp (β • K))) :
    FiniteDimensional ℂ H := by
  let +nondep : NormedAlgebra ℚ 𝓑 := .restrictScalars ℚ ℂ _
  let s : 𝓑 := β • K
  let half : 𝓑 := (1 / 2 : ℝ) • s
  let g := exp half
  let d := exp s
  let dInv := exp (-s)
  change ∀ a b, ω (a * b) = ω (b * dInv * a * d) at kms
  have hs : IsSelfAdjoint s := by
    change star (β • K) = β • K
    simp [star_smul, selfAdjoint.star_eq]
  have hh : IsSelfAdjoint half := by
    change star ((1 / 2 : ℝ) • s) = (1 / 2 : ℝ) • s
    simp [star_smul, hs.star_eq]
  have hg : IsSelfAdjoint g := hh.exp
  have hInv : IsSelfAdjoint dInv := hs.neg.exp
  have square : g * g = d := by
    change exp half * exp half = exp s
    rw [← exp_add_of_commute (Commute.refl half)]
    congr 1
    dsimp [half]
    rw [← add_smul]
    norm_num
  have inv_left : dInv * d = 1 := by
    change exp (-s) * exp s = 1
    rw [← exp_add_of_commute (Commute.refl s).neg_left, neg_add_cancel, exp_zero]
  have inv_right : d * dInv = 1 := by
    change exp s * exp (-s) = 1
    rw [← exp_add_of_commute (Commute.refl s).neg_right, add_neg_cancel, exp_zero]
  have centralizer (a : 𝓑) : ω (g * a) = ω (a * g) := calc
    ω (g * a) = ω (a * dInv * g * d) := kms g a
    _ = ω (a * (dInv * (g * d))) := by rw [mul_assoc, mul_assoc]
    _ = ω (a * g) := by
      rw [show g * d = d * g by simp [← square, mul_assoc],
        ← mul_assoc dInv d g, inv_left, one_mul]
  let τ : 𝓑 →ₗ[ℂ] ℂ :=
    ω.comp ((LinearMap.mulLeft ℂ g).comp (LinearMap.mulRight ℂ g))
  have sandwich (a : 𝓑) : τ a = ω (g * (a * g)) := rfl
  have weighted (a : 𝓑) : τ a = ω (a * d) := by
    rw [sandwich, centralizer, mul_assoc, square]
  have trace (a b : 𝓑) : τ (a * b) = τ (b * a) := calc
    τ (a * b) = ω (a * (b * d)) := by rw [weighted, mul_assoc]
    _ = ω ((b * d) * dInv * a * d) := kms a (b * d)
    _ = τ (b * a) := by rw [mul_assoc b d dInv, inv_right, mul_one, weighted]
  have trace_positive (a : 𝓑) : 0 ≤ (τ (star a * a)).re := by
    simpa only [sandwich, star_mul, hg.star_eq, mul_assoc] using positive (a * g)
  have trace_mass : 0 < (τ 1).re := by
    apply unit_re_pos τ trace_positive hInv
    rw [weighted, inv_left, normalized]
  by_contra infinite
  obtain ⟨u, v, hu, hv, ranges⟩ := two_isometries infinite
  have doubling : τ 1 = τ 1 + τ 1 := calc
    τ 1 = τ (u * star u + v * star v) := congrArg τ ranges.symm
    _ = τ 1 + τ 1 := by rw [map_add, trace u, trace v, hu, hv]
  have real_doubling := congrArg Complex.re doubling
  simp only [Complex.add_re] at real_doubling
  linarith

end
end NullConeKMS
