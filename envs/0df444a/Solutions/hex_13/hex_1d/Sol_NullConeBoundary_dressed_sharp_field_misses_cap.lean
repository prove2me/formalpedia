-- Prove2me | solution 1 for NullConeBoundary.dressed_sharp_field_misses_cap
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:24:23.028655+00:00
-- url     : https://prove2.me/submissions/421b527d-14ac-49e1-b37c-d490d32ce2f0

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
open MeasureTheory Filter Set
open scoped Topology


namespace NullConeBoundary
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def normalized (q : H) : H := (‖q‖⁻¹ : ℂ) • q
def score (e q : H) : ℝ := ‖inner ℂ e q‖^2

theorem unit_of_nonzero {q : H} (hq : q ≠ 0) : ‖normalized q‖ = 1 :=
  norm_smul_inv_norm hq

theorem normalized_score (e q : H) : score e (normalized q) = score e q / ‖q‖^2 := by
  simp [score, normalized, inner_smul_right, div_eq_mul_inv]
  ring

theorem residual_bounds_overlap (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric)
    {ψ : H} (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    (s : ℝ) (v : H) :
    |t-s| * ‖inner ℂ ψ v‖ ≤ ‖S v - (s : ℂ) • v‖ := by
  have identity : inner ℂ ψ (S v - (s : ℂ) • v) =
      ((t-s : ℝ) : ℂ) * inner ℂ ψ v := by
    rw [inner_sub_right, ← symm ψ v, eigen, inner_smul_left, inner_smul_right]
    simp only [Complex.conj_ofReal, Complex.ofReal_sub]
    ring
  have bound := norm_inner_le_norm (𝕜 := ℂ) ψ (S v - (s : ℂ) • v)
  rw [identity, norm_mul, Complex.norm_real, Real.norm_eq_abs, unit, one_mul] at bound
  exact bound

theorem sharp_orthogonal (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric)
    {ψ : H} (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    {s : ℝ} (apart : s ≠ t) {v : H} (sharp : S v = (s : ℂ) • v) :
    score ψ v = 0 := by
  have h := residual_bounds_overlap S symm unit eigen s v
  rw [sharp, sub_self, norm_zero] at h
  have pos := abs_pos.mpr (sub_ne_zero.mpr apart.symm)
  have hz := nonpos_of_mul_nonpos_right h pos
  simp [score, le_antisymm hz (norm_nonneg _)]

end
end NullConeBoundary
namespace NullConeBoundary
open MeasureTheory Set
noncomputable section
variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Y]

def areasWithOverlap (S : H →ₗ[ℂ] H) (e : H) : Set ℝ :=
  {s | ∃ v : H, ‖v‖ = 1 ∧ S v = (s : ℂ) • v ∧ score e v ≠ 0}

/-- Pick a unit vector at each distinct area that has nonzero overlap with e.
They are orthonormal. Their squared coefficients have countable support. -/
theorem countable_areas_with_overlap (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric) (e : H) :
    (areasWithOverlap S e).Countable := by
  classical
  let D := areasWithOverlap S e
  have witnesses (s : D) : ∃ v : H, ‖v‖ = 1 ∧ S v = (s.val : ℂ) • v ∧ score e v ≠ 0 :=
    s.property
  choose v hv using witnesses
  have orth : Orthonormal ℂ v := by
    refine ⟨fun s => (hv s).1, ?_⟩
    intro s t hn
    have diff : t.val ≠ s.val := fun h => hn (Subtype.ext h.symm)
    have zero := sharp_orthogonal S symm (hv s).1 (hv s).2.1 diff (hv t).2.1
    simpa [score] using zero
  have counted := (orth.inner_products_summable e).countable_support
  have support : Function.support (fun s : D => ‖inner ℂ (v s) e‖^2) = univ := by
    ext s
    simp only [Function.mem_support, mem_univ, iff_true]
    rw [norm_inner_symm (𝕜 := ℂ)]
    exact (hv s).2.2
  rw [support] at counted
  exact Set.countable_univ_iff.mp counted

end
end NullConeBoundary

namespace NullConeBoundary
open MeasureTheory Set
noncomputable section

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Y]

private theorem sharp_inner_ae_zero {π : Measure Y} {area : Y → ℝ}
    (meas : Measurable area) (regular : π.map area ≪ volume)
    (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric) (v : Y → H)
    (sharp : ∀ᵐ y ∂π, S (v y) = (area y : ℂ) • v y) (e : H) :
    ∀ᵐ y ∂π, inner ℂ e (v y) = 0 := by
  have hc := countable_areas_with_overlap S symm e
  have negligible : π (area ⁻¹' areasWithOverlap S e) = 0 := by
    rw [← Measure.map_apply meas hc.measurableSet]
    exact regular (hc.measure_zero volume)
  have outside : ∀ᵐ y ∂π, area y ∉ areasWithOverlap S e :=
    compl_mem_ae_iff.mpr negligible
  filter_upwards [outside, sharp] with y hout heig
  by_contra hne
  have nonzero : v y ≠ 0 := fun hz => hne (by simp [hz])
  apply hout
  refine ⟨normalized (v y), unit_of_nonzero nonzero, ?_, ?_⟩
  · unfold normalized
    rw [map_smul, heig, smul_comm]
  · rw [normalized_score]
    exact div_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr nonzero))

theorem dressed_sharp_inner_ae_zero {π : Measure Y} {area : Y → ℝ}
    (meas : Measurable area) (regular : π.map area ≪ volume)
    (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric) (v : Y → H)
    (sharp : ∀ᵐ y ∂π, S (v y) = (area y : ℂ) • v y)
    (e : H) (test : ℕ → H) (pullback dressed : Y → H) (scale : Y → ℂ)
    (approximable : ∀ᵐ y ∂π, pullback y ∈ closure (range test))
    (adjoint_identity : ∀ᵐ y ∂π, inner ℂ e (dressed y) =
      scale y * inner ℂ (pullback y) (v y)) :
    ∀ᵐ y ∂π, inner ℂ e (dressed y) = 0 := by
  have simultaneous : ∀ᵐ y ∂π, ∀ n, inner ℂ (test n) (v y) = 0 :=
    ae_all_iff.mpr (fun n => sharp_inner_ae_zero meas regular S symm v sharp (test n))
  filter_upwards [simultaneous, approximable, adjoint_identity] with y hy hclose hlink
  have hcont : Continuous (fun x : H => inner ℂ x (v y)) :=
    continuous_id.inner continuous_const
  have contained : range test ⊆ {x | inner ℂ x (v y) = 0} := by
    rintro _ ⟨n, rfl⟩
    exact hy n
  have hzero : inner ℂ (pullback y) (v y) = 0 :=
    (closure_minimal contained (isClosed_eq hcont continuous_const)) hclose
  rw [hlink, hzero, mul_zero]

theorem checked_dressed_sharp_field_misses_cap {π : Measure Y} {area : Y → ℝ}
    (meas : Measurable area) (regular : π.map area ≪ volume)
    (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric) (v : Y → H)
    (sharp : ∀ᵐ y ∂π, S (v y) = (area y : ℂ) • v y)
    (e : H) (test : ℕ → H) (pullback dressed : Y → H) (scale : Y → ℂ)
    (approximable : ∀ᵐ y ∂π, pullback y ∈ closure (range test))
    (adjoint_identity : ∀ᵐ y ∂π, inner ℂ e (dressed y) =
      scale y * inner ℂ (pullback y) (v y))
    (B w ε m : ℝ) (floor : m ≤ w) (small : ε < m) :
    B * (∫ y, score e (dressed y) ∂π) + ε < w := by
  have vanish : (fun y => score e (dressed y)) =ᵐ[π] (fun _ => (0 : ℝ)) := by
    filter_upwards
      [dressed_sharp_inner_ae_zero meas regular S symm v sharp e test pullback dressed
        scale approximable adjoint_identity] with y hy
    simp [score, hy]
  have hzero : (∫ y, score e (dressed y) ∂π) = 0 := by
    simpa using integral_congr_ae vanish
  rw [hzero, mul_zero, zero_add]
  exact small.trans_le floor

end
end NullConeBoundary


theorem solution {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]  {π : Measure Y} {area : Y → ℝ}
    (meas : Measurable area) (regular : π.map area ≪ volume)
    (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric) (v : Y → H)
    (sharp : ∀ᵐ y ∂π, S (v y) = (area y : ℂ) • v y)
    (e : H) (test : ℕ → H) (pullback dressed : Y → H) (scale : Y → ℂ)
    (approximable : ∀ᵐ y ∂π, pullback y ∈ closure (range test))
    (adjoint_identity : ∀ᵐ y ∂π, inner ℂ e (dressed y) =
      scale y * inner ℂ (pullback y) (v y))
    (B w ε m : ℝ) (floor : m ≤ w) (small : ε < m) :
    B * (∫ y, ‖inner ℂ e (dressed y)‖^2 ∂π) + ε < w := by
  exact NullConeBoundary.checked_dressed_sharp_field_misses_cap meas regular S symm v sharp e test pullback dressed scale approximable adjoint_identity B w ε m floor small
