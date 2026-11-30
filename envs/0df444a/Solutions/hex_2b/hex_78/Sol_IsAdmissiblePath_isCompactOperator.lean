-- Prove2me | solution 1 for IsAdmissiblePath.isCompactOperator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:12.640369+00:00
-- url     : https://prove2.me/submissions/e49c9d06-4fd3-45bc-a9fb-886a72857f0d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_f1.hex_cc.Thm_exists_finite_approx_path
public import Theorems.hex_f6.hex_fd.Thm_isCompactOperator_subtypeL_comp
public import Theorems.hex_cc.hex_bc.Thm_IsAdmissiblePath_hasDerivWithinAt
public import Theorems.hex_86.hex_38.Thm_IsAdmissiblePath_continuousOn_generator

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
open IsAdmissiblePath
variable {b : ℝ} {U : ℝ → E →L[ℂ] E}
namespace IsAdmissiblePath
theorem _root_.solution (hU : IsAdmissiblePath b U) {t : ℝ} (ht : t ∈ Icc 0 b) :
    IsCompactOperator ((U t - 1 : E →L[ℂ] E) : E → E) := by
  have hfin : ∀ n : ℕ, ∃ (K : Submodule ℂ E) (_ : FiniteDimensional ℂ K)
      (V : ℝ → K →L[ℂ] K), ‖K.subtypeL ∘L V t ∘L K.orthogonalProjection +
        (1 - K.starProjection) - U t‖ ≤ 1 / (n + 1) := by
    intro n
    obtain ⟨K, hK, V, -, -, -, -, hV⟩ := exists_finite_approx_path hU.pos.le hU.start
      hU.unitary hU.hasDerivWithinAt hU.continuousOn_generator hU.posTraceClass ⊥
      (by positivity : (0 : ℝ) < 1 / (n + 1))
    exact ⟨K, hK, V, hV t ht⟩
  choose K hK V hV using hfin
  set F : ℕ → E →L[ℂ] E := fun n => (K n).subtypeL ∘L V n t ∘L (K n).orthogonalProjection +
    (1 - (K n).starProjection) - 1 with hF
  have hFc : ∀ n, IsCompactOperator (F n) := by
    intro n
    haveI := hK n
    have h1 := isCompactOperator_subtypeL_comp (K n) (V n t)
    have h2 := isCompactOperator_subtypeL_comp (K n) 1
    have : F n = (K n).subtypeL ∘L V n t ∘L (K n).orthogonalProjection -
        (K n).subtypeL ∘L 1 ∘L (K n).orthogonalProjection := by
      ext x
      simp only [hF, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply,
        Submodule.subtypeL_apply]
      rw [Submodule.starProjection_apply]
      abel
    rw [this]
    exact h1.sub h2
  refine isCompactOperator_of_tendsto (l := atTop) (F := F) ?_ (Eventually.of_forall hFc)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [hF]
  simp only [sub_sub_sub_cancel_right]
  exact hV n
end IsAdmissiblePath
