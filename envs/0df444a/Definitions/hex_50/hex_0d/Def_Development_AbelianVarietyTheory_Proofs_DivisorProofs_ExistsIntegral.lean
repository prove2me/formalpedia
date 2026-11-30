-- Prove2me | Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:49:37.536079+00:00
-- url     : https://prove2.me/theorems/500d0cf8-9889-484f-956b-259b066f425b
-- title:
--   Exists Integral
-- statement:
--   Definitions and structural lemmas for Exists Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegral.lean

import Mathlib
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
namespace GlobalTheory.SchwartzPettis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
theorem tendsto_weight (f : 𝓢(V, ℂ)) (k n : ℕ) :
    Tendsto (fun x : V => ‖x‖ ^ k • iteratedFDeriv ℝ n f x) (coclosedCompact V) (𝓝 0) := by
  haveI := FiniteDimensional.proper_real V
  rw [coclosedCompact_eq_cocompact, tendsto_zero_iff_norm_tendsto_zero]
  obtain ⟨C, hC0, hC⟩ := f.decay (k + 1) n
  have h1 : Tendsto (fun x : V => C * ‖x‖⁻¹) (cocompact V) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := V))).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [(tendsto_norm_cocompact_atTop (E := V)).eventually_gt_atTop 0] with x hx
  rw [norm_smul, norm_pow, norm_norm, ← div_eq_mul_inv, le_div_iff₀ hx]
  refine le_trans (le_of_eq ?_) (hC x)
  ring
def wD (k n : ℕ) : 𝓢(V, ℂ) →ₗ[ℂ] C(OnePoint V, V [×n]→L[ℝ] ℂ) where
  toFun f := OnePoint.continuousMapMk ⟨fun x => ‖x‖ ^ k • iteratedFDeriv ℝ n f x,
    (continuous_norm.pow k).smul ((f.smooth n).continuous_iteratedFDeriv le_rfl)⟩ 0 (tendsto_weight f k n)
  map_add' f g := by
    ext1 x
    induction x using OnePoint.rec with
    | infty => exact (add_zero _).symm
    | coe x =>
      show ‖x‖ ^ k • iteratedFDeriv ℝ n (⇑f + ⇑g) x = ‖x‖ ^ k • iteratedFDeriv ℝ n f x + ‖x‖ ^ k • iteratedFDeriv ℝ n g x
      rw [iteratedFDeriv_add_apply (f.smooth n).contDiffAt (g.smooth n).contDiffAt, smul_add]
  map_smul' c f := by
    ext1 x
    induction x using OnePoint.rec with
    | infty => exact (smul_zero c).symm
    | coe x =>
      show ‖x‖ ^ k • iteratedFDeriv ℝ n (c • ⇑f) x = c • ‖x‖ ^ k • iteratedFDeriv ℝ n f x
      rw [iteratedFDeriv_const_smul_apply (f.smooth n).contDiffAt, smul_comm]
variable {T : Type} [MeasurableSpace T] {μ : Measure T}
end GlobalTheory.SchwartzPettis
end


