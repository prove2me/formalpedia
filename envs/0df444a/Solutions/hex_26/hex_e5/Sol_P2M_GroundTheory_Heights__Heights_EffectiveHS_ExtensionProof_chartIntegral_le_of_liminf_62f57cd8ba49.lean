-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_le_of_liminf_62f57cd8ba49
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:54:57.735829+00:00
-- url     : https://prove2.me/submissions/d91aa522-a1a4-4a06-aede-0a5bca99ada1

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]
namespace GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
theorem _root_.solution (A : FinHolAtlas D U) (f : ℕ → Fin A.n → U → ℝ≥0∞)
    (g : Fin A.n → U → ℝ≥0∞) (B : ℝ≥0∞)
    (hf : ∀ m k, AEMeasurable (fun y => f m k ((A.chart k).symm y)) (volume.restrict (piece A k)))
    (hB : ∀ m, chartIntegral A (f m) ≤ B) (hg : ∀ k x, g k x ≤ liminf (fun m => f m k x) atTop) :
    chartIntegral A g ≤ B := by
  unfold chartIntegral at hB ⊢
  have h1 : ∀ k, ∫⁻ y in piece A k, g k ((A.chart k).symm y) ≤
      liminf (fun m => ∫⁻ y in piece A k, f m k ((A.chart k).symm y)) atTop := fun k =>
    (lintegral_mono fun y => hg k _).trans (lintegral_liminf_le' fun m => hf m k)
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  simp only [liminf_eq_iSup_iInf_of_nat]
  rw [ENNReal.finsetSum_iSup_of_monotone]
  · exact iSup_le fun N => (Finset.sum_le_sum fun k _ => iInf₂_le N le_rfl).trans (hB N)
  · intro k a b hab
    exact le_iInf₂ fun i hi => iInf₂_le i (hab.trans hi)
end GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
