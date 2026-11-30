-- Prove2me | solution 1 for GlobalTheory.Theta0MeanCompare.absoluteMean_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:33:06.159128+00:00
-- url     : https://prove2.me/submissions/ca900987-743f-4d4b-9636-8bf09b7c66de

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_ad.hex_08.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AbsoluteLogMeanBounds
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitPosMeanOfPositivePart
import Theorems.hex_f2.hex_6b.Thm_GlobalTheory_Theta0MeanCompare_meanLog_eq
import Theorems.hex_35.hex_1e.Thm_GlobalTheory_Theta0MeanCompare_meanPosLog_eq
import Theorems.hex_b0.hex_90.Thm_GlobalTheory_Theta0MeanCompare_log_v_nonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Theta0MeanCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.Theta0MeanCompare
theorem _root_.solution :
    ((∃ C : ℝ, 0 ≤ C ∧ ∀ D : D7, SignedLogMeans.MeanLeC C D) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ D : D7, SignedLogMeans.PosMeanLeC C D) ↔ AbsoluteLogMeanBounds.AbsoluteMean := by
  constructor
  · rintro ⟨⟨C₁, hC₁, h1⟩, C₂, hC₂, h2⟩
    refine ⟨C₁ + C₂ + 1, by linarith, fun D cc δ M _ t hS L hL => ?_⟩
    have hL0 : 0 ≤ L := by
      have := log_v_nonneg D
      have := abs_nonneg (logDerivativeAtOne D)
      linarith
    have a1 := h1 D cc δ M t hS L hL
    have a2 := h2 D cc δ M t hS L hL
    rw [← meanLog_eq, ← meanPosLog_eq]
    have := mul_nonneg hC₁ hL0
    have := mul_nonneg hC₂ hL0
    constructor <;> nlinarith
  · rintro ⟨C, hC, h⟩
    refine ⟨⟨C, hC.le, fun D cc δ M _ t hS L hL => ?_⟩, C, hC.le, fun D cc δ M _ t hS L hL => ?_⟩
    · rw [meanLog_eq]; exact (h D cc δ M t hS L hL).1
    · rw [meanPosLog_eq]; exact (h D cc δ M t hS L hL).2
end GlobalTheory.Theta0MeanCompare
