-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GradLine.detOn_mul_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:19:01.768827+00:00
-- url     : https://prove2.me/submissions/ef2eebc9-ad39-47a3-acbe-ae0475b5b197

import Mathlib
import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableFlagLocalSizesUnitary
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_76.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FlagFacts
import Definitions.hex_a5.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFacts
import Theorems.hex_d1.hex_d2.Thm_GlobalTheory_CompanionTheory_GradLine_eT_keeps
import Theorems.hex_ee.hex_c9.Thm_GlobalTheory_CompanionTheory_GradLine_keeps_of_mem
import Theorems.hex_d8.hex_4d.Thm_GlobalTheory_CompanionTheory_GradLine_detOn_eT
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Finset
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GradLine
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S GlobalTheory.FlagMeas Formalism.MainNotions.S GlobalTheory.CompanionTheory.GradFlag
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.CompanionTheory.GradLine
theorem _root_.solution (hG : IsGrad ε A) {m : Formalism.REAL.UJ ε} (hm : m ∈ flagM ε (W A)) (t : ℝ) :
    detOn (uMat (m * aLine hG t)) (Vm A) = detOn (uMat m) (Vm A) * Real.exp (-((rk A : ℝ) * t)) := by
  change detOn (uMat m * eT A t) (Vm A) = _
  rw [GlobalTheory.RealInd.detOn_mul (keeps_of_mem hm) (eT_keeps hG.2.2.1 t), detOn_eT hG.2.2.1]
end GlobalTheory.CompanionTheory.GradLine
