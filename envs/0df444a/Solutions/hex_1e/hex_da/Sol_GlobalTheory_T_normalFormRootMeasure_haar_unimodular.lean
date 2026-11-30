-- Prove2me | solution 1 for GlobalTheory.T.normalFormRootMeasure_haar_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:58:02.912759+00:00
-- url     : https://prove2.me/submissions/ceb52b5b-135c-4bc3-bc59-df6454ec6310

import Mathlib
import Definitions.hex_95.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormRootMeasureHaarUnimodular
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_61.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormRootMeasureHaarUnimodularStatement
import Theorems.hex_10.hex_d8.Thm_GlobalTheory_Amp_RootMeas_normR_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (γ : Mat k r) (s : ℝ) (μR : Measure (Mt k r)), 0 < s → NormR k r γ s μR → IsClosedSub k r (Rset k r γ) ∧ IsHaarOn (Rset k r γ) μR ∧ IsUnimod (Rset k r γ) μR ∧ NormR k r γ⁻¹ s (μR.map (conjM γ)) := by
  first | exact @GlobalTheory.Amp.RootMeas.normR_facts | exact GlobalTheory.Amp.RootMeas.normR_facts | (intros; apply GlobalTheory.Amp.RootMeas.normR_facts <;> assumption)
end _root_.GlobalTheory.T
