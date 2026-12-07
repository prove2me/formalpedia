-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgBaseCnt.fac_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:12:24.048109+00:00
-- url     : https://prove2.me/submissions/36dfa6f1-791e-4a43-96f4-816f96bcd539

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_35.hex_11.Def_Development_WeilBound_CoreStatements_ThetaDilations_SdTransport
import Definitions.hex_98.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_SummableAbsNormRpow
import Definitions.hex_62.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountingFormulaOfComponents
import Theorems.hex_d5.hex_30.Thm_GlobalTheory_CompanionTheory_RgBaseCnt_eR_cases
import Theorems.hex_43.hex_f5.Thm_GlobalTheory_CompanionTheory_RgBaseCnt_one_lt_q

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.SiegelWeilFormula.Densx PositivityTheory.Rg.Base1
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgBaseCnt
variable {F : Type} [Field F] [NumberField F] (E : Type) [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.RgBaseCnt
theorem _root_.solution {s : ℝ} (hs : 0 < s) (v : HeightOneSpectrum (𝓞 F)) : 0 < fac E s v := by
  have h1 : (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_q v) (by linarith)
  have h2 : 0 < (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by linarith [one_lt_q v]) _
  unfold fac
  rcases eR_cases E v with h | h <;> rw [h] <;> linarith
end GlobalTheory.CompanionTheory.RgBaseCnt
