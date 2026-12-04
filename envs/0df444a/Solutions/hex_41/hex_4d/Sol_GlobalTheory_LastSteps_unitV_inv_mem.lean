-- Prove2me | solution 1 for GlobalTheory.LastSteps.unitV_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:28:20.240329+00:00
-- url     : https://prove2.me/submissions/2e898c31-0b34-49ba-a471-81235bd279d4

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Theorems.hex_0a.hex_bd.Thm_GlobalTheory_LastSteps_mem_Zmu_of_pow_pred
import Theorems.hex_d1.hex_f8.Thm_GlobalTheory_LastSteps_char_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {K : Type} [Field K]
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.LastSteps
theorem _root_.solution (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (a : E) : (LocE.unitV χ a)⁻¹ ∈ Zmu K (qOf P) := by
  unfold LocE.unitV
  split_ifs
  · exact mem_Zmu_of_pow_pred (by rw [inv_pow, char_pow, inv_one])
  · rw [inv_zero]; exact zero_mem _
end GlobalTheory.LastSteps
