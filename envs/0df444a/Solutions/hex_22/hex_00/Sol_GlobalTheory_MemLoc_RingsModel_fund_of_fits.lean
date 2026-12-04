-- Prove2me | solution 1 for GlobalTheory.MemLoc.RingsModel.fund_of_fits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:16.741454+00:00
-- url     : https://prove2.me/submissions/5b0a6e6c-5cb1-4b86-8f3a-05ee12391055

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_ac.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRGaloisInvariantsEqFinExt
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_ec.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisGaloisActionFontaineTEqCyclotomic
import Definitions.hex_5f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFontaineTEqMul
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLaws
import Definitions.hex_d2.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IotaInjOfTensorInj
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_MemLoc_RingsModel_qB_of_fits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.RingsModel
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P} {T : LocTied l P AI} {C : Core l}
namespace GlobalTheory.MemLoc.RingsModel
theorem _root_.solution (h : Fits T C) : C.Fund := by
  intro b hφ hF
  obtain ⟨b, rfl⟩ := T.eB.surjective b
  obtain ⟨K⟩ : Nonempty (FinExt l) := ⟨⟨⊥, inferInstance⟩⟩
  obtain ⟨c, hc⟩ := (P.PD K).fund b
    (by rw [P.PD_φ]; apply T.eB.injective; rw [T.frob, hφ])
    (by rw [T.fil, P.PD_ι, h.ι]; exact hF)
  exact ⟨c, by rw [← qB_of_fits h, hc]⟩
end GlobalTheory.MemLoc.RingsModel
