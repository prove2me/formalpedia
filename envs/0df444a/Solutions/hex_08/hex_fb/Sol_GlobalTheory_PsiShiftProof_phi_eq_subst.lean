-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.phi_eq_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:03:00.57407+00:00
-- url     : https://prove2.me/submissions/d319ce00-09f9-4901-97e1-c8db8d853032

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_8d.hex_fb.Thm_GlobalTheory_PsiLemmaCompare_phiPi_eq
import Theorems.hex_1d.hex_b7.Thm_GlobalTheory_PsiLemmaCompare_substL_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution (x : k⸨X⸩) :
    phiPi k l x = substHom ((1 + PowerSeries.X : k⟦X⟧) ^ l - 1) (by simp) frob_ne x := by
  rw [phiPi_eq, FrobeniusBinomialReduction.frobπ, ← substL_eq, frob_eq]
end GlobalTheory.PsiShiftProof
