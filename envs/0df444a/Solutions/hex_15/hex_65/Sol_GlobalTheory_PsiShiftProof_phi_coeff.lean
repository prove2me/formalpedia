-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.phi_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:45:16.284027+00:00
-- url     : https://prove2.me/submissions/ed8cacc5-d5d2-408b-9f1a-f8d499691125

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_0e.hex_6c.Thm_GlobalTheory_PsiLemmaCompare_phiPi_coeff_mul
import Theorems.hex_09.hex_1f.Thm_GlobalTheory_PsiLemmaCompare_phiPi_coeff_not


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
variable (k : Type) [Field k] (l : ℕ) [hl : Fact l.Prime]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution (x : k⸨X⸩) (m : ℤ) :
    (phiPi k l x).coeff m = if (l : ℤ) ∣ m then x.coeff (m / l) else 0 := by
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    rw [phiPi_coeff_mul, Int.mul_ediv_cancel_left _ (by exact_mod_cast hl.out.ne_zero)]
  · exact phiPi_coeff_not k l x m h
end GlobalTheory.PsiShiftProof
