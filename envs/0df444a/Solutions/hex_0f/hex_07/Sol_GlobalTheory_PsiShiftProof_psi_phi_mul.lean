-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.psi_phi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:08:35.668146+00:00
-- url     : https://prove2.me/submissions/9d2ee26f-ae39-4c30-80b4-4da0903bce12

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_69.hex_b2.Thm_GlobalTheory_PsiShiftProof_psi_assemble
import Theorems.hex_00.hex_ce.Thm_GlobalTheory_PsiLemmaCompare_assemble_bijective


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
theorem _root_.solution (a x : k⸨X⸩) : psiPi k l (phiPi k l a * x) = a * psiPi k l x := by
  obtain ⟨y, rfl⟩ := (assemble_bijective k l).2 x
  have : phiPi k l a * assemble k l y = assemble k l (fun j => a * y j) := by
    simp only [assemble, Finset.mul_sum, map_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, psi_assemble, psi_assemble]
end GlobalTheory.PsiShiftProof
