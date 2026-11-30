-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.phi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:06:03.625788+00:00
-- url     : https://prove2.me/submissions/83557690-a8e6-4870-ab77-38f78ecc41b7

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_ce.hex_35.Thm_GlobalTheory_PsiShiftProof_mem_Dp_coeff
import Theorems.hex_15.hex_65.Thm_GlobalTheory_PsiShiftProof_phi_coeff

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
theorem _root_.solution {s : ℤ} {x : k⸨X⸩} (hx : x ∈ Dp k s) : phiPi k l x ∈ Dp k (l * s) := by
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl.out.pos
  rw [mem_Dp_coeff] at hx ⊢
  intro m hm
  rw [phi_coeff]
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    rw [Int.mul_ediv_cancel_left _ hl'.ne']
    exact hx q (lt_of_mul_lt_mul_left hm hl'.le)
  · rfl
end GlobalTheory.PsiShiftProof
