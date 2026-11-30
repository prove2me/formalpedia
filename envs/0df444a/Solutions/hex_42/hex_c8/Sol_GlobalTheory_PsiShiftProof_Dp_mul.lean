-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.Dp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:56:00.031462+00:00
-- url     : https://prove2.me/submissions/539655cf-21e6-4e47-8fed-3eb9039d2d16

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_ee.hex_46.Thm_GlobalTheory_PsiShiftProof_mem_Dp
import Theorems.hex_27.hex_06.Thm_GlobalTheory_PhiGam_sh_le_sh_of_le
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_PhiGam_vv_ne_zero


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
variable {k : Type} [Field k]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {s t u : ℤ} {x y : k⸨X⸩} (hx : x ∈ Dp k s) (hy : y ∈ Dp k t) (h : u ≤ s + t) :
    x * y ∈ Dp k u := by
  obtain ⟨a, rfl⟩ := mem_Dp.1 hx
  obtain ⟨b, rfl⟩ := mem_Dp.1 hy
  refine sh_le_sh_of_le h _ (mem_Dp.2 ⟨a * b, ?_⟩)
  rw [zpow_add₀ (vv_ne_zero k), map_mul]; ring
end GlobalTheory.PsiShiftProof
