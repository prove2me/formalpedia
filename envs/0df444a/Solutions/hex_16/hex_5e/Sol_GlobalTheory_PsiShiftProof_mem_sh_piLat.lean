-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.mem_sh_piLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:43:46.773071+00:00
-- url     : https://prove2.me/submissions/3a41c797-a495-4fb2-a24f-d4b11d7c93c8

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_d5.hex_8a.Thm_GlobalTheory_PhiGam_mem_sh_iff_smul_mem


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
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l] {n : ℕ}
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {s : ℤ} {y : Fin n → k⸨X⸩} : y ∈ sh s (piLat k n) ↔ ∀ i, y i ∈ Dp k s := by
  simp only [Dp, mem_sh_iff_smul_mem, piLat, Submodule.mem_pi, Set.mem_univ, true_imp_iff, Pi.smul_apply]
end GlobalTheory.PsiShiftProof
