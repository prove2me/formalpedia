-- Prove2me | solution 1 for GlobalTheory.CycRing.ga_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:38:28.401885+00:00
-- url     : https://prove2.me/submissions/d9b920ee-3847-4dfd-a905-9f749f4b9437

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_38.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPrimitiveRootSubIsUnitOfDvdSubOne
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
import Theorems.hex_c1.hex_fa.Thm_GlobalTheory_CycRing_sb_X
import Theorems.hex_d0.hex_99.Thm_GlobalTheory_PsiShiftProof_opp_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CycRing
open scoped LaurentSeries PowerSeries
open PowerSeries GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare GlobalTheory.PsiShiftProof
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
namespace GlobalTheory.CycRing
theorem _root_.solution : ga k l X = onePlusPow k l (1 + l : ℕ) - 1 := by rw [opp_nat]; exact sb_X _ _
end GlobalTheory.CycRing
