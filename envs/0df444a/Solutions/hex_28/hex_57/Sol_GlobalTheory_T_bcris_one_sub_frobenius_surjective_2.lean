-- Prove2me | solution 2 for GlobalTheory.T.bcris_one_sub_frobenius_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:43:55.257089+00:00
-- url     : https://prove2.me/submissions/0378894b-dd03-48fa-9b8e-aec3d34c07d8

import Mathlib
import Definitions.hex_3f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisOneSubFrobeniusSurjective
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_c7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisOneSubFrobeniusSurjectiveStatement
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_MemLoc_one_sub_phi_onto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (C : Core l), C.OneSubPhiOnto := by
  first | exact @GlobalTheory.MemLoc.one_sub_phi_onto | exact GlobalTheory.MemLoc.one_sub_phi_onto | (intros; apply GlobalTheory.MemLoc.one_sub_phi_onto <;> assumption)
end _root_.GlobalTheory.T
