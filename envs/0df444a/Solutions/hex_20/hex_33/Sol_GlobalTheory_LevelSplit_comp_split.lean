-- Prove2me | solution 1 for GlobalTheory.LevelSplit.comp_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:44.996485+00:00
-- url     : https://prove2.me/submissions/1502042d-3a16-41e4-a751-07c5d58866a8

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_5d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelSubgroupOpenNeighbourhood
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelSplit
open scoped Matrix
open GlobalTheory.WeilM
variable {R : Type} [CommRing R] {B : Type} [Ring B] [Algebra R B]
namespace GlobalTheory.LevelSplit
theorem _root_.solution {e : R} (he : e * e = e) (X : B) : (e • (X - 1) + 1) * ((1 - e) • (X - 1) + 1) = X := by
  have h : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, h, zero_smul, zero_add, mul_one, one_mul,
    ← add_assoc, ← add_smul, add_sub_cancel, one_smul, sub_add_cancel]
end GlobalTheory.LevelSplit
