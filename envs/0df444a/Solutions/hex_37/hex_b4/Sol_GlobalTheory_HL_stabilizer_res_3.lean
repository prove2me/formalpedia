-- Prove2me | solution 3 for GlobalTheory.HL.stabilizer_res
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:25:33.843681+00:00
-- url     : https://prove2.me/submissions/5a85f712-ffbd-4426-9b97-488f9081de74

import Mathlib
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_a2.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitMassEqOfFiniteDoubleCosetsStatement
import Definitions.hex_f1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeRelIndexPiUnivEqFinprod
import Definitions.hex_f8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassGenusRestrictedProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HL
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.HL
theorem solution {P : Type} [Group P] (R : Subgroup P) {Y : Type} [MulAction P Y] (y : Y) :
    MulAction.stabilizer R y = (MulAction.stabilizer P y).subgroupOf R := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold MulAction.stabilizer; try unfold subgroupOf; first | rfl | ring | abel | norm_num | simp_all | grind)
