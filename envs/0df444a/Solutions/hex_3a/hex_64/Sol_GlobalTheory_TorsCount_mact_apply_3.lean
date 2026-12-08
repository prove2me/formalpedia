-- Prove2me | solution 3 for GlobalTheory.TorsCount.mact_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:54.601146+00:00
-- url     : https://prove2.me/submissions/aa0a0f46-442a-460d-bbc5-e7d8dc1ae015

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructureStatement
import Definitions.hex_8c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_InZhIffKillsAdapted
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_a1.hex_81.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CardPrimaryTorsionTuplesKilledByMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsCount
variable {O : Type} [CommRing O] {n : ℕ}
variable {L : Type} [AddCommGroup L] [Module O L]
theorem solution (mu : Matrix (Fin n) (Fin n) O) (u : Fin n → L) (i : Fin n) : mact L mu u i = ∑ j, mu i j • u j := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold mact; first | rfl | simp_all | ring | omega | grind | aesop)
