-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.BT.OpsModel.quotOrder_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:19:37.35165+00:00
-- url     : https://prove2.me/submissions/cee317b6-12b5-43c0-91ca-1bbb409b45a0

import Mathlib
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.OpsModel
open GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]
theorem solution (A : Subalgebra R (T → R)) : quotOrder (MonoidHom.id T) A = A := by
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
  | (try unfold quotOrder; try unfold MonoidHom.id; first | rfl | simp_all | ring | omega | grind | aesop)
