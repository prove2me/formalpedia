-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.BT.OpsModel.quotOrder_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:16:32.581945+00:00
-- url     : https://prove2.me/submissions/e8986257-5f1f-498c-bbb8-25dac7321f24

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
