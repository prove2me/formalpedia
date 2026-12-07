-- Prove2me | solution 2 for AlgebraicCurve.Pic0.zsmul_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:19:02.341405+00:00
-- url     : https://prove2.me/submissions/16b5d8d8-ae4d-4708-8f9c-092df22c9c84

import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve
theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F] (m : ℤ) (D : Divisor.degZero (K := K) (F := F)) : m • Pic0.mk D = Pic0.mk (m • D) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
