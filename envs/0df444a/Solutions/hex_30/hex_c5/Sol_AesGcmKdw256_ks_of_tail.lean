-- Prove2me | solution 1 for AesGcmKdw256.ks_of_tail
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T19:52:51.824311+00:00
-- url     : https://prove2.me/submissions/a808e940-4c9f-4e94-a52f-d8ab4951f5db

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000

section
-- module Solutions.AesGcmDebianKdec.K256.TRunTS
/-! # The tail of the dec-256 kernel: `TStart` (`+0xef8 … +0xf2c`) and its branch -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem ks_of_tail_oai {k : Nat} {s : State} (I : TailIn pl ex g m0 k s) (j : Nat) (hj : j < 8)
    (hjN : k + j < g.N) : KS g m0 (s.vregs.regs (BitVec.ofNat 5 j)) (k + j) :=
  fun p => I.keystream j hj p hjN

end

end AesGcmKdw256
end

theorem solution : type_of% @AesGcmKdw256.ks_of_tail_oai := @AesGcmKdw256.ks_of_tail_oai
