-- Prove2me | solution 1 for AesGcmKdw256.ks_of_tail_dd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:36:53.177167+00:00
-- url     : https://prove2.me/submissions/7a8a41e5-4d5c-430d-94c1-fb51d875579e

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ac.hex_4e.Def_KdwD000

section
-- module Solutions.AesGcmDebianAllKdecC.K256.TRunTS
/-! # The tail of the dec-256 kernel: `TStart` (`+0xef8 … +0xf2c`) and its branch -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem ks_of_tail_dd_oai {k : Nat} {s : State} (I : TailIn pl ex g m0 k s) (j : Nat) (hj : j < 8)
    (hjN : k + j < g.N) : KS g m0 (s.vregs.regs (BitVec.ofNat 5 j)) (k + j) :=
  fun p => I.keystream j hj p hjN

end

end AesGcmKdw256
end

theorem solution : type_of% @AesGcmKdw256.ks_of_tail_dd_oai := @AesGcmKdw256.ks_of_tail_dd_oai
