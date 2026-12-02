-- Prove2me | solution 1 for AesGcmPlain.D128.accHp_zero_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:48:21.133192+00:00
-- url     : https://prove2.me/submissions/7bd5df9a-118c-4bcb-8b1f-9a09215cc305

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_cb.hex_7b.Def_PlnD000

section
-- module Solutions.AesGcmDebianAllPlainD.D128.TailAcc
/-! # The GHASH accumulators of the dec-128 tail (`+0x814 … +0x8e8`)

The tail hashes its `r ≤ 4` blocks with the powers `H^r … H^1`; after some of them, with `m` still to
come, the three Karatsuba sums are `accLp H m cs`, `accHp H m cs`, `accMp H m cs` (as `accL` etc.,
each power raised by `m`). Each of `C3`, `C2`, `C1` adds one block, with the power `4`, `3`, `2`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

theorem accHp_zero_pd_oai (H : BitVec 128) : ∀ cs, accHp H 0 cs = accH H cs
  | [] => rfl
  | c :: cs => by simp only [accHp, accH, tw, Nat.add_zero, accHp_zero_pd_oai H cs]

end AesGcmPlain.D128
end

theorem solution : type_of% @AesGcmPlain.D128.accHp_zero_pd_oai := @AesGcmPlain.D128.accHp_zero_pd_oai
