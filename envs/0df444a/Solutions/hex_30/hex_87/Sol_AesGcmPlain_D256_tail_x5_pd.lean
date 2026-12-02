-- Prove2me | solution 1 for AesGcmPlain.D256.tail_x5_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:58:33.922616+00:00
-- url     : https://prove2.me/submissions/53744a8b-cf34-4e79-8b53-e19d655bc794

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
import Theorems.hex_f4.hex_4a.Thm_AesGcmAllFw_add_add_ofNat_pd

section
-- module Solutions.AesGcmDebianAllPlainD.D256.TailRun
/-! # The tail of the dec-128 kernel (`+0x7b4 … +0x9ac`): from `TailIn k` to the epilogue

`T0` loads ciphertext block `k` and decrypts it into `x7:x6`; the `T` cascade (`b.gt` after
`cmp x5, #48/#32/#16`, `x5 = 16 (N - k)`) enters `C3`, `C2`, `C1` or `F1` with `N - k` blocks to go
(`TC k (N - k)`); each `C` stores the pending plaintext, hashes the ciphertext block in `v5` and
loads and decrypts the next; `F1`, `shl`, `F2` hash the last block, store its plaintext, the
counter word and `Xi`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- `x4 - x0` at the tail: the bytes left. -/
theorem tail_x5_pd_oai (E : REnvD g) {k : Nat} {s : State} (I : TailIn pl ex g m0 k s)
    (hb : 16 * g.N < 2 ^ 64) :
    s.regs.regs 4#5 - s.regs.regs 0#5 = BitVec.ofNat 64 (16 * (g.N - k)) := by
  have kN := I.kN
  have e4 : s.regs.regs 4#5 = g.r0 4#5 := I.xk 4 (by decide)
  rw [e4, E.r4, I.x0]
  rw [show 16 * g.N = 16 * k + 16 * (g.N - k) by omega, ← add_add_ofNat_pd]
  bv_omega

end

/-! ## The last block -/

end AesGcmPlain.D256
end

theorem solution : type_of% @AesGcmPlain.D256.tail_x5_pd_oai := @AesGcmPlain.D256.tail_x5_pd_oai
