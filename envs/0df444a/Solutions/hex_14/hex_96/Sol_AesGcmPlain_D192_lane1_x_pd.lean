-- Prove2me | solution 1 for AesGcmPlain.D192.lane1_x_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:53:49.412346+00:00
-- url     : https://prove2.me/submissions/f9cc6d61-bd00-4fa0-bfe6-12410063b725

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
-- module Solutions.AesGcmDebianAllPlainD.Lanes
attribute [-simp] _root_.AesGcmPlain.shlS_vregs _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Lane algebra of the plain kernels' GHASH (after `AesGcmDebianAllKdec/TRunLem.lean`)

The 64-bit halves of `pmull`/`pmull2` operands, `ext #8`, `dup d, v.d[1]`, `ins`, `eor .8b`,
and the reduction constant `0xc2 << 56` produced by `movi v8.8b, #0xc2; shl d8, d8, #56`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain

open Arm64 AesGcmAllFw AesGcmKdec

theorem cst1 (i : Nat) : (18446744073709551615#128).getLsbD i = decide (i < 64) := by
  by_cases h : i < 128
  · interval_cases i <;> rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp; omega
theorem cst2 (i : Nat) :
    (340282366920938463444927863358058659840#128).getLsbD i = decide (64 ≤ i ∧ i < 128) := by
  by_cases h : i < 128
  · interval_cases i <;> rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp; omega

theorem lo_lane1 (v : BitVec 128) : lo (getSimdLane v 64 1) = hi v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, hi, getSimdLane, hi', show i < 128 by omega, show 64 + i < 128 by omega, cst1, cst2,
    -BitVec.getLsbD_eq_getElem]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.Step
/-! # One iteration of the dec-192 loop (`+0x2c4 … +0x57c`) in closed form

`R s pc = runI iD192L2 (shlS (runI iD192L1 s) pc)`. With `Pb s i` the input block `i` from `x0`
(read before any store of the iteration reaches it: `hd`), the iteration
* loads four input blocks, keeping the last two raw in `v6`, `v7` and the first two byte-reversed
  in `v4`, `v5` (hashed by the next iteration, `loop_ghash`);
* stores four output blocks at `x2` (`R_mem`): the two pending blocks (`v2 ⊕ K10`,
  `v7 ⊕ v3 ⊕ K10`) and the two counter blocks `v0`, `v1` finished on `P 0`, `P 1`;
* starts the counter blocks of the next iteration. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

theorem lane1_x_pd_oai (v : BitVec 128) (x : BitVec 64) :
    (getSimdLane v 64 1).truncate 64 ^^^ x = hi v ^^^ x := by
  rw [← lo_lane1]; rfl

end AesGcmPlain.D192
end

theorem solution : type_of% @AesGcmPlain.D192.lane1_x_pd_oai := @AesGcmPlain.D192.lane1_x_pd_oai
