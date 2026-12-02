-- Prove2me | solution 1 for AesGcmPlain.E256.tail_x5_pg
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T09:00:21.825941+00:00
-- url     : https://prove2.me/submissions/70ef47e5-418d-4b3c-bafd-9a78a11fdce8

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
import Definitions.hex_16.hex_24.Def_PlnG000
import Theorems.hex_8d.hex_cf.Thm_AesGcmAllFw_add_add_ofNat_pg

section
-- module Solutions.AesGcmDebianAllPlainF.E256.TailRun
/-! # The segments of the enc-128 tail -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

/-- `x4 - x0` at the tail: the bytes left. -/
theorem tail_x5_pg_oai (E : REnv g m0 R) {k : Nat} {s : State} (I : TailIn pl ex g m0 k s)
    (hb : 16 * g.N < 2 ^ 64) :
    s.regs.regs 4#5 - s.regs.regs 0#5 = BitVec.ofNat 64 (16 * (g.N - k)) := by
  have kN := I.kN
  rw [I.xo 4#5 (by decide), E.r4, I.x0]
  rw [show 16 * g.N = 16 * k + 16 * (g.N - k) by omega, ← add_add_ofNat_pg]
  bv_omega

end

end AesGcmPlain.E256
end

theorem solution : type_of% @AesGcmPlain.E256.tail_x5_pg_oai := @AesGcmPlain.E256.tail_x5_pg_oai
