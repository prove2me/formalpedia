-- Prove2me | solution 1 for AesGcmPlain.E256.spAligned_of_sp_pg
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:46:34.759233+00:00
-- url     : https://prove2.me/submissions/8025f392-f146-4241-b5c6-078784df24ee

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

section
-- module Solutions.AesGcmDebianAllPlainF.E256.Loop
/-! # The main loop of the enc-128 kernel (`+0x300 … +0x5bc`)

`loop_step`: one iteration (four blocks encrypted and written, the previous four hashed), the back
branch included; `loop_run`: from the loop head to the last batch `+0x5c0` with `4 B` blocks
written. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement}
  {ex : String → Option (State → State)}
  {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

theorem spAligned_of_sp_pg_oai {s t : State} (h : t.sp = s.sp) : t.spAligned = s.spAligned := by
  unfold State.spAligned; rw [h]

end

end AesGcmPlain.E256
end

theorem solution : type_of% @AesGcmPlain.E256.spAligned_of_sp_pg_oai := @AesGcmPlain.E256.spAligned_of_sp_pg_oai
