-- Prove2me | solution 1 for AesGcmPlain.D192.notin_25_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:47:02.458741+00:00
-- url     : https://prove2.me/submissions/b1209e3b-7634-4db1-a5c5-ce7a6a7b09d9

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
-- module Solutions.AesGcmDebianAllPlainD.D192.TailRun
/-! # The tail of the dec-192 kernel (`+0x7b4 … +0x9ac`): from `TailIn k` to the epilogue

`T0` loads ciphertext block `k` and decrypts it into `x7:x6`; the `T` cascade (`b.gt` after
`cmp x5, #48/#32/#16`, `x5 = 16 (N - k)`) enters `C3`, `C2`, `C1` or `F1` with `N - k` blocks to go
(`TC k (N - k)`); each `C` stores the pending plaintext, hashes the ciphertext block in `v5` and
loads and decrypts the next; `F1`, `shl`, `F2` hash the last block, store its plaintext, the
counter word and `Xi`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-! ## The last block -/

theorem notin_25_pd_oai {r : BitVec 5} (h : 25 ≤ r.toNat) (l : List (BitVec 5))
    (hl : ∀ x ∈ l, x.toNat < 25) : r ∉ l :=
  fun hm => by have := hl r hm; omega

end AesGcmPlain.D192
end

theorem solution : type_of% @AesGcmPlain.D192.notin_25_pd_oai := @AesGcmPlain.D192.notin_25_pd_oai
