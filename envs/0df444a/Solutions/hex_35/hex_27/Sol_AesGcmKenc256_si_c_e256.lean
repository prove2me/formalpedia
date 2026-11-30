-- Prove2me | solution 1 for AesGcmKenc256.si_c_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T20:38:01.217722+00:00
-- url     : https://prove2.me/submissions/90836f05-eea4-45f3-a872-c7e76b7f2d37

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_b6.hex_88.Def_Ke256B000
import Definitions.hex_55.hex_2d.Def_Ke256B001

section
-- module Solutions.AesGcmKencC256.Fw_Vec
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_lo_self (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

end AesGcmFw
end

section
-- module Solutions.AesGcmKencC256.Kdec_Ctr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmKdec

open AesGcmDebian Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

/-! ## Counter mode, block by block -/

/-! ## The code's counter -/

/-- The block (SP 800-38D) held by the 16 bytes of the register value `v` is `v` with its bytes
reversed. -/
theorem blockOfBytes_leBytes (v : BitVec 128) :
    blockOfBytes (leBytes 16 v) =
      v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8 ++
      v.extractLsb' 32 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 56 8 ++
      v.extractLsb' 64 8 ++ v.extractLsb' 72 8 ++ v.extractLsb' 80 8 ++ v.extractLsb' 88 8 ++
      v.extractLsb' 96 8 ++ v.extractLsb' 104 8 ++ v.extractLsb' 112 8 ++ v.extractLsb' 120 8 := by
  have h : leBytes 16 v = [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
      v.extractLsb' 24 8, v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8,
      v.extractLsb' 56 8, v.extractLsb' 64 8, v.extractLsb' 72 8, v.extractLsb' 80 8,
      v.extractLsb' 88 8, v.extractLsb' 96 8, v.extractLsb' 104 8, v.extractLsb' 112 8,
      v.extractLsb' 120 8] := rfl
  rw [h]
  generalize v.extractLsb' 0 8 = a0, v.extractLsb' 8 8 = a1, v.extractLsb' 16 8 = a2,
    v.extractLsb' 24 8 = a3, v.extractLsb' 32 8 = a4, v.extractLsb' 40 8 = a5,
    v.extractLsb' 48 8 = a6, v.extractLsb' 56 8 = a7, v.extractLsb' 64 8 = a8,
    v.extractLsb' 72 8 = a9, v.extractLsb' 80 8 = a10, v.extractLsb' 88 8 = a11,
    v.extractLsb' 96 8 = a12, v.extractLsb' 104 8 = a13, v.extractLsb' 112 8 = a14,
    v.extractLsb' 120 8 = a15
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases i <;> simp

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

end AesGcmKdec
end

section
-- module Solutions.AesGcmKencC256.Kenc256_Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmKenc256

open Arm64 AesGcmFw

theorem ext8_lohi (n m : BitVec 128) : ext8 n m = lo m ++ hi n := ext8_eq m n

end AesGcmKenc256
end

section
-- module Solutions.AesGcmKencC256.Kenc256_BodyMath
/-! # The main loop body of the 256-bit encrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmKdec.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc256

open Arm64 AesGcmFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-! ## GHASH -/

theorem lo_x (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [lo, hi']
theorem hi_x (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi, hi']
theorem app_x (a b c d : BitVec 64) : (a ++ b) ^^^ (c ++ d) = ((a ^^^ c) ++ (b ^^^ d) : BitVec 128) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]; split <;> rfl

end AesGcmKenc256
end

section
-- module Solutions.AesGcmKencC256.Kenc256_LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes14` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc256

open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

theorem revD_eq (d : BitVec 64) : AesGcmFw.revD d = byteRev64 d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [AesGcmFw.revD, List.range', -BitVec.getLsbD_eq_getElem]
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

/-- The register `swap64 (rev64 v)` is the GCM block of the bytes of `v`. -/
theorem swap_rev64 (v : BitVec 128) :
    swap64 (AesGcmFw.rev64 v) = blockOfBytes (leBytes 16 v) := by
  rw [AesGcmKdec.blockOfBytes_leBytes]
  unfold swap64 AesGcmFw.rev64
  rw [lo_append, hi_append, revD_eq, revD_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

/-! ## The counter -/

/-! ## The cipher -/

/-! ## The table -/

end AesGcmKenc256
end

section
-- module Solutions.AesGcmKencC256.Kenc256_TlMath
/-! # Math for the tail `+0xbe0 … +0xf24` of the 256-bit encrypt kernel

Lane lemmas for the Karatsuba products of the tail stages, the counter decrement `sub4s`, the
partial GHASH sums over the tail blocks (`sL`, `sH`, `sM`) and their reduction, GHASH over `r`
output blocks, and memory facts for single 128-bit stores. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

/-! ## Lanes -/

theorem swap_xor (a b : BitVec 128) : swap64 (a ^^^ b) = swap64 a ^^^ swap64 b := by
  unfold swap64; rw [lo_x, hi_x, app_x]

theorem swap_swap (a : BitVec 128) : swap64 (swap64 a) = a := by
  unfold swap64; rw [lo_append, hi_append, hi_lo_self]

theorem ext8_self (a : BitVec 128) : ext8 a a = swap64 a := ext8_lohi a a

/-! ## The products of a tail stage, `x = rev64 v9 ^ t0`, `c = swap64 x` -/

/-! ## The counter decrement of the cascade -/

/-! ## Partial GHASH sums over the tail blocks

Tail block `q` (of `r`) is multiplied by `H^(r-q)`; `sL`, `sH`, `sM` are the three Karatsuba
accumulators after the first `q` blocks (registers `v17`, `v19`, `v18`). -/

theorem swap_zero' : swap64 (0 : BitVec 128) = 0 := by decide

/-- The block entering a stage: `rev64 v9 ^ t0`, halves swapped. -/
theorem stage_c (v9 v16 Y : BitVec 128) (q : Nat)
    (h16 : v16 = if q = 0 then ext8 Y Y else 0) :
    swap64 (AesGcmFw.rev64 v9 ^^^ v16) =
      tblk Y (fun _ => blockOfBytes (leBytes 16 v9)) q := by
  rw [swap_xor, swap_rev64, h16, tblk, BitVec.xor_comm]
  by_cases h : q = 0
  · rw [if_pos h, if_pos h, ext8_self, swap_swap]
  · rw [if_neg h, if_neg h, swap_zero']

/-! ## Memory -/

end AesGcmKenc256
end

section
-- module Solutions.AesGcmKencC256.Kenc256_TlInv
/-! # Invariants of the tail

With `k` blocks done on entry and `r = N - k` tail blocks:
* `CC k c s` — after `TStart` and `Casc1 … Casc(c-1)` (`1 ≤ c ≤ 8`), so `r ≤ 9 - c`: the first tail
  block is computed (`v9`), the counter registers are shifted down by `c - 1`, `v30` counts back.
* `SI k q i s` — at the entry of `Stage i` (`i ≤ 7`) or of `Fin` (`i = 8`), `q = i + r - 9` tail
  blocks stored and hashed into the Karatsuba sums `v17`/`v18`/`v19`, block `k + q` pending in `v9`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The block a stage hashes. -/
theorem si_c_e256_oai {k q i : Nat} {s : State} (I : SI pl ex g m0 k q i s) :
    swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5) = tb g k q := by
  rw [stage_c _ _ (g.acc k) q I.v16, I.v9]
  rfl

end

end AesGcmKenc256
end

theorem solution : type_of% @AesGcmKenc256.si_c_e256_oai := @AesGcmKenc256.si_c_e256_oai
