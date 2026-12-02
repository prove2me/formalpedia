-- Prove2me | solution 1 for AesGcmAllKenc256.acc_r_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:55:22.561621+00:00
-- url     : https://prove2.me/submissions/de4b1742-178c-4745-b605-b73aed1c7a28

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
import Definitions.hex_06.hex_8b.Def_Kd256B000
import Theorems.hex_c2.hex_d2.Thm_AesGcmAllKenc256_y_length_e256

section
-- module Solutions.AesGcmKencD256.AllGhash_Math
/-! # The code's Karatsuba products and reduction, in terms of `clmul`, `montReduce` and `•` -/

namespace AesGcmGh

open AesGcmDebian Polynomial AesGcmAllFw

/-! ## `polyMul` -/

/-! ## `montReduce` is linear -/

/-! ## The Karatsuba form of a 256-bit product -/

/-! ## The field -/

/-! ## Products against the twisted table -/

/-! ## GHASH -/

theorem G_append (H Y : BitVec 128) (a b : List (BitVec 128)) : G H Y (a ++ b) = G H (G H Y a) b := by
  simp [G, List.foldl_append]

end AesGcmGh
end

section
-- module Solutions.AesGcmKencD256.AllKenc_KdecCtr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmAllKencMath

open AesGcmDebian Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

theorem chunks16_length (x : List (BitVec 8)) (n : Nat) (hx : x.length = 16 * n) :
    (chunks16 x).length = n := by
  simp [chunks16, hx]; omega

theorem chunks16_getElem (x : List (BitVec 8)) (i : Nat) (hi : i < (chunks16 x).length) :
    (chunks16 x)[i] = (x.drop (16 * i)).take 16 := by
  simp [chunks16]

theorem chunks16_append (a b : List (BitVec 8)) (n : Nat) (ha : a.length = 16 * n) :
    chunks16 (a ++ b) = chunks16 a ++ chunks16 b := by
  unfold chunks16
  have h1 : ((a ++ b).length + 15) / 16 = n + (b.length + 15) / 16 := by
    simp [ha]; omega
  have h2 : (a.length + 15) / 16 = n := by omega
  rw [h1, h2, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi : i < n := List.mem_range.mp hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    simp [ha]; omega
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 2
    omega

/-! ## Counter mode, block by block -/

/-! ## The code's counter -/

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

end AesGcmAllKencMath
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_LoopMem
/-! # Memory facts for the loop: 128-bit stores, reads of unchanged cells, the table layout -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

/-! ## Stores -/

/-! ## Reads -/

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

theorem chunks16_map (l : List (BitVec 8)) (n : Nat) (hl : l.length = 16 * n) :
    chunks16 l = (List.range n).map fun j => (l.drop (16 * j)).take 16 := by
  apply List.ext_getElem
  · rw [AesGcmAllKencMath.chunks16_length l n hl]; simp
  · intro i h1 h2
    rw [AesGcmAllKencMath.chunks16_getElem]; simp

/-! ## The loop branch -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlMath
/-! # Math for the tail `+0xbe0 … +0xf24` of the 256-bit encrypt kernel

Lane lemmas for the Karatsuba products of the tail stages, the counter decrement `sub4s`, the
partial GHASH sums over the tail blocks (`sL`, `sH`, `sM`) and their reduction, GHASH over `r`
output blocks, and memory facts for single 128-bit stores. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

/-! ## Lanes -/

/-! ## The products of a tail stage, `x = rev64 v9 ^ t0`, `c = swap64 x` -/

/-! ## The counter decrement of the cascade -/

/-! ## Partial GHASH sums over the tail blocks

Tail block `q` (of `r`) is multiplied by `H^(r-q)`; `sL`, `sH`, `sM` are the three Karatsuba
accumulators after the first `q` blocks (registers `v17`, `v19`, `v18`). -/

/-- GHASH over the `r` output blocks after the first `j`. -/
theorem acc_r_e256_oai {g : LG} {m0 : Memory} (L : Layout g m0) (j r : Nat) (hj : j + r ≤ g.N) :
    G g.H (g.acc j) ((List.range r).map
      (fun i => blockOfBytes ((g.y.drop (16 * (j + i))).take 16))) = g.acc (j + r) := by
  have hy := y_length_e256 L
  unfold LG.acc
  rw [← G_append]
  congr 1
  have e : g.y.take (16 * (j + r)) = g.y.take (16 * j) ++ (g.y.drop (16 * j)).take (16 * r) := by
    rw [Nat.mul_add, List.take_add]
  have l1 : (g.y.take (16 * j)).length = 16 * j := by rw [List.length_take]; omega
  have l2 : ((g.y.drop (16 * j)).take (16 * r)).length = 16 * r := by
    rw [List.length_take, List.length_drop]; omega
  rw [e, AesGcmAllKencMath.chunks16_append _ _ j l1, List.map_append, chunks16_map _ r l2, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi'
  have hir : i < r := List.mem_range.mp hi'
  rw [Function.comp_apply, List.drop_take, List.take_take, List.drop_drop,
    Nat.min_eq_left (by omega), Nat.mul_add]

/-! ## Memory -/

end AesGcmAllKenc256
end

theorem solution : type_of% @AesGcmAllKenc256.acc_r_e256_oai := @AesGcmAllKenc256.acc_r_e256_oai
