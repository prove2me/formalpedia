-- Prove2me | solution 1 for AesGcmKenc192.ghash_acc_e192
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T20:37:56.489275+00:00
-- url     : https://prove2.me/submissions/9fb7f2f1-f692-4588-8353-28092488d079

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_da.hex_f0.Def_AesGcmDebian_InputNoWrap
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_a7.hex_b7.Def_Ke192B000
import Theorems.hex_8f.hex_91.Thm_AesGcmKenc192_y_length_e192

section
-- module Solutions.AesGcmKencC192.Kdec_Ctr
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

/-! ## GHASH over byte strings -/

theorem ghashFrom_eq (H : BitVec 128) (xi m : List (BitVec 8)) :
    ghashFrom H xi m = bytesOfBlock (G H (blockOfBytes xi) ((chunks16 m).map blockOfBytes)) := rfl

/-! ## Aggregated GHASH -/

end AesGcmKdec
end

section
-- module Solutions.AesGcmKencC192.Kenc192_GlueMain
/-! # The contract on a nonempty input -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Sp80038D

theorem ghash_acc_e192_oai {g : LG} {m0 : Memory} (L : Layout g m0) :
    ghashFrom g.H g.xi g.y = bytesOfBlock (g.acc g.N) := by
  rw [AesGcmKdec.ghashFrom_eq, LG.acc, List.take_of_length_le (by rw [y_length_e192 L])]

end AesGcmKenc192
end

theorem solution : type_of% @AesGcmKenc192.ghash_acc_e192_oai := @AesGcmKenc192.ghash_acc_e192_oai
