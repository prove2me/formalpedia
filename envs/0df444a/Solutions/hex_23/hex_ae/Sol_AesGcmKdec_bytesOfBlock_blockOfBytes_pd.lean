-- Prove2me | solution 1 for AesGcmKdec.bytesOfBlock_blockOfBytes_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:46:08.383327+00:00
-- url     : https://prove2.me/submissions/a0464d33-0afe-4ca9-a1d2-65a04007b071

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

section
-- module Solutions.AesGcmDebianAllPlainD.Kdec.Base.Ctr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Sp80038D Fips197

/-! ## Chunks -/

/-! ## Counter mode, block by block -/

/-! ## The code's counter -/

/-! ## GHASH over byte strings -/

theorem bytesOfBlock_blockOfBytes_pd_oai (bs : List (BitVec 8)) (h : bs.length = 16) :
    bytesOfBlock (blockOfBytes bs) = bs := by
  match bs, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    unfold bytesOfBlock
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hk : k < 16 := by simpa using hk2
    rw [List.getElem_map, List.getElem_range]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb', blockOfBytes, List.foldl_cons, List.foldl_nil,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    interval_cases k <;> interval_cases j <;> simp

/-! ## Aggregated GHASH -/

end AesGcmKdec
end

theorem solution : type_of% @AesGcmKdec.bytesOfBlock_blockOfBytes_pd_oai := @AesGcmKdec.bytesOfBlock_blockOfBytes_pd_oai
