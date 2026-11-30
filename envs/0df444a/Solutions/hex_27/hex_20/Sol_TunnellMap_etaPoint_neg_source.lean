-- Prove2me | solution 1 for TunnellMap.etaPoint_neg_source
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:11:41.727898+00:00
-- url     : https://prove2.me/submissions/e67fd37d-c876-4529-bfb6-a2827300136e

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
import Theorems.hex_f0.hex_dd.Thm_TunnellMap_directionKey_negTriple
import Theorems.hex_f4.hex_86.Thm_TunnellMap_minusVector_ne_zero
import Theorems.hex_83.hex_08.Thm_TunnellMap_minusVector_neg_source
import Theorems.hex_61.hex_2c.Thm_TunnellMap_plusVector_ne_zero
import Theorems.hex_8f.hex_a5.Thm_TunnellMap_plusVector_neg_source
import Theorems.hex_b7.hex_34.Thm_TunnellMap_plus_minus_keys_ne
attribute [local simp] TunnellMap.directionKey_negTriple
attribute [local simp] TunnellMap.minusVector_neg_source
attribute [local simp] TunnellMap.plusVector_neg_source



set_option autoImplicit true
open TunnellMap
variable {n : ℤ}
namespace TunnellMap
theorem _root_.solution {n : ℤ} (s : BResidual n) (t : AResidual n) :
    etaPoint (negBResidual s) t = - etaPoint s t := by
  unfold etaPoint
  rw [plusVector_neg_source, minusVector_neg_source,
    directionKey_negTriple (minusVector_ne_zero s t),
    directionKey_negTriple (plusVector_ne_zero s t)]
  by_cases h : directionKey (plusVector s t) < directionKey (minusVector s t)
  · rw [if_neg (not_lt_of_gt h), if_pos h]
  · have h' : directionKey (minusVector s t) < directionKey (plusVector s t) :=
      lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (plus_minus_keys_ne s t))
    rw [if_pos h', if_neg h]
    norm_num
end TunnellMap
