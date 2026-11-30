-- Prove2me | solution 1 for GroundTheory.Global.adelicChar_infiniteAdeleInl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:40.8652+00:00
-- url     : https://prove2.me/submissions/2db2ad12-0f22-4c60-a2b6-205eac041422

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_1b.hex_f9.Thm_GroundTheory_Global_infiniteAdelicChar_apply
import Theorems.hex_46.hex_10.Thm_GroundTheory_Global_addChar_map_finsetSum
import Theorems.hex_98.hex_17.Thm_GroundTheory_Global_adelicChar_of_mem_invDifferentAdeles
import Theorems.hex_4d.hex_f0.Thm_GroundTheory_Global_infiniteTrace_apply
import Theorems.hex_3e.hex_b7.Thm_GroundTheory_Global_mem_invDifferentAdeles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd

set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (x : InfiniteAdeleRing K) :
    adelicChar K (infiniteAdeleInl x) = ∏ w : InfinitePlace K, infiniteAdelicChar K w (x w) := by
  rw [adelicChar_of_mem_invDifferentAdeles
    (mem_invDifferentAdeles.mpr (by rw [infiniteAdeleInl_snd]; exact zero_mem _)),
    infiniteAdeleInl_fst, infiniteTrace_apply, ← Finset.sum_neg_distrib, addChar_map_finsetSum]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [infiniteAdelicChar_apply]
end GroundTheory.Global
