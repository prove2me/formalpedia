-- Prove2me | solution 1 for GroundTheory.Global.infiniteAdelicChar_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:51:08.709515+00:00
-- url     : https://prove2.me/submissions/d60afa73-8e11-4c53-928e-a534ae65c90e

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_89.hex_4c.Thm_GroundTheory_Global_infinitePlaceIncl_fst
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_fa.hex_db.Thm_P2M_GroundTheory_Global_infiniteAdelicChar_apply__5e4b54b2c0db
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
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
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
theorem _root_.solution (w : InfinitePlace K) (z : w.Completion) :
    infiniteAdelicChar K w z = 𝐞 (-((w.mult : ℝ) * (extensionEmbedding w z).re)) := by
  classical
  rw [infiniteAdelicChar_apply', adelicChar_of_mem_invDifferentAdeles
    (mem_invDifferentAdeles.mpr (by rw [infinitePlaceIncl_snd]; exact zero_mem _)),
    infiniteTrace_apply, Finset.sum_eq_single w]
  · rw [infinitePlaceIncl_fst, Pi.single_eq_same]
  · intro u _ hu
    rw [infinitePlaceIncl_fst, Pi.single_eq_of_ne hu, map_zero, Complex.zero_re, mul_zero]
  · simp
end GroundTheory.Global
