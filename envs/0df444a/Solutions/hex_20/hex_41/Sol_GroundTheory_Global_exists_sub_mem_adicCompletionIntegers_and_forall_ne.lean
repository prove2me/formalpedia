-- Prove2me | solution 1 for GroundTheory.Global.exists_sub_mem_adicCompletionIntegers_and_forall_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:54:05.905483+00:00
-- url     : https://prove2.me/submissions/ad217f92-671f-49f1-a099-05b7a3197a23

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_9f.hex_16.Thm_GroundTheory_Global_coe_sub_adicCompletion
import Theorems.hex_eb.hex_89.Thm_GroundTheory_Global_coe_mem_adicCompletionIntegers_iff
import Theorems.hex_e5.hex_bd.Thm_GroundTheory_Global_exists_valuation_sub_le_one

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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K))
    (y : v.adicCompletion K) :
    ∃ k : K, y - k ∈ v.adicCompletionIntegers K ∧
      ∀ u ≠ v, (k : u.adicCompletion K) ∈ u.adicCompletionIntegers K := by
  classical
  have hU : IsOpen {z : v.adicCompletion K | y - z ∈ v.adicCompletionIntegers K} :=
    (Valued.isOpen_valuationSubring (v.adicCompletion K)).preimage
      (continuous_const.sub continuous_id)
  obtain ⟨z, hz⟩ := (denseRange_algebraMap (K := K) v).exists_mem_open hU ⟨y, by simp⟩
  obtain ⟨k, hkS, hkn⟩ := exists_valuation_sub_le_one {v} (fun _ => z)
  refine ⟨k, ?_, fun u hu => ?_⟩
  · have h1 := (coe_mem_adicCompletionIntegers_iff v (k - z)).mpr (hkS v (Finset.mem_singleton_self v))
    have h2 : y - (k : v.adicCompletion K) =
        (y - (z : v.adicCompletion K)) - ((k - z : K) : v.adicCompletion K) := by
      rw [coe_sub_adicCompletion]
      ring
    rw [h2]
    have hz' : y - (z : v.adicCompletion K) ∈ v.adicCompletionIntegers K := hz
    exact sub_mem hz' h1
  · exact (coe_mem_adicCompletionIntegers_iff u k).mpr (hkn u (by simpa using hu))
end GroundTheory.Global
