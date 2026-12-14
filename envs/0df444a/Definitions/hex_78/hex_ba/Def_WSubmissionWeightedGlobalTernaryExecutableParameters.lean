-- Prove2me | Definitions.hex_78.hex_ba.Def_WSubmissionWeightedGlobalTernaryExecutableParameters
-- name    : WSubmissionWeightedGlobalTernaryExecutableParameters
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:44:22.566375+00:00
-- url     : https://prove2.me/theorems/78bae125-2c75-5729-bba8-65a6591466da
-- title:
--   W module Submission.Weighted.Global.TernaryExecutableParameters
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_3a.hex_b3.Def_WSubmissionWeightedGlobalTernaryExecutable
import Definitions.hex_5c.hex_57.Def_WSubmissionWeightedGlobalTernaryNativeCoverWitness
import Definitions.hex_01.hex_e1.Def_WSubmissionWeightedGlobalTernarySignedParameters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalExecutableParameters
open WeightedGlobalOversizePrime WeightedGlobalOversizeOverhead WeightedGlobalCoverGoodMaps
open WeightedGlobalCoverFrequency WeightedGlobalCoverCapParameters WeightedGlobalNativeCoverWitness WeightedGlobalCoverScale
set_option maxHeartbeats 2000000

def F (K m k : ℕ) :=(nativeFamily K m k).length
def maps (K m k : ℕ) : Fin (F K m k)→Weight m (nativePrime K m) :=nativeMaps K m k
def cap (K m : ℕ) :=sourceCap m (nativePrime K m)
def threshold (K m k : ℕ) :=rawThreshold (nativePrime K m) (cap K m) k

theorem family_gt_one {K : ℕ} (hK : 0<K) (m k : ℕ) : 1<F K m k := by
  have hi : 1 ≤ inflation K m^4 :=Nat.one_le_pow _ _ (inflation_pos hK m)
  have hf : 1 < inflatedFrequency K m := by
    have hmul :=Nat.mul_le_mul_left (frequencyFactor m) hi
    exact (frequencyFactor_gt_one m).trans_le (by simpa [inflatedFrequency] using hmul)
  have hmul :=Nat.mul_le_mul_left (inflatedFrequency K m)
    (show 1≤Nat.log2 (nativePrime K m^2)+1 by omega)
  rw [F,native_family_length]
  exact hf.trans_le (by simpa only [mul_one] using hmul)

theorem cover {K m k : ℕ} (hK : 0<K) (hm : 0<m) (hk : 0<k)
    (a b : ZMod (nativePrime K m)) :
    ∃i, WeightedGlobalCoverFrequency.Covers m (nativePrime K m) (cap K m)
      (threshold K m k) (maps K m k i) (a,b) :=nativeMaps_cover hK hm hk a b

theorem source_nonempty {K m k : ℕ} (hK : 0<K) (hm : 0<m) (hk : 0<k) (right : Bool) :
    0<(WeightedGlobalNativeCompleteFrontend.localRecords (maps K m k) (cap K m) right).length := by
  have hh := source_records_nonempty (maps K m k) (cap K m) (threshold K m k) (cover hK hm hk)
  cases right
  · exact hh.1
  · exact hh.2

theorem exists_output {K m k : ℕ} (hK : 0<K) (hm : 0<m) (hk : 0<k) :
    ∃ Q : WeightedGlobalGoodOutputCatalog.Output m,
      0<(WeightedGlobalGoodOutputCatalog.records (maps K m k) (threshold K m k)).length := by
  obtain ⟨i,e,hgood,_,_,_,_,_⟩ := local_record_witness (maps K m k) (cap K m)
    (threshold K m k) (cover hK hm hk) 0 0
  let Q : WeightedGlobalGoodOutputCatalog.Output m :=⟨TernaryCoverLocal.output e,
    WeightedGlobalNativeTupleWitness.output_mem_vertices e⟩
  refine ⟨Q,?_⟩
  have hmem : (i,Q)∈WeightedGlobalGoodOutputCatalog.records (maps K m k) (threshold K m k) :=
    (WeightedGlobalGoodOutputCatalog.mem_records _ _ _).mpr hgood
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)

 def output {K m k : ℕ} (hK : 0<K) (hm : 0<m) (hk : 0<k) : WeightedGlobalGoodOutputCatalog.Output m :=
  Classical.choose (exists_output hK hm hk)
 theorem output_nonempty {K m k : ℕ} (hK : 0<K) (hm : 0<m) (hk : 0<k) :
    0<(WeightedGlobalGoodOutputCatalog.records (maps K m k) (threshold K m k)).length :=
  Classical.choose_spec (exists_output hK hm hk)

end ThreeSum.WeightedGlobalExecutableParameters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


