-- Prove2me | Definitions.hex_53.hex_d5.Def_WSubmissionWeightedGlobalTernaryArenaQueryEncode
-- name    : WSubmissionWeightedGlobalTernaryArenaQueryEncode
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:01:10.989508+00:00
-- url     : https://prove2.me/theorems/53d58776-130f-5e3d-8a49-a183e692b439
-- title:
--   W module Submission.Weighted.Global.TernaryArenaQueryEncode
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_29.hex_17.Def_WSubmissionWeightedGlobalTernaryArenaQueryNative
import Definitions.hex_89.hex_73.Def_WSubmissionThreeSumTernaryWantedBatchInverse
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaQueryEncode
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaQueryModel WeightedGlobalGoodOutputCatalog
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
variable {p m F r : ℕ} [Fact p.Prime]

/-- Every retained output tuple with a literal original target has one
actual DFS output ordinal, retaining its target/carry occurrence. -/
theorem exists_query (maps : Fin F→Weight m p) (τ : ℕ) (targets : ℕ→ℤ)
    (positions : ℕ→ℕ) (n t : ℕ) (ht : t<n)
    (xs : Fin r→Record m (Fin F)) (hx : ∀ i, xs i∈records maps τ)
    (hdiv : (p : ℤ)^r∣targets t-Radix.positionalHash (p : ℤ) (key maps) (List.ofFn xs)) :
    ∃ j : Fin (queries (r := r) maps τ targets positions n).length,
      (descriptor maps τ targets positions n j).1=t ∧ block maps τ targets positions n j=xs := by
  let ix : Fin r→ℕ := fun i => (records maps τ).idxOf (xs i)
  have hi (i : Fin r) : ix i<(records maps τ).length := List.idxOf_lt_length_iff.mpr (hx i)
  have hget (i : Fin r) : (records maps τ)[ix i]'(hi i)=xs i := by simp [ix]
  have hr (i : Fin r) : (raws maps τ).getD (ix i) 0=key maps (xs i) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi i)]
    simp only [raws,List.getElem_map,hget]
  have hpoly : Radix.positionalHash (p : ℤ) (fun k => (raws maps τ).getD k 0) (List.ofFn ix)=
      Radix.positionalHash (p : ℤ) (key maps) (List.ofFn xs) := by
    calc
      _ = Radix.positionalHash (p : ℤ) id
          ((List.ofFn ix).map (fun k => (raws maps τ).getD k 0)) :=
        WeightedGlobalNativeTupleWitness.positional_map _ _ id _
      _ = Radix.positionalHash (p : ℤ) id ((List.ofFn xs).map (key maps)) := by
        congr 1
        simp only [List.map_ofFn]
        exact List.ofFn_inj.mpr (funext hr)
      _ = _ := (WeightedGlobalNativeTupleWitness.positional_map _ _ id _).symm

  have hw : List.ofFn ix∈TernaryWantedRadix.wantedOutputs (p : ℤ) (raws maps τ) r (targets t) := by
    apply (TernaryWantedRadix.mem_wantedOutputs (p : ℤ)
      (by exact_mod_cast (Fact.out : p.Prime).ne_zero) _ _ _ _).mpr
    refine ⟨by simp,?_,by simpa only [hpoly] using hdiv⟩
    intro k hk
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
    simpa using hi i
  have hd : (t,List.ofFn ix)∈TernaryWantedBatchProvenance.descriptors p r (raws maps τ) targets n :=
    (TernaryWantedBatchProvenance.mem_descriptors p r (raws maps τ) targets n _).mpr ⟨ht,hw⟩
  obtain ⟨j,hj⟩ := TernaryWantedBatchInverse.exists_decode p (4^fixedLength m) F r (raws maps τ)
    (wordCodes maps τ) (mapCodes maps τ) targets positions n (t,List.ofFn ix) hd
  refine ⟨j,congrArg Prod.fst hj,?_⟩
  funext i
  change (records maps τ)[(descriptor maps τ targets positions n j).2[i.val]'_]'_=xs i
  have hjs : (descriptor maps τ targets positions n j).2=List.ofFn ix := congrArg Prod.snd hj
  simp only [hjs,List.getElem_ofFn]
  exact hget i

end ThreeSum.WeightedGlobalArenaQueryEncode
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


