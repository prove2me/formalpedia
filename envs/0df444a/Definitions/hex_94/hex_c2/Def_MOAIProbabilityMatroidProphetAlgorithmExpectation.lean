-- Prove2me | Definitions.hex_94.hex_c2.Def_MOAIProbabilityMatroidProphetAlgorithmExpectation
-- name    : MOAIProbabilityMatroidProphetAlgorithmExpectation
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T17:51:38.719157+00:00
-- url     : https://prove2.me/theorems/94c22b2b-fac1-5080-b908-2dfe3f170ee8
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Algorithm.Expectation
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Algorithm.Expectation` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Algorithm/Expectation.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_e8.hex_02.Def_MOAIProbabilityMatroidProphetAlgorithmStatistics

namespace OAI

namespace MatroidProphet.MainAlgorithm
open Set Finset
variable {n : ℕ}

lemma groupMask_function_eq_inter (M : Matroid (Fin n)) (d : MainMasks n)
    (w : Fin n → Option ℤ) (mask : Finset (Fin n)) :
    groupMask M d w mask = fun j => (mask : Set (Fin n)) ∩ (pathGroups M d w j : Set (Fin n)) := by
  funext j
  exact groupMask_eq_inter M d w mask j

lemma listedZ_update_T (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (h : ℕ) (T : Finset (Fin n)) :
    listedZ M hE {d with T := T} w h =
      nominalRankStatistic M hE ruleKappa (groupMask M d w d.D) (groupMask M d w d.C)
        (fun j => (T : Set (Fin n)) ∩ (pathGroups M d w j : Set (Fin n))) h (pathGroups M d w h)
        ((d.H ∪ d.D ∪ d.C : Finset (Fin n)) : Set (Fin n)) (boolParity d.odd) := by
  unfold listedZ
  change nominalRankStatistic M hE ruleKappa (groupMask M d w d.D) (groupMask M d w d.C)
    (groupMask M d w T) h (groupMask M d w univ h)
      ((d.H ∪ d.D ∪ d.C : Finset (Fin n)) : Set (Fin n)) (boolParity d.odd) = _
  rw [groupMask_function_eq_inter M d w T, ← pathGroups_coe]

lemma listedLambda_update_T (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (h : ℕ) (T : Finset (Fin n)) :
    listedLambda M hE {d with T := T} w h =
      finalRankStatistic M hE ruleKappa (groupMask M d w d.D) (groupMask M d w d.C)
        (fun j => (T : Set (Fin n)) ∩ (pathGroups M d w j : Set (Fin n))) h (groups M d w).length
        (pathGroups M d w h) ((d.H ∪ d.D ∪ d.C : Finset (Fin n)) : Set (Fin n))
        (T : Set (Fin n)) (boolParity d.odd) := by
  unfold listedLambda
  change finalRankStatistic M hE ruleKappa (groupMask M d w d.D) (groupMask M d w d.C)
    (groupMask M d w T) h (groups M d w).length (groupMask M d w univ h)
      ((d.H ∪ d.D ∪ d.C : Finset (Fin n)) : Set (Fin n)) (T : Set (Fin n)) (boolParity d.odd) = _
  rw [groupMask_function_eq_inter M d w T, ← pathGroups_coe]

theorem listed_expected_nominal_to_final (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (h : ℕ) (hh : h < (groups M d w).length)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    densityThreshold * t * bitsExpectation (fun _ : Fin n => t) univ (fun T =>
      (listedZ M hE {d with T := T} w h : ℝ)) ≤
    densityThreshold * bitsExpectation (fun _ : Fin n => t) univ (fun T =>
      (listedLambda M hE {d with T := T} w h : ℝ)) +
      t * (ruleKappa * ownGuardCost M hE ruleKappa (groupMask M d w d.D) (groupMask M d w d.C) h
          (boolParity d.odd) +
        ∑ j ∈ range ((groups M d w).length-(h+1)),
          (ruleKappa * (groupMask M d w d.C (h+1+j)).ncard +
            (groupMask M d w d.D (h+1+j)).ncard) : ℕ) := by
  have hc := expected_nominal_to_final_own M hE ruleKappa ruleKappa_pos
    (groupMask M d w d.D) (groupMask M d w d.C) (pathGroups M d w)
    (pathGroups_disjoint M d w) h ((groups M d w).length-(h+1))
    ((d.H ∪ d.D ∪ d.C : Finset (Fin n)) : Set (Fin n)) (boolParity d.odd) t ht0 ht1
  have hlen : h+1+((groups M d w).length-(h+1)) = (groups M d w).length := by omega
  rw [hlen] at hc
  simp only [listedZ_update_T, listedLambda_update_T]
  convert hc using 1 <;> norm_num [densityThreshold]

end MatroidProphet.MainAlgorithm

end OAI


