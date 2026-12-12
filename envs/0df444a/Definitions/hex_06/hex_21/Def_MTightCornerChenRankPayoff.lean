-- Prove2me | Definitions.hex_06.hex_21.Def_MTightCornerChenRankPayoff
-- name    : MTightCornerChenRankPayoff
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:33:39.978917+00:00
-- url     : https://prove2.me/theorems/0621cc13-49cc-512c-9ad8-59c80b4f2387
-- title:
--   Matroid prophet module Submission.TightCorner.ChenRankPayoff
-- statement:
--   Module `Submission.TightCorner.ChenRankPayoff` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenRankPayoff.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_cb.hex_0c.Def_MTightCornerChenPolicy
import Definitions.hex_e7.hex_cf.Def_MTightCornerSharpWeightedAccounting
import Definitions.hex_e8.hex_02.Def_MOAIProbabilityMatroidProphetAlgorithmStatistics

/-! Deterministic rank accounting for Chen's actual selection rule (paper, §7).
The estimates hold simultaneously against all arrival permutations, without
conditioning the permutation on any subset of the seed. -/

namespace TightCorner.ChenPolicy
open OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm OAI.MatroidProphet.Pivots Set Finset
variable {n : ℕ}

noncomputable def groupBirthRegion (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (h : ℕ) (b : ℤ) : Set (Fin n) :=
  unobservedBirthRegion M hE kappa (groupMask M d w d.D) (groupMask M d w d.C)
    (groupMask M d w univ h) (d.H ∪ d.D ∪ d.C : Finset (Fin n)) h b

noncomputable def competition (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (h : ℕ) (b : ℤ) : Set (Fin n) :=
  lowerCompetition M hE kappa (groupMask M d w d.D) (groupMask M d w d.C)
    (groupMask M d w d.T) b h

lemma groupBirthRegion_eligible (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (h : ℕ) (b : ℤ)
    (hb : b % 2 = (if d.odd then 1 else 0)) {e : Fin n}
    (he : e ∈ groupBirthRegion M hE d w h b ∩ (d.T : Set (Fin n)))
    (hf : e ∉ finalFlat M hE d w (b-2)) :
    e ∈ assignedEligible (assignAt M hE d w) w ∧
      assignedLayer (assignAt M hE d w) w e = b := by
  classical
  have ht := he.2
  have hr := he.1
  unfold groupBirthRegion unobservedBirthRegion at hr
  split_ifs at hr with ha
  · obtain ⟨⟨⟨_, hc, hg⟩, hX⟩, hO⟩ := hr
    obtain ⟨i, hwi⟩ : ∃ i, w e = some i := Option.ne_none_iff_exists'.mp hc.1
    have hget : (groups M d w)[h]? = some i := hg.symm.trans hwi
    obtain ⟨hi, hidx⟩ := groups_index_of_get M d w hget
    have hbirth : birthAt M hE d w e i = b := by
      unfold birthAt
      rw [hidx]
      exact (mem_nominal_difference_iff M hE kappa _ _ h e
        (candidate_nonloop M d w e _ hc) b).mp hX
    have hel : eligibleAt M hE d w e i := by
      refine ⟨hO, ?_, hi, ht, ?_, ?_, ?_⟩
      · rwa [← hwi]
      · rwa [hidx, hbirth]
      · rwa [hbirth]
      · rwa [hbirth]
    have has : assignAt M hE d w e (w e) = some b :=
      (assignAt_spec M hE d w e _ b).mpr ⟨i, hwi, hel, hbirth⟩
    constructor
    · simp [assignedEligible, has]
    · simp [assignedLayer, has]
  · exact False.elim hr

lemma selection_low_mem_competition (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (π : ArrivalOrder n)
    (h : ℕ) (b : ℤ) {e : Fin n} (he : e ∈ selection M hE d w π)
    (hb : assignedLayer (assignAt M hE d w) w e = b)
    (hlow : ¬ ∃ i, w e = some i ∧ h ≤ (groups M d w).idxOf i) :
    e ∈ competition M hE d w h b := by
  have hel := layerGreedy_subset M _ _ _ _ he
  obtain ⟨i, hwi, hi, hbi⟩ := (assignAt_spec M hE d w e _ _).mp
    (assigned_some_of_eligible (assignAt M hE d w) w e hel)
  have hidx : (groups M d w).idxOf i < h := by
    by_contra hn
    exact hlow ⟨i, hwi, by omega⟩
  apply lowerCompetition_member M hE kappa _ _ _ b hidx
  constructor
  · exact ⟨hi.2.2.2.1, by simpa only [hwi] using hi.2.1, hwi.trans (groups_get?_idxOf M d w i hi.2.2.1).symm⟩
  · apply (mem_nominal_difference_iff M hE kappa _ _ _ e
      (candidate_nonloop M d w e _ hi.2.1) b).mpr
    exact hbi.trans hb

theorem selection_cumulative_rank (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (π : ArrivalOrder n)
    (h : ℕ) (L : Finset ℤ) (hL : ∀ b ∈ L, b % 2 = (if d.odd then 1 else 0)) :
    (∑ b ∈ L, conditionalRank M
      (groupBirthRegion M hE d w h b ∩ (d.T : Set (Fin n)))
      (finalFlat M hE d w (b-2) ∪ competition M hE d w h b)) ≤
      ((selection M hE d w π).filter (fun e =>
        ∃ i, w e = some i ∧ h ≤ (groups M d w).idxOf i)).card := by
  classical
  exact layerGreedy_sum_rank_lower M hE _ _ _ _ L _ _ _
    (fun b hb e he => groupBirthRegion_eligible M hE d w h b (hL b hb) he.1 he.2)
    (fun b _ e he hb hn => selection_low_mem_competition M hE d w π h b he hb hn)

noncomputable def listedLambda (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (h : ℕ) : ℕ :=
  finalRankStatistic M hE kappa (groupMask M d w d.D) (groupMask M d w d.C)
    (groupMask M d w d.T) h (groups M d w).length (groupMask M d w univ h)
    ((d.H ∪ d.D ∪ d.C : Finset (Fin n)) : Set (Fin n)) (d.T : Set (Fin n)) (boolParity d.odd)

noncomputable def listedZ (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (h : ℕ) : ℕ :=
  nominalRankStatistic M hE kappa (groupMask M d w d.D) (groupMask M d w d.C)
    (groupMask M d w d.T) h (groupMask M d w univ h)
    ((d.H ∪ d.D ∪ d.C : Finset (Fin n)) : Set (Fin n)) (boolParity d.odd)

noncomputable def trueLambda (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (i : ℤ) : ℕ := by
  classical
  exact if i ∈ groups M d w then listedLambda M hE d w ((groups M d w).idxOf i) else 0

noncomputable def trueZ (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (i : ℤ) : ℕ := by
  classical
  exact if i ∈ groups M d w then listedZ M hE d w ((groups M d w).idxOf i) else 0

theorem listedLambda_le_count (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (π : ArrivalOrder n) (h : ℕ) :
    listedLambda M hE d w h ≤
      ((selection M hE d w π).filter (fun e =>
        ∃ i, w e = some i ∧ h ≤ (groups M d w).idxOf i)).card := by
  classical
  have hc := selection_cumulative_rank M hE d w π h
    (parityPoints (activation h) (boolParity d.odd)) (by
      intro b hb
      have hm := ((mem_parityPoints _ _ _).mp hb).2.2
      rwa [boolParity_val] at hm)
  rw [sum_parityPoints] at hc
  have hreg (b : ParityWindow (activation h) (boolParity d.odd)) :
      groupBirthRegion M hE d w h b.val.val =
        nominalLayerSet M hE kappa (groupMask M d w d.D) (groupMask M d w d.C)
          h (groupMask M d w univ h) (boolParity d.odd) b \
          ((d.H ∪ d.D ∪ d.C : Finset (Fin n)) : Set (Fin n)) :=
    unobservedBirthRegion_eq_nominalLayer M hE kappa _ _ h _ _ _ b
  refine le_trans (le_of_eq ?_) hc
  unfold listedLambda finalRankStatistic
  apply Finset.sum_congr rfl
  intro b _
  unfold competition finalFlat
  congr 2
  exact (hreg b).symm

theorem trueLambda_le_count (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (π : ArrivalOrder n) (i : ℤ) :
    trueLambda M hE d w i ≤
      ((selection M hE d w π).filter (fun e => ∃ j, w e = some j ∧ i ≤ j)).card := by
  classical
  unfold trueLambda
  split_ifs with hi
  · apply (listedLambda_le_count M hE d w π _).trans
    apply Finset.card_le_card
    intro e he
    obtain ⟨hea, j, hwj, hij⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hea, j, hwj, ?_⟩
    have hel := layerGreedy_subset M _ _ _ _ hea
    obtain ⟨k, hwk, hek, _⟩ := (assignAt_spec M hE d w e _ _).mp
      (assigned_some_of_eligible (assignAt M hE d w) w e hel)
    have hjk : j = k := Option.some.inj (hwj.symm.trans hwk)
    have hj : j ∈ groups M d w := hjk ▸ hek.2.2.1
    by_contra hn
    have hlt := (groups_idxOf_lt_iff M d w j i hj hi).mpr (by omega)
    omega
  · exact Nat.zero_le _

/-- Conditional on `H,D,C` and parity, the independent test mask may be integrated
before paying for the transition from the nominal to the final path. This version
retains `t` also on the path cost, as needed in the weighted accounting. -/
theorem expected_listedZ_to_listedLambda (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (h : ℕ) (hh : h < (groups M d w).length)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (kappa : ℝ) * p * bitsExpectation (fun _ : Fin n => p) univ
      (fun T => (listedZ M hE {d with T := T} w h : ℝ)) ≤
    (kappa : ℝ) * bitsExpectation (fun _ : Fin n => p) univ
      (fun T => (listedLambda M hE {d with T := T} w h : ℝ)) +
    p * (kappa * (groupMask M d w d.C h).ncard +
      ∑ j ∈ range ((groups M d w).length - (h+1)),
        (kappa * (groupMask M d w d.C (h+1+j)).ncard +
          (groupMask M d w d.D (h+1+j)).ncard) : ℕ) := by
  let later := (groups M d w).length - (h+1)
  have hfinal : h+1+later = (groups M d w).length := by dsimp [later]; omega
  have hb := expected_nominal_to_final M hE kappa (by norm_num [kappa])
    (groupMask M d w d.D) (groupMask M d w d.C) (pathGroups M d w)
    (pathGroups_disjoint M d w) h later
    ((d.H ∪ d.D ∪ d.C : Finset (Fin n)) : Set (Fin n)) (boolParity d.odd) p hp0 hp1
  have hmask (T : Finset (Fin n)) :
      groupMask M {d with T := T} w T =
        fun j => (T : Set (Fin n)) ∩ (pathGroups M d w j : Set (Fin n)) := by
    funext j
    exact groupMask_eq_inter M d w T j
  have hg (T : Finset (Fin n)) : groups M {d with T := T} w = groups M d w := rfl
  have hm (T S : Finset (Fin n)) : groupMask M {d with T := T} w S = groupMask M d w S := rfl
  simpa only [listedZ, listedLambda, hmask, hm, hg, pathGroups_coe, hfinal, later] using hb

/-- Own-guard variant: the own group is charged only `ownGuardCost` (parity-restricted),
not the full `|C_j|`. Later groups unchanged. -/
theorem expected_listedZ_to_listedLambda_own (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (h : ℕ) (hh : h < (groups M d w).length)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (kappa : ℝ) * p * bitsExpectation (fun _ : Fin n => p) univ
      (fun T => (listedZ M hE {d with T := T} w h : ℝ)) ≤
    (kappa : ℝ) * bitsExpectation (fun _ : Fin n => p) univ
      (fun T => (listedLambda M hE {d with T := T} w h : ℝ)) +
    p * (kappa * ownGuardCost M hE kappa (groupMask M d w d.D) (groupMask M d w d.C) h
        (boolParity d.odd) +
      ∑ j ∈ range ((groups M d w).length - (h+1)),
        (kappa * (groupMask M d w d.C (h+1+j)).ncard +
          (groupMask M d w d.D (h+1+j)).ncard) : ℕ) := by
  let later := (groups M d w).length - (h+1)
  have hfinal : h+1+later = (groups M d w).length := by dsimp [later]; omega
  have hb := expected_nominal_to_final_own M hE kappa (by norm_num [kappa])
    (groupMask M d w d.D) (groupMask M d w d.C) (pathGroups M d w)
    (pathGroups_disjoint M d w) h later
    ((d.H ∪ d.D ∪ d.C : Finset (Fin n)) : Set (Fin n)) (boolParity d.odd) p hp0 hp1
  have hmask (T : Finset (Fin n)) :
      groupMask M {d with T := T} w T =
        fun j => (T : Set (Fin n)) ∩ (pathGroups M d w j : Set (Fin n)) := by
    funext j
    exact groupMask_eq_inter M d w T j
  have hg (T : Finset (Fin n)) : groups M {d with T := T} w = groups M d w := rfl
  have hm (T S : Finset (Fin n)) : groupMask M {d with T := T} w S = groupMask M d w S := rfl
  simpa only [listedZ, listedLambda, hmask, hm, hg, pathGroups_coe, hfinal, later] using hb

/-- At the exact geometric base, the final-layer ranks are paid out at factor
`(B-1)/B`, uniformly for every permutation. -/
theorem weighted_trueLambda_le_selection (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (analyzed : Finset ℤ) (π : ArrivalOrder n) :
    (((B : ℝ) - 1) / (B : ℝ)) * ∑ i ∈ analyzed, (B : ℝ) ^ i * (trueLambda M hE d w i : ℝ) ≤
      ∑ e ∈ selection M hE d w π, levelWeight (B : ℝ) (w e) := by
  have hB : 1 < (B : ℝ) := by exact_mod_cast ((by norm_num : (1 : ℚ) < 139).trans base_gt)
  have hp := zero_lt_one.trans hB
  have hc := sharp_cumulative_option_weight_bound (B : ℝ) hB
    (selection M hE d w π) w analyzed
  apply le_trans _ hc
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sub_nonneg.mpr hB.le) hp.le)
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (zpow_pos hp i).le
  exact_mod_cast trueLambda_le_count M hE d w π i

/-- Pointwise in the full seed: enough for an adversary inspecting every bit. -/
theorem weighted_trueLambda_le_mainWorstReward (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (q : ℕ) (r : Seed (53 * n + 27)) (w : Weights n) (hw : ∀ e, 0 ≤ w e)
    (analyzed : Finset ℤ) :
    (theta : ℝ) ^ q * ((((B : ℝ) - 1) / (B : ℝ)) * ∑ i ∈ analyzed,
      (B : ℝ) ^ i * (trueLambda M hE (masks (recordSeedEquiv n r)) (fun e => level q (w e)) i : ℝ)) ≤
      hiddenWorstReward (mainHidden M hE q) w r := by
  apply Maximum.le_hiddenWorstReward
  intro π
  apply le_trans _ (rounded_selection_le_mainReward M hE q r w hw π)
  unfold rounded
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (weighted_trueLambda_le_selection M hE _ _ analyzed π)
    (pow_nonneg (by norm_num [theta]) _)

end TightCorner.ChenPolicy


