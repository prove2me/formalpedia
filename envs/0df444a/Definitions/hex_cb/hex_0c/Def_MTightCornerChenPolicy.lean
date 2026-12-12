-- Prove2me | Definitions.hex_cb.hex_0c.Def_MTightCornerChenPolicy
-- name    : MTightCornerChenPolicy
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:32:11.324937+00:00
-- url     : https://prove2.me/theorems/cb0ca709-8d07-583e-9e3e-ace30144f894
-- title:
--   Matroid prophet module Submission.TightCorner.ChenPolicy
-- statement:
--   Module `Submission.TightCorner.ChenPolicy` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenPolicy.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_38.hex_db.Def_MTightCornerBranchRetune
import Definitions.hex_7e.hex_ec.Def_MTightCornerReduction
import Definitions.hex_8f.hex_d0.Def_MOAIProbabilityMatroidProphetAlgorithmObserved
import Definitions.hex_46.hex_4b.Def_MOAIProbabilityMatroidProphetBranchMix

/-! Chen §2 with the exact-record masks, density threshold, and phase rounding.
The older projected rule in `RecordPolicy` does not implement this parameter regime. -/

namespace TightCorner

open OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm MeasureTheory

namespace ChenPolicy

variable {n : ℕ}

/-- Suppress both guards and competitors on already sacrificed density labels.
Conditional on D the two draws still have identical coordinate rates. -/
noncomputable def masks (r : RecordSeed n) : MainMasks n :=
  ⟨recordHMask r, recordDMask r, liveC r \ recordDMask r,
    liveT r \ recordDMask r, recordParityBit r⟩

def maxMask (r : RecordSeed n) : Finset (Fin n) :=
  Finset.univ.filter (fun e => recordMaxBit r e = true)

noncomputable def level (q : ℕ) (x : ℝ) : Option ℤ :=
  roundedLevel (B : ℝ) (x / (theta : ℝ) ^ q)

theorem measurable_level (q : ℕ) : Measurable (level q) :=
  (measurable_roundedLevel (B : ℝ)).comp (measurable_id.div_const _)

noncomputable def rounded (q : ℕ) (x : ℝ) : ℝ :=
  (theta : ℝ) ^ q * levelWeight (B : ℝ) (level q x)

theorem rounded_le (q : ℕ) {x : ℝ} (hx : 0 ≤ x) : rounded q x ≤ x := by
  have hθ : 0 < (theta : ℝ) := by norm_num [theta]
  have hB : 1 < (B : ℝ) := by exact_mod_cast ((by norm_num : (1 : ℚ) < 139).trans base_gt)
  have hq : 0 < (theta : ℝ) ^ q := pow_pos hθ _
  have hr := roundedWeight_le hB (div_nonneg hx hq.le)
  change levelWeight (B : ℝ) (level q x) ≤ x / (theta : ℝ) ^ q at hr
  have hm := mul_le_mul_of_nonneg_left hr hq.le
  rw [mul_div_cancel₀ _ hq.ne'] at hm
  exact hm

noncomputable def finalFlat (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (seen : Fin n → Option ℤ) : ℤ → Set (Fin n) :=
  guardedPath M hE kappa (groupMask M d seen d.D) (groupMask M d seen d.C)
    (groups M d seen).length

noncomputable def birthAt (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (seen : Fin n → Option ℤ) (e : Fin n) (i : ℤ) : ℤ :=
  nominalBirth M hE kappa (groupMask M d seen d.D) (groupMask M d seen d.C)
    ((groups M d seen).idxOf i) e

def eligibleAt (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (seen : Fin n → Option ℤ) (e : Fin n) (i : ℤ) : Prop :=
  e ∉ d.H ∪ d.D ∪ d.C ∧ candidate M d seen e (some i) ∧ i ∈ groups M d seen ∧
  e ∈ d.T ∧ activation ((groups M d seen).idxOf i) + 2 ≤ birthAt M hE d seen e i ∧
  (birthAt M hE d seen e i) % 2 = (if d.odd then 1 else 0) ∧
  e ∉ finalFlat M hE d seen (birthAt M hE d seen e i - 2)

noncomputable def assignAt (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (seen : Fin n → Option ℤ) (e : Fin n) : Option ℤ → Option ℤ := by
  classical
  exact fun w => match w with
    | none => none
    | some i => if eligibleAt M hE d seen e i then some (birthAt M hE d seen e i) else none

theorem assignAt_spec (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (seen : Fin n → Option ℤ) (e : Fin n) (w : Option ℤ) (b : ℤ) :
    assignAt M hE d seen e w = some b ↔
      ∃ i, w = some i ∧ eligibleAt M hE d seen e i ∧ birthAt M hE d seen e i = b := by
  classical
  cases w with
  | none => simp [assignAt]
  | some i => by_cases h : eligibleAt M hE d seen e i <;> simp [assignAt, h]

theorem eligibleAt_mem_finalFlat (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (seen : Fin n → Option ℤ) (e : Fin n) (i : ℤ)
    (he : eligibleAt M hE d seen e i) : e ∈ finalFlat M hE d seen (birthAt M hE d seen e i) := by
  have hidx := List.idxOf_lt_length_of_mem he.2.2.1
  have hm := nominalBirth_mem M hE kappa (groupMask M d seen d.D)
    (groupMask M d seen d.C) ((groups M d seen).idxOf i) e
  have hs := nominal_subset_guarded M hE kappa (groupMask M d seen d.D)
    (groupMask M d seen d.C) ((groups M d seen).idxOf i) (birthAt M hE d seen e i) hm
  exact guardedPath_group_mono M hE kappa (groupMask M d seen d.D)
    (groupMask M d seen d.C) _ (Nat.succ_le_of_lt hidx) hs

theorem assigned_lower_in_finalFlat (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (seen w : Fin n → Option ℤ)
    (e : Fin n) (he : e ∈ assignedEligible (assignAt M hE d seen) w)
    (f : Fin n) (hf : f ∈ assignedEligible (assignAt M hE d seen) w)
    (hlt : assignedLayer (assignAt M hE d seen) w e < assignedLayer (assignAt M hE d seen) w f) :
    e ∈ finalFlat M hE d seen (assignedLayer (assignAt M hE d seen) w f - 2) := by
  obtain ⟨i, _, hei, hbi⟩ := (assignAt_spec M hE d seen e _ _).mp
    (assigned_some_of_eligible (assignAt M hE d seen) w e he)
  obtain ⟨j, _, hfj, hbj⟩ := (assignAt_spec M hE d seen f _ _).mp
    (assigned_some_of_eligible (assignAt M hE d seen) w f hf)
  have hp := hei.2.2.2.2.2.1
  have hq := hfj.2.2.2.2.2.1
  rw [hbi] at hp
  rw [hbj] at hq
  have hgap : assignedLayer (assignAt M hE d seen) w e ≤
      assignedLayer (assignAt M hE d seen) w f - 2 := by omega
  have hm := eligibleAt_mem_finalFlat M hE d seen e i hei
  rw [hbi] at hm
  exact guardedPath_mono M hE kappa (groupMask M d seen d.D)
    (groupMask M d seen d.C) (groups M d seen).length hgap hm

/-- The analytic fixed-weight model can use all levels without changing the
preprocessing, provided the two vectors agree on the sacrificed coordinates. -/
theorem preprocessing_congr (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (s s' : Fin n → Option ℤ)
    (hs : ∀ e ∈ d.H ∪ d.D ∪ d.C, s e = s' e) :
    finalFlat M hE d s = finalFlat M hE d s' ∧
      birthAt M hE d s = birthAt M hE d s' ∧ assignAt M hE d s = assignAt M hE d s' := by
  classical
  have hH : ∀ e ∈ d.H, s e = s' e := fun e he =>
    hs e (Finset.mem_union_left _ (Finset.mem_union_left _ he))
  have hD : ∀ e ∈ d.D, s e = s' e := fun e he =>
    hs e (Finset.mem_union_left _ (Finset.mem_union_right _ he))
  have hC : ∀ e ∈ d.C, s e = s' e := fun e he => hs e (Finset.mem_union_right _ he)
  have hd := groupMask_congr M d s s' d.D hH hD hD
  have hc := groupMask_congr M d s s' d.C hH hD hC
  have hg := groups_congr M d s s' hH hD
  have hf : finalFlat M hE d s = finalFlat M hE d s' := by
    simp only [finalFlat, hd, hc, hg]
  have hb : birthAt M hE d s = birthAt M hE d s' := by
    funext e i
    simp only [birthAt, hd, hc, hg]
  refine ⟨hf, hb, ?_⟩
  funext e w
  have hel (i : ℤ) : eligibleAt M hE d s e i ↔ eligibleAt M hE d s' e i := by
    simp only [eligibleAt, hf, hb, hg, candidate_congr M d s s' hH]
  cases w <;> simp only [assignAt, hel, hb]

noncomputable def mainCore (M : Matroid (Fin n)) (hE : M.E = Set.univ) (q : ℕ) :
    OnlineRule n (53 * n + 27) :=
  layerOnlineRule M (level q) (measurable_level q)
    (fun r s b => finalFlat M hE (masks (recordSeedEquiv n r)) s (b - 2))
    (fun r s => assignAt M hE (masks (recordSeedEquiv n r)) s)

theorem mainCore_feasible (M : Matroid (Fin n)) (hE : M.E = Set.univ) (q : ℕ) :
    Feasible M (mainCore M hE q) := by
  apply layerOnlineRule_feasible M hE (level q) (measurable_level q)
  intro r s w e he f hf hlt
  exact assigned_lower_in_finalFlat M hE (masks (recordSeedEquiv n r)) s w e he f hf hlt

noncomputable def mainHidden (M : Matroid (Fin n)) (hE : M.E = Set.univ) (q : ℕ) :
    HiddenRule n (53 * n + 27) where
  mask r := let d := masks (recordSeedEquiv n r); d.H ∪ d.D ∪ d.C
  core := mainCore M hE q

theorem observed_preprocessing (M : Matroid (Fin n)) (hE : M.E = Set.univ) (q : ℕ)
    (r : Seed (53 * n + 27)) (w : Weights n) :
    let d := masks (recordSeedEquiv n r)
    let s := fun e => level q (observed (mainHidden M hE q) r w e)
    let s' := fun e => level q (w e)
    finalFlat M hE d s = finalFlat M hE d s' ∧
      birthAt M hE d s = birthAt M hE d s' ∧ assignAt M hE d s = assignAt M hE d s' := by
  apply preprocessing_congr
  intro e he
  unfold observed
  have hm : e ∈ (mainHidden M hE q).mask r := he
  rw [if_pos hm]

theorem mainHidden_feasible (M : Matroid (Fin n)) (hE : M.E = Set.univ) (q : ℕ)
    (w : Weights n) (hw : ∀ e, 0 ≤ w e) (r : Seed (53 * n + 27))
    (π : ArrivalOrder n) (k : ℕ) :
    M.Indep (hiddenAcceptedThrough (mainHidden M hE q) r w π k : Set (Fin n)) := by
  have hobs : ∀ e, 0 ≤ observed (mainHidden M hE q) r w e := by
    intro e
    unfold observed
    split_ifs
    · exact hw e
    · exact le_rfl
  exact (mainCore_feasible M hE q r (observed (mainHidden M hE q) r w) w π k hobs hw).subset
    (by intro e he; exact (Finset.mem_sdiff.mp he).1)

noncomputable def selection (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (π : ArrivalOrder n) : Finset (Fin n) :=
  layerGreedy M (assignedEligible (assignAt M hE d w) w)
    (fun b => finalFlat M hE d w (b-2)) (assignedLayer (assignAt M hE d w) w)
    (fun e => (π.symm e).val)

theorem selection_not_sacrificed (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (π : ArrivalOrder n)
    (e : Fin n) (he : e ∈ selection M hE d w π) : e ∉ d.H ∪ d.D ∪ d.C := by
  have hel := layerGreedy_subset M _ _ _ _ he
  have ha := assigned_some_of_eligible (assignAt M hE d w) w e hel
  obtain ⟨i, _, hei, _⟩ := (assignAt_spec M hE d w e _ _).mp ha
  exact hei.1

theorem mainHidden_accepted_eq_selection (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (q : ℕ) (r : Seed (53 * n + 27)) (w : Weights n) (π : ArrivalOrder n) :
    hiddenAcceptedThrough (mainHidden M hE q) r w π n =
      selection M hE (masks (recordSeedEquiv n r)) (fun e => level q (w e)) π := by
  classical
  have hA : accepted (mainCore M hE q) r (observed (mainHidden M hE q) r w) w π =
      selection M hE (masks (recordSeedEquiv n r)) (fun e => level q (w e)) π := by
    unfold mainCore
    rw [layerOnlineRule_accepted]
    obtain ⟨hf, _, ha⟩ := observed_preprocessing M hE q r w
    rw [hf, ha]
    rfl
  change accepted (mainCore M hE q) r (observed (mainHidden M hE q) r w) w π \
    (mainHidden M hE q).mask r = _
  rw [hA]
  ext e
  simp only [Finset.mem_sdiff]
  constructor
  · exact fun he => he.1
  · intro he
    exact ⟨he, selection_not_sacrificed M hE (masks (recordSeedEquiv n r)) _ π e he⟩

theorem rounded_selection_le_mainReward (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (q : ℕ) (r : Seed (53 * n + 27)) (w : Weights n) (hw : ∀ e, 0 ≤ w e)
    (π : ArrivalOrder n) :
    (∑ e ∈ selection M hE (masks (recordSeedEquiv n r)) (fun e => level q (w e)) π,
      rounded q (w e)) ≤ hiddenReward (mainHidden M hE q) r w π := by
  rw [hiddenReward, mainHidden_accepted_eq_selection]
  exact Finset.sum_le_sum (fun e _ => rounded_le q (hw e))

noncomputable def maxHidden (M : Matroid (Fin n)) : HiddenRule n (53 * n + 27) :=
  Maximum.maximumHidden M (fun x => Priority.asLevel (roundedLevel (theta : ℝ) (x / 1)))
    ((measurable_of_countable Priority.asLevel).comp
      ((measurable_roundedLevel (theta : ℝ)).comp (measurable_id.div_const (1 : ℝ))))
    (fun a => a ≠ ⊥) (fun r => maxMask (recordSeedEquiv n r))

noncomputable def phaseHidden (M : Matroid (Fin n)) (hE : M.E = Set.univ) (q : ℕ) :
    HiddenRule n (53 * n + 27) :=
  branchHiddenRule (fun r => improvedBranch (recordSeedEquiv n r))
    (maxHidden M) (mainHidden M hE q)

theorem phaseHidden_feasible (M : Matroid (Fin n)) (hE : M.E = Set.univ) (q : ℕ)
    (w : Weights n) (hw : ∀ e, 0 ≤ w e) (r : Seed (53 * n + 27))
    (π : ArrivalOrder n) (k : ℕ) :
    M.Indep (hiddenAcceptedThrough (phaseHidden M hE q) r w π k : Set (Fin n)) :=
  branchHiddenRule_feasible M _ _ _ (Maximum.maximumHidden_feasible M _ _ _ _)
    (mainHidden_feasible M hE q) w hw r π k

/-- Dispatch on a seed coordinate before any observations; no online decisions select the phase. -/
noncomputable def hidden (M : Matroid (Fin n)) (hE : M.E = Set.univ) :
    HiddenRule n (53 * n + 27) where
  mask r := (phaseHidden M hE (recordPhaseCode (recordSeedEquiv n r))).mask r
  core := {
    decide := fun k r s hist =>
      (phaseHidden M hE (recordPhaseCode (recordSeedEquiv n r))).core.decide k r s hist
    measurable_decide := by
      intro k
      apply measurable_from_prod_countable_right
      intro r
      exact ((phaseHidden M hE (recordPhaseCode (recordSeedEquiv n r))).core.measurable_decide k).comp
        (measurable_const.prodMk measurable_id)
  }

private theorem hiddenAcceptedThrough_congr_seed {bits : ℕ} (A A' : HiddenRule n bits)
    (r : Seed bits) (w : Weights n) (π : ArrivalOrder n) (k : ℕ)
    (hm : A.mask r = A'.mask r)
    (hd : ∀ j s h, A.core.decide j r s h = A'.core.decide j r s h) :
    hiddenAcceptedThrough A r w π k = hiddenAcceptedThrough A' r w π k := by
  classical
  have ho : observed A r w = observed A' r w :=
    congrArg (fun S : Finset (Fin n) => fun e => if e ∈ S then w e else 0) hm
  have hc : acceptedThrough A.core r (observed A r w) w π k =
      acceptedThrough A'.core r (observed A' r w) w π k := by
    apply Finset.filter_congr
    intro e _
    change (_ ∧ A.core.decide (π.symm e) r (observed A r w) (history w π (π.symm e)) = true) ↔
      (_ ∧ A'.core.decide (π.symm e) r (observed A' r w) (history w π (π.symm e)) = true)
    rw [ho, hd]
  simp only [hiddenAcceptedThrough, hc, hm]

theorem hidden_acceptedThrough (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (r : Seed (53 * n + 27)) (w : Weights n) (π : ArrivalOrder n) (k : ℕ) :
    hiddenAcceptedThrough (hidden M hE) r w π k =
      hiddenAcceptedThrough (phaseHidden M hE (recordPhaseCode (recordSeedEquiv n r))) r w π k :=
  hiddenAcceptedThrough_congr_seed _ _ r w π k rfl (fun _ _ _ => rfl)

theorem hidden_worstReward (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (r : Seed (53 * n + 27)) (w : Weights n) :
    hiddenWorstReward (hidden M hE) w r =
      hiddenWorstReward (phaseHidden M hE (recordPhaseCode (recordSeedEquiv n r))) w r := by
  unfold hiddenWorstReward hiddenReward
  simp only [hidden_acceptedThrough]

theorem hidden_feasible (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (w : Weights n) (hw : ∀ e, 0 ≤ w e) (r : Seed (53 * n + 27))
    (π : ArrivalOrder n) (k : ℕ) :
    M.Indep (hiddenAcceptedThrough (hidden M hE) r w π k : Set (Fin n)) := by
  rw [hidden_acceptedThrough]
  exact phaseHidden_feasible M hE _ w hw r π k

theorem fixedVectorAt_of_reward_bound {c : ℝ}
    (hpay : ∀ (n : ℕ) (M : Matroid (Fin n)) (hE : M.E = Set.univ),
      ∀ (w : Weights n), (∀ e, 0 ≤ w e) →
        c * optimum M w ≤ ∫ r, hiddenWorstReward (hidden M hE) w r ∂recordFairSeedMeasure n) :
    FixedVectorAt c := by
  intro n M hE
  exact ⟨53 * n + 27, recordFairSeedMeasure n, rfl,
    recordFairSeedMeasure_eq_explicit n, inferInstance, hidden M hE,
    fun w hw r π k => hidden_feasible M hE w hw r π k, hpay n M hE⟩

end ChenPolicy
end TightCorner


