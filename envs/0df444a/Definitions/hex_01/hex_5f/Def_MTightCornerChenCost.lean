-- Prove2me | Definitions.hex_01.hex_5f.Def_MTightCornerChenCost
-- name    : MTightCornerChenCost
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:34:28.345367+00:00
-- url     : https://prove2.me/theorems/015f9d4b-5c87-5a9e-88a1-7e1895ad1c9a
-- title:
--   Matroid prophet module Submission.TightCorner.ChenCost
-- statement:
--   Module `Submission.TightCorner.ChenCost` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenCost.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_06.hex_21.Def_MTightCornerChenRankPayoff
import Definitions.hex_e0.hex_f7.Def_MOAIProbabilityMatroidProphetGroupPayoff

namespace TightCorner.ChenPolicy
open OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm Finset
variable {n : ℕ}

/-- Keep the D mask in the budget for later groups: dropping it would charge
`1/κ` instead of the exact mean `ρ/κ` for every later label. -/
theorem chen_listed_cost_le_masks (M : Matroid (Fin n)) (d : MainMasks n)
    (w : Fin n → Option ℤ) {j : ℕ} {i : ℤ} (hi : (groups M d w)[j]? = some i) :
    ∑ k ∈ range ((groups M d w).length - (j+1)),
        (kappa * (groupMask M d w d.C (j+1+k)).ncard +
          (groupMask M d w d.D (j+1+k)).ncard) ≤
    kappa * (d.C ∩ higherTrueGroups M d w i).card +
      (d.D ∩ higherTrueGroups M d w i).card := by
  classical
  let J := range ((groups M d w).length - (j+1))
  let high := higherTrueGroups M d w i
  have hj := (List.getElem?_eq_some_iff.mp hi).1
  have h (A : Finset (Fin n)) : (∑ k ∈ J, (groupMask M d w A (j+1+k)).ncard) ≤ (A ∩ high).card := by
    apply sum_groupMask_card_le M d w J (fun k => j+1+k)
      (by intro a _ b _ hab; change j+1+a = j+1+b at hab; omega)
    intro k hk
    have hk' := mem_range.mp hk
    exact groupMask_later_subset M d w A hi (by omega) (by omega)
  rw [sum_add_distrib, ← mul_sum]
  have hC := Nat.mul_le_mul_left kappa (h d.C)
  have hD := h d.D
  change _ ≤ _ at hC hD
  dsimp only [J, high] at hC hD
  omega

/-- Own guards entering layer bases of the listed group of `i`, at the
TightCorner density charge `kappa` (not upstream `ruleKappa`). Zero if unlisted. -/
noncomputable def chenTrueOwn (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (i : ℤ) : ℕ := by
  classical
  exact if i ∈ groups M d w then
    ownGuardCost M hE kappa (groupMask M d w d.D) (groupMask M d w d.C)
      ((groups M d w).idxOf i) (boolParity d.odd) else 0

lemma chenTrueOwn_parity (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (i : ℤ) :
    fairParityExpectation (fun p => (chenTrueOwn M hE {d with odd := p} w i : ℝ)) ≤
      ((d.C ∩ trueGroup M d w i).card : ℝ) / 2 := by
  classical
  have hsum : chenTrueOwn M hE {d with odd := false} w i + chenTrueOwn M hE {d with odd := true} w i ≤
      (d.C ∩ trueGroup M d w i).card := by
    by_cases hi : i ∈ groups M d w
    · have hb := ownGuardCost_both M hE kappa (groupMask M d w d.D) (groupMask M d w d.C)
        ((groups M d w).idxOf i)
      have hc : (groupMask M d w d.C ((groups M d w).idxOf i)).ncard =
          (d.C ∩ trueGroup M d w i).card := by
        rw [groupMask_at_key M d w d.C _ i (groups_get?_idxOf M d w i hi), Set.ncard_coe_finset]
      have h0 : chenTrueOwn M hE {d with odd := false} w i = ownGuardCost M hE kappa
          (groupMask M d w d.D) (groupMask M d w d.C) ((groups M d w).idxOf i) 0 := by
        unfold chenTrueOwn; exact if_pos hi
      have h1 : chenTrueOwn M hE {d with odd := true} w i = ownGuardCost M hE kappa
          (groupMask M d w d.D) (groupMask M d w d.C) ((groups M d w).idxOf i) 1 := by
        unfold chenTrueOwn; exact if_pos hi
      rw [h0, h1]; omega
    · have h0 : ∀ p : Bool, chenTrueOwn M hE {d with odd := p} w i = 0 := by
        intro p; unfold chenTrueOwn; exact if_neg hi
      rw [h0, h0]; omega
  have hR : ((chenTrueOwn M hE {d with odd := false} w i : ℕ) : ℝ) +
      (chenTrueOwn M hE {d with odd := true} w i : ℕ) ≤ (d.C ∩ trueGroup M d w i).card := by
    exact_mod_cast hsum
  unfold fairParityExpectation
  linarith

/-- The exact test marginal can now be averaged before the two other masks. -/
theorem chen_true_expected_nominal_to_final (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) (i : ℤ) :
    (t : ℝ) * (bitsExpectation (fun _ : Fin n => (t : ℝ)) univ
        (fun T => (trueZ M hE {d with T := T} w i : ℝ)) -
      ((chenTrueOwn M hE d w i : ℝ) + (d.C ∩ higherTrueGroups M d w i).card +
        ((d.D ∩ higherTrueGroups M d w i).card : ℝ) / kappa)) ≤
    bitsExpectation (fun _ : Fin n => (t : ℝ)) univ
      (fun T => (trueLambda M hE {d with T := T} w i : ℝ)) := by
  classical
  have ht0 : 0 ≤ (t : ℝ) := by norm_num [t]
  have ht1 : (t : ℝ) ≤ 1 := by norm_num [t]
  have hk : 0 < (kappa : ℝ) := by norm_num [kappa]
  by_cases hi : i ∈ groups M d w
  · let j := (groups M d w).idxOf i
    have hj : j < (groups M d w).length := List.idxOf_lt_length_of_mem hi
    have H := expected_listedZ_to_listedLambda_own M hE d w j hj (t : ℝ) ht0 ht1
    have hc := chen_listed_cost_le_masks M d w (groups_get?_idxOf M d w i hi)
    have hown : chenTrueOwn M hE d w i = ownGuardCost M hE kappa (groupMask M d w d.D)
        (groupMask M d w d.C) j (boolParity d.odd) := by
      unfold chenTrueOwn; rw [if_pos hi]
    have hc' : ((kappa * ownGuardCost M hE kappa (groupMask M d w d.D) (groupMask M d w d.C) j
        (boolParity d.odd) +
      ∑ k ∈ range ((groups M d w).length - (j+1)),
        (kappa * (groupMask M d w d.C (j+1+k)).ncard +
          (groupMask M d w d.D (j+1+k)).ncard) : ℕ) : ℝ) ≤
      ((kappa * chenTrueOwn M hE d w i +
        kappa * (d.C ∩ higherTrueGroups M d w i).card +
        (d.D ∩ higherTrueGroups M d w i).card : ℕ) : ℝ) := by
      rw [hown]
      have hcN : kappa * ownGuardCost M hE kappa (groupMask M d w d.D) (groupMask M d w d.C) j
            (boolParity d.odd) +
          ∑ k ∈ range ((groups M d w).length - (j+1)),
            (kappa * (groupMask M d w d.C (j+1+k)).ncard +
              (groupMask M d w d.D (j+1+k)).ncard) ≤
          kappa * ownGuardCost M hE kappa (groupMask M d w d.D) (groupMask M d w d.C) j
            (boolParity d.odd) +
            (kappa * (d.C ∩ higherTrueGroups M d w i).card +
              (d.D ∩ higherTrueGroups M d w i).card) :=
        Nat.add_le_add_left hc _
      have hcR : ((kappa * ownGuardCost M hE kappa (groupMask M d w d.D) (groupMask M d w d.C) j
            (boolParity d.odd) +
          ∑ k ∈ range ((groups M d w).length - (j+1)),
            (kappa * (groupMask M d w d.C (j+1+k)).ncard +
              (groupMask M d w d.D (j+1+k)).ncard) : ℕ) : ℝ) ≤
          ((kappa * ownGuardCost M hE kappa (groupMask M d w d.D) (groupMask M d w d.C) j
            (boolParity d.odd) +
            (kappa * (d.C ∩ higherTrueGroups M d w i).card +
              (d.D ∩ higherTrueGroups M d w i).card) : ℕ) : ℝ) := by exact_mod_cast hcN
      push_cast at hcR ⊢
      linarith only [hcR]
    have H' := H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc' ht0))
    have hz (T : Finset (Fin n)) : trueZ M hE {d with T := T} w i =
        listedZ M hE {d with T := T} w j := by
      change (if i ∈ groups M d w then _ else 0) = _
      rw [if_pos hi]
      rfl
    have hl (T : Finset (Fin n)) : trueLambda M hE {d with T := T} w i =
        listedLambda M hE {d with T := T} w j := by
      change (if i ∈ groups M d w then _ else 0) = _
      rw [if_pos hi]
      rfl
    simp only [hz, hl]
    apply (mul_le_mul_iff_of_pos_left hk).mp
    push_cast at H'
    norm_num [kappa] at H' ⊢
    nlinarith only [H']
  · have hz (T : Finset (Fin n)) : trueZ M hE {d with T := T} w i = 0 := by
      change (if i ∈ groups M d w then _ else 0) = 0
      rw [if_neg hi]
    have hl (T : Finset (Fin n)) : trueLambda M hE {d with T := T} w i = 0 := by
      change (if i ∈ groups M d w then _ else 0) = 0
      rw [if_neg hi]
    simp only [hz, hl, Nat.cast_zero, bitsExpectation_const, zero_sub, mul_neg, neg_nonpos]
    exact mul_nonneg ht0 (by positivity)

end TightCorner.ChenPolicy


