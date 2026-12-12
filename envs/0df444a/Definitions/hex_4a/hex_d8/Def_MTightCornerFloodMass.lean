-- Prove2me | Definitions.hex_4a.hex_d8.Def_MTightCornerFloodMass
-- name    : MTightCornerFloodMass
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:35:54.909704+00:00
-- url     : https://prove2.me/theorems/4ad84511-ac01-5b4b-8a3a-d71204078b2a
-- title:
--   Matroid prophet module Submission.TightCorner.FloodMass
-- statement:
--   Module `Submission.TightCorner.FloodMass` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/FloodMass.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_4e.hex_1a.Def_MTightCornerFloodDecay
import Definitions.hex_67.hex_9f.Def_MTightCornerParameters
import Definitions.hex_74.hex_4a.Def_MOAIProbabilityMatroidProphetWeightGroups
import Definitions.hex_ba.hex_23.Def_MOAIProbabilityMatroidProphetWeightedPayoff

namespace TightCorner.Flood
open Finset OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)

def trim (U : Finset (Fin n)) := U.filter (fun x => x ∉ pool M hE kappa U)

private theorem trim_cost (U : Finset (Fin n)) :
    (U.card : ℝ) - (trim M hE U).card ≤ 57/7 * load M hE 50 U := by
  let Q := pool M hE kappa U
  let c := ((U : Set (Fin n)) ∩ Q).ncard
  have he : (U.card : ℝ) - (trim M hE U).card = c := by
    have hm : U \ trim M hE U = ((U : Set (Fin n)) ∩ Q).toFinset := by
      ext e; simp [trim,Q]; tauto
    have hs := card_sdiff_add_card_eq_card (show trim M hE U ⊆ U from filter_subset _ _)
    rw [hm,Set.toFinset_card,Set.fintypeCard_eq_ncard] at hs
    rw [sub_eq_iff_eq_add]; exact_mod_cast hs.symm
  have hk := (densityExpansion_spec M hE kappa U (M.closure ∅)).1.2.2 (M.closure ∅)
    (M.isFlat_closure _) (Set.Subset.refl _)
  have hj := (densityExpansion_spec M hE 50 U (M.closure ∅)).1.2.2 Q
    (densityExpansion_flat ..) (densityExpansion_extensive ..)
  change densityObjective M kappa U _ ≤ densityObjective M kappa U Q at hk
  unfold densityObjective at hk
  rw [natRank_closure,natRank_empty,kappa] at hk
  change _ ≤ densityObjective M 50 U (pool M hE 50 U) at hj
  have ht : 7 * (c : ℤ) ≤ 57 * densityObjective M 50 U (pool M hE 50 U) := by
    unfold c; unfold densityObjective at hj ⊢; norm_num at hk hj ⊢; omega
  have hh : 7 * (c : ℝ) ≤ 57 * load M hE 50 U := by unfold load; exact_mod_cast ht
  rw [he]; linarith only [hh]

private theorem trim_mean (time : Fin n → ℕ) (ht : Function.Injective time) (V : Finset (Fin n)) :
    let E := bitsExpectation (fun _ : Fin n => (h : ℝ)) univ
    let U := bucket M time V
    (1-33/4000) * E (fun H => ((U H).card : ℝ)) ≤ E (fun H => ((trim M hE (U H)).card : ℝ)) := by
  intro E U
  have h0 : 0 ≤ (h : ℝ) := by norm_num [h]
  have h1 : (h : ℝ) ≤ 1 := by norm_num [h]
  have hp : 0 ≤ E (fun H => ((U H).card : ℝ)) := bitsExpectation_nonneg _ (fun _ => h0)
    (fun _ => h1) univ (fun H _ => Nat.cast_nonneg _)
  have hd : (57/7 : ℝ) * (1-(h : ℝ))^50 ≤ 33/4000 := by norm_num [h]
  have hh := decay M hE time ht V (h : ℝ) h0 h1 50
  have he : E (fun H => ((U H).card : ℝ)) - E (fun H => ((trim M hE (U H)).card : ℝ)) ≤
      57/7 * E (fun H => load M hE 50 (U H)) := by
    unfold E; rw [← bitsExpectation_sub,← bitsExpectation_mul_left]
    exact bitsExpectation_mono _ (fun _ => h0) (fun _ => h1) univ (fun H _ => trim_cost M hE (U H))
  have hl := he.trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  linarith only [hl,mul_le_mul_of_nonneg_right hd hp]

variable (w : Fin n → Option ℤ)

def bench (H : Finset (Fin n)) := (candidateLabels M w H).filter fun e =>
  e ∉ pool M hE kappa ((candidateLabels M w H).filter fun f => w f = w e)

theorem bench_sub (H : Finset (Fin n)) : bench M hE w H ⊆ candidateLabels M w H := filter_subset _ _

theorem bench_layer (H : Finset (Fin n)) (i : ℤ) :
    (bench M hE w H).filter (fun e => w e = some i) =
      trim M hE ((candidateLabels M w H).filter fun e => w e = some i) := by
  ext e; by_cases he : w e = some i <;> simp [bench,trim,he]

private theorem bucket_layer (H : Finset (Fin n)) (i : ℤ) :
    (candidateLabels M w H).filter (fun e => w e = some i) =
    bucket M (Priority.time w) (univ.filter fun e => w e = some i) H := by
  rw [candidateLabels,candidateSet_eq_filter]
  ext e; by_cases he : w e = some i <;> simp [he,bucket,Candidates.candidates]

/-- At least 99.175% of the expected candidate weight can be used as the
benchmark, even though the benchmark is not necessarily independent. -/
theorem mass :
    let E := bitsExpectation (fun _ : Fin n => (h : ℝ)) univ
    (1-33/4000) * E (fun H => ∑ e ∈ candidateLabels M w H, levelWeight (B : ℝ) (w e)) ≤
      E (fun H => ∑ e ∈ bench M hE w H, levelWeight (B : ℝ) (w e)) := by
  intro E
  let L := weightLevels w univ
  have hs (S : Finset (Fin n)) := sum_weightGroups_mass w S L (weightLevels_mono w (subset_univ S)) (B : ℝ)
  unfold E
  simp_rw [← hs,bench_layer,bucket_layer]
  simp only [bitsExpectation_sum,bitsExpectation_mul_left,mul_sum]
  apply sum_le_sum; intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (trim_mean M hE _ (Priority.time_injective w) _)
    (zpow_nonneg (by exact_mod_cast (lt_trans (by norm_num : (0 : ℚ) < 139) base_gt).le) _)

end
end TightCorner.Flood


