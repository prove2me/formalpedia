-- Prove2me | Definitions.hex_43.hex_9c.Def_MTightCornerGhostTail
-- name    : MTightCornerGhostTail
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:04:01.958351+00:00
-- url     : https://prove2.me/theorems/439c3cfb-43c6-55b1-bd92-51d9b70877b6
-- title:
--   Matroid prophet module Submission.TightCorner.GhostTail
-- statement:
--   Module `Submission.TightCorner.GhostTail` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/GhostTail.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_b0.hex_39.Def_MTightCornerGhostLaw
import Definitions.hex_6e.hex_79.Def_MTightCornerChenFocalTailM

namespace TightCorner
open OAI.MatroidProphet Finset MeasureTheory
noncomputable section
variable {k : ℕ} (Q : (Fin k → Fin 6) → Finset (Finset (Fin k)))

def forcedErr (b : Fin k → ChenDCSeed) (P : Finset (Fin k)) : ℝ :=
  univ.inf' univ_nonempty (fun F : Finset (Fin k) =>
    chenMultiplicityExcess Q (chenFocalRoleEvent (aug b (P ∪ F)))) - (17 / 8) * P.card

def softErr (b : Fin k → ChenDCSeed) : ℝ :=
  univ.sup' univ_nonempty (forcedErr Q b)

theorem exists_aug_le (b : Fin k → ChenDCSeed) (P : Finset (Fin k)) :
    ∃ J, P ⊆ J ∧ chenMultiplicityExcess Q (chenFocalRoleEvent (aug b J)) ≤
       softErr Q b + (17 / 8) * P.card := by
  have h : forcedErr Q b P ≤ softErr Q b := le_sup' _ (mem_univ _)
  unfold forcedErr at h
  obtain ⟨F,_,hF⟩ := exists_mem_eq_inf' univ_nonempty (fun F : Finset (Fin k) =>
    chenMultiplicityExcess Q (chenFocalRoleEvent (aug b (P ∪ F))))
  rw [hF] at h
  exact ⟨P ∪ F, subset_union_left, sub_le_iff_le_add.mp h⟩

private theorem ghost_pos : 0 < (ghostRate : ℝ) := by norm_num [ghostRate, t, tau]
private theorem ghost_le : (ghostRate : ℝ) ≤ 1 := by norm_num [ghostRate, t, tau]

open Shade

private theorem ratio_le : Real.exp (-((17 / 8) * (d : ℝ))) ≤ (ghostRate : ℝ) := by
  have hp := pow_le_pow_left₀ (show (0:ℝ) ≤ (17 / 8) * (d : ℝ) / 256 + 1 by norm_num [d])
    (Real.add_one_le_exp _) 256
  rw [← Real.exp_nat_mul, show (↑(256 : ℕ) : ℝ) * ((17 / 8) * (d : ℝ) / 256) = (17 / 8) * (d : ℝ) by norm_num; ring] at hp
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp ghost_pos.le)
  norm_num [ghostRate, tau, t, d]

/-- A single moment pays simultaneously for whichever forced set is worst.
There is no sum over sizes, and no geometric-series loss. -/
private theorem soft_moment (b : Fin k → ChenDCSeed) :
    Real.exp ((d : ℝ) * softErr Q b) ≤ bitsExpectation (fun _ => (ghostRate : ℝ)) univ (fun F =>
      Real.exp ((d : ℝ) * chenMultiplicityExcess Q (chenFocalRoleEvent (aug b F)))) := by
  obtain ⟨P,_,hP⟩ := exists_mem_eq_sup' univ_nonempty (forcedErr Q b)
  have hd : 0 < (d : ℝ) := by norm_num [d]
  have he : Real.exp ((d : ℝ) * softErr Q b) ≤ (ghostRate : ℝ)^P.card *
      Real.exp ((d : ℝ) * (softErr Q b + (17/8)*P.card)) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le ratio_le P.card) (Real.exp_pos _).le)
    rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring
  rw [← ghost_cover P,← bitsExpectation_mul_right] at he
  refine he.trans (bitsExpectation_mono _ (fun _ => ghost_pos.le) (fun _ => ghost_le) univ ?_)
  intro S _
  split_ifs with hS
  · rw [one_mul,Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ hd.le
    rw [softErr,hP,forcedErr,sub_add_cancel]
    have h := inf'_le (fun F : Finset (Fin k) =>
      chenMultiplicityExcess Q (chenFocalRoleEvent (aug b (P ∪ F)))) (mem_univ S)
    rwa [union_eq_right.mpr hS] at h
  · rw [zero_mul]; exact (Real.exp_pos _).le

/-- Pay the expected log-likelihood cost only once per benchmark label,
returning to the original physical law before using the rank inequality. -/
theorem soft_mean (Y : Finset (Fin k))
    (hf : uniformAverage (fun b => wt Y b * Real.exp ((d : ℝ) * chenMultiplicityExcess Q (chenFocalRoleEvent b))) ≤
      1 + Real.exp ((alpha : ℝ) * k + (bY : ℝ) * Y.card)) :
    uniformAverage (softErr Q) ≤ ((alpha : ℝ) * k + ((bY : ℝ) + toll) * Y.card + 1) / (d : ℝ) := by
  let A := (alpha : ℝ) * k + (bY : ℝ) * Y.card
  have hA : 0 ≤ A := by
    have hu : 0 ≤ (alpha : ℝ) := by norm_num [alpha,u]
    have hb : 0 ≤ (bY : ℝ) := by norm_num [bY,cub,u,p,w,v]
    unfold A; positivity
  have hm : uniformAverage (fun b => wt Y b * Real.exp ((d : ℝ) * softErr Q b)) ≤ Real.exp (A + 1) := by
    refine (uniformAverage_mono (fun b => mul_le_mul_of_nonneg_left (soft_moment Q b) (wt_pos Y b).le)).trans ?_
    refine le_trans (le_of_eq (ghost_average (fun a => ∏ i ∈ Y, localWt (a i))
      (fun event => Real.exp ((d : ℝ) * chenMultiplicityExcess Q event)))) (hf.trans ?_)
    rw [Real.exp_add A 1]
    have h1 : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr hA
    change 1 + Real.exp A ≤ _
    linarith only [h1,mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos A).le]
  have h (b : Fin k → ChenDCSeed) : Real.log (wt Y b) + (d : ℝ) * softErr Q b - (A+1) + 1 ≤
      wt Y b * Real.exp ((d : ℝ) * softErr Q b) / Real.exp (A+1) := by
    refine (Real.add_one_le_exp _).trans_eq ?_
    rw [Real.exp_sub,Real.exp_add,Real.exp_log (wt_pos Y b)]
  have havg := uniformAverage_mono h
  rw [uniformAverage_add,uniformAverage_sub,uniformAverage_add,uniformAverage_mul_left,
    uniformAverage_const,uniformAverage_const,uniformAverage_div_const] at havg
  have hv := havg.trans ((div_le_one (Real.exp_pos _)).mpr hm)
  rw [le_div_iff₀ (show 0 < (d : ℝ) by norm_num [d])]
  unfold A at hv
  linarith only [hv,wt_log Y]

end
end TightCorner


