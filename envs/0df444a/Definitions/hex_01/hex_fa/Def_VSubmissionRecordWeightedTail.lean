-- Prove2me | Definitions.hex_01.hex_fa.Def_VSubmissionRecordWeightedTail
-- name    : VSubmissionRecordWeightedTail
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:28:06.904649+00:00
-- url     : https://prove2.me/theorems/01fad5e7-1e93-503b-8235-a8b3d8eb566e
-- title:
--   Van der Waerden module Submission.Record.WeightedTail
-- statement:
--   Module `Submission.Record.WeightedTail` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_d9.hex_b6.Def_VSubmissionOAICombinatoricsProgressionColoringFairBitProbability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

open scoped BigOperators
open FairBitTail

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The contribution is weighted by the number of light positions carrying the
label, not merely by the number of distinct labels. -/
noncomputable def weightedDeviation (S : Finset L) (w : L → ℝ) (b : Bool)
    (ω : L → Bool) : ℝ := ∑ i ∈ S, w i * deviation b (ω i)

noncomputable def weightedBad (S : Finset L) (w : L → ℝ) (ε : ℝ) : Finset (L → Bool) := by
  classical
  exact Finset.univ.filter fun ω => ∃ b : Bool, ε * (∑ i ∈ S, w i) ≤ weightedDeviation S w b ω

@[simp] theorem mem_weightedBad (S : Finset L) (w : L → ℝ) (ε : ℝ) (ω : L → Bool) :
    ω ∈ weightedBad S w ε ↔ ∃ b : Bool, ε * (∑ i ∈ S, w i) ≤ weightedDeviation S w b ω := by
  classical
  simp [weightedBad]

theorem weightedBad_depends (S : Finset L) (w : L → ℝ) (ε : ℝ) :
    FiniteProbability.DependsOn S (weightedBad S w ε) := by
  intro ω η hagree
  have hsum (b : Bool) : weightedDeviation S w b ω = weightedDeviation S w b η := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hagree i hi]
  simp only [mem_weightedBad, hsum]

omit [Fintype L] [DecidableEq L] in
/-- Deficit relative to half the total weight is exactly half the total
weight minus the weight of positions of the tested color. -/
theorem weightedDeviation_eq (S : Finset L) (w : L → ℝ) (b : Bool) (ω : L → Bool) :
    weightedDeviation S w b ω =
      (∑ i ∈ S, w i) / 2 - ∑ i ∈ S.filter (fun i => ω i = b), w i := by
  classical
  rw [Finset.sum_filter, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ω i = b
  · simp [hi, deviation]; ring
  · simp [hi, deviation]

theorem light_weight_color_gt (S : Finset L) (w : L → ℝ) (ε : ℝ) (ω : L → Bool)
    (h : ω ∉ weightedBad S w ε) (b : Bool) :
    (1 / 2 - ε) * (∑ i ∈ S, w i) < ∑ i ∈ S.filter (fun i => ω i = b), w i := by
  have hd : weightedDeviation S w b ω < ε * (∑ i ∈ S, w i) :=
    lt_of_not_ge (fun hb => h ((mem_weightedBad S w ε ω).mpr ⟨b, hb⟩))
  rw [weightedDeviation_eq] at hd
  linarith

theorem weighted_mgf (S : Finset L) (w : L → ℝ) (t : ℝ) (b : Bool) :
    (∑ ω : L → Bool, weight ω * Real.exp (t * weightedDeviation S w b ω)) =
      ∏ i ∈ S, Real.cosh (t * w i / 2) := by
  classical
  calc
    _ = ∑ ω : L → Bool, ∏ i : L,
        ((1 / 2 : ℝ) * if i ∈ S then Real.exp (t * (w i * deviation b (ω i))) else 1) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, ← Real.exp_sum]
      simp only [weightedDeviation, Finset.mul_sum, weight]
    _ = ∏ i : L, ∑ x : Bool,
        ((1 / 2 : ℝ) * if i ∈ S then Real.exp (t * (w i * deviation b x)) else 1) :=
      (Fintype.prod_sum (fun (i : L) (x : Bool) =>
        (1 / 2 : ℝ) * if i ∈ S then Real.exp (t * (w i * deviation b x)) else 1)).symm
    _ = ∏ i : L, if i ∈ S then Real.cosh (t * w i / 2) else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · have hp : t * (w i * (1 / 2)) = t * w i / 2 := by ring
        have hn : t * (w i * (-(1 / 2))) = -(t * w i / 2) := by ring
        cases b <;> simp only [hi, ite_true, Fintype.sum_bool, deviation, Bool.false_eq_true,
          Bool.true_eq_false, ite_false, hp, hn, Real.cosh_eq] <;> ring
      · simp [hi]
    _ = _ := Fintype.prod_ite_mem _ _

/-- Optimal linear Chernoff bound when each multiplicity is at most `U`.
For the short-period family use `U = k/M_s` and `sum w ≥ δ_s k`. -/
theorem weightedBad_tail (S : Finset L) (w : L → ℝ) (ε U : ℝ)
    (hε : 0 ≤ ε) (hU : 0 < U) (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ U) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight (1 / 2)) (weightedBad S w ε) ≤
      2 * Real.exp (-(2 * ε ^ 2 * (∑ i ∈ S, w i) / U)) := by
  classical
  let W := ∑ i ∈ S, w i
  let t := 4 * ε / U
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hs (b : Bool) :
      (∑ ω : L → Bool, if ε * W ≤ weightedDeviation S w b ω then weight ω else 0) ≤
        Real.exp (-(2 * ε ^ 2 * W / U)) := by
    calc
      _ ≤ ∑ ω : L → Bool, weight ω * Real.exp (t * weightedDeviation S w b ω) /
            Real.exp (t * (ε * W)) := by
        apply Finset.sum_le_sum
        intro ω _
        split_ifs with h
        · apply (le_div_iff₀ (Real.exp_pos _)).2
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left h ht)) (weight_nonneg ω)
        · exact div_nonneg (mul_nonneg (weight_nonneg ω) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = (∏ i ∈ S, Real.cosh (t * w i / 2)) / Real.exp (t * (ε * W)) := by
        rw [← Finset.sum_div, weighted_mgf]
      _ ≤ Real.exp (∑ i ∈ S, (t * w i / 2) ^ 2 / 2) / Real.exp (t * (ε * W)) := by
        apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
        rw [Real.exp_sum]
        exact Finset.prod_le_prod (fun i _ => (Real.cosh_pos (t * w i / 2)).le)
          (fun i _ => Real.cosh_le_exp_half_sq (t * w i / 2))
      _ ≤ Real.exp (∑ i ∈ S, (t ^ 2 * U / 8) * w i) / Real.exp (t * (ε * W)) := by
        apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
        apply Real.exp_le_exp.mpr
        apply Finset.sum_le_sum
        intro i hi
        have h := mul_nonneg (sq_nonneg t) (mul_nonneg (hw i hi).1 (sub_nonneg.mpr (hw i hi).2))
        nlinarith only [h]
      _ = _ := by
        rw [← Finset.mul_sum, ← Real.exp_sub]
        congr 1
        change t ^ 2 * U / 8 * W - t * (ε * W) = -(2 * ε ^ 2 * W / U)
        dsimp [t]
        field_simp [ne_of_gt hU]; ring
  unfold FiniteProbability.prob weightedBad
  rw [Finset.sum_filter]
  simp_rw [bernoulli_half_eq_fairWeight]
  have hcover (ω : L → Bool) :
      (if ∃ b : Bool, ε * W ≤ weightedDeviation S w b ω then weight ω else 0) ≤
      (if ε * W ≤ weightedDeviation S w false ω then weight ω else 0) +
      (if ε * W ≤ weightedDeviation S w true ω then weight ω else 0) := by
    simp only [Bool.exists_bool]
    by_cases h0 : ε * W ≤ weightedDeviation S w false ω <;>
      by_cases h1 : ε * W ≤ weightedDeviation S w true ω <;>
      simp [h0, h1, weight_nonneg ω]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => hcover ω)
  rw [Finset.sum_add_distrib] at hsum
  linarith [hs false, hs true]

end OAI.QuantitativeVanDerWaerden


