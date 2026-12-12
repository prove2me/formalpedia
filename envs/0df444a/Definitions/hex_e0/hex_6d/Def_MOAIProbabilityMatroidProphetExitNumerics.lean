-- Prove2me | Definitions.hex_e0.hex_6d.Def_MOAIProbabilityMatroidProphetExitNumerics
-- name    : MOAIProbabilityMatroidProphetExitNumerics
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T18:09:14.051692+00:00
-- url     : https://prove2.me/theorems/e06dee2b-7d9b-5aa9-8895-6daaa2b32cd0
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.ExitNumerics
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.ExitNumerics` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/ExitNumerics.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_ee.hex_19.Def_MOAIProbabilityMatroidProphetCertificatesExecution

namespace OAI

namespace MatroidProphet

open Finset

noncomputable def hazardBandBound (l : ℕ) : ℝ :=
  (((l : ℝ) + 1) * Real.log 2 + 1) / 2 ^ l

noncomputable def hazardTailPotential (l : ℕ) : ℝ :=
  2 * (((l : ℝ) + 2) * Real.log 2 + 1) / 2 ^ l

lemma hazardTailPotential_nonneg (l : ℕ) : 0 ≤ hazardTailPotential l := by
  have hlog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hl : 0 ≤ (l : ℝ) + 2 := by positivity
  exact div_nonneg (mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg hl hlog) (by norm_num))) (pow_nonneg (by norm_num) _)

lemma hazardTailPotential_step (l : ℕ) :
    hazardTailPotential l = hazardBandBound l + hazardTailPotential (l + 1) := by
  unfold hazardTailPotential hazardBandBound
  push_cast
  rw [pow_succ]
  field_simp
  ring

lemma hazardBandBound_sum (start length : ℕ) :
    (∑ k ∈ range length, hazardBandBound (start + k)) +
      hazardTailPotential (start + length) = hazardTailPotential start := by
  induction length with
  | zero => simp
  | succ length ih =>
    rw [sum_range_succ]
    have h := hazardTailPotential_step (start + length)
    rw [Nat.add_succ]
    linarith

lemma hazardTailPotential_twelve : hazardTailPotential 12 < (1 : ℝ) / 2 := by
  have hlog : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  unfold hazardTailPotential
  norm_num
  linarith

theorem hazardBandBound_sum_lt_half (length : ℕ) :
    (∑ k ∈ range length, hazardBandBound (12 + k)) < (1 : ℝ) / 2 := by
  have h := hazardBandBound_sum 12 length
  have hn := hazardTailPotential_nonneg (12 + length)
  have hu := hazardTailPotential_twelve
  linarith

theorem squared_exit_mass {ι : Type*} [Fintype ι]
    (mass hazard : ι → ℝ) (eta : ℝ)
    (hmass : ∀ i, 0 ≤ mass i) (hhazard : ∀ i, 0 ≤ hazard i) (heta : 0 ≤ eta)
    (htotal : ∑ i, mass i * hazard i = 1)
    (hlow : (∑ i, if hazard i < eta then mass i * hazard i else 0) ≤ (1 : ℝ) / 2) :
    eta / 2 ≤ ∑ i, mass i * (hazard i) ^ 2 := by
  classical
  have hpoint (i : ι) : eta * (mass i * hazard i) ≤
      mass i * (hazard i)^2 + eta * (if hazard i < eta then mass i * hazard i else 0) := by
    by_cases h : hazard i < eta
    · rw [if_pos h]
      have hn := mul_nonneg (hmass i) (sq_nonneg (hazard i))
      linarith
    · rw [if_neg h]
      have hh : eta ≤ hazard i := le_of_not_gt h
      have hm := mul_le_mul_of_nonneg_left hh (mul_nonneg (hmass i) (hhazard i))
      nlinarith
  have hsum := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hpoint i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, htotal] at hsum
  have hl := mul_le_mul_of_nonneg_left hlow heta
  nlinarith

theorem exit_band_bound {ι : Type*} [Fintype ι]
    (mass hazard : ι → ℝ) (upper budget : ℝ)
    (hmass : ∀ i, 0 ≤ mass i) (hupper : 0 ≤ upper)
    (hhazard : ∀ i, hazard i ≤ upper)
    (hsuccess : (∑ i, mass i * (1 - hazard i)) ≤ budget)
    (hexit : (∑ i, mass i * hazard i) ≤ 1) :
    (∑ i, mass i * hazard i) ≤ upper * (budget + 1) := by
  have htotal : (∑ i, mass i) =
      (∑ i, mass i * (1 - hazard i)) + ∑ i, mass i * hazard i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  have ht : (∑ i, mass i) ≤ budget + 1 := by linarith
  have hb : (∑ i, mass i * hazard i) ≤ upper * ∑ i, mass i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hhazard i) (hmass i)
  exact hb.trans (mul_le_mul_of_nonneg_left ht hupper)

lemma hazardBandBound_eq_certificate_bound (l : ℕ) :
    2 * (((2 : ℝ) ^ (l + 1))⁻¹) *
      (Real.log (1 / (((2 : ℝ) ^ (l + 1))⁻¹)) + 1) = hazardBandBound l := by
  rw [one_div, inv_inv, Real.log_pow]
  unfold hazardBandBound
  push_cast
  rw [pow_succ]
  field_simp

end MatroidProphet

end OAI


