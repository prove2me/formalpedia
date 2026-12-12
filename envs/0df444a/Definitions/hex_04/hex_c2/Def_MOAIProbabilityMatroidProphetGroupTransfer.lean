-- Prove2me | Definitions.hex_04.hex_c2.Def_MOAIProbabilityMatroidProphetGroupTransfer
-- name    : MOAIProbabilityMatroidProphetGroupTransfer
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:05:25.265849+00:00
-- url     : https://prove2.me/theorems/04c224b1-c7bb-59ec-b316-7a4bd14f7d0e
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.GroupTransfer
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.GroupTransfer` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/GroupTransfer.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_5a.hex_d3.Def_MOAIProbabilityMatroidProphetResidualGlobal
import Definitions.hex_49.hex_66.Def_MOAIProbabilityMatroidProphetGroupSafety

namespace OAI

namespace MatroidProphet.MainAlgorithm
open Finset
variable {n : ℕ}

lemma listedSafe_le_rank_gap (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (κ : ℕ) (d : MainMasks n) (s : Fin n → Option ℤ) (i : ℤ)
    (Y : Set (Fin n)) (ε : Fin 2) :
    (listedSafeStatistic M hE κ d s i Y ε : ℝ) ≤
      (κ : ℝ) * listedRankStatistic M hE κ d s i ε + listedTransferGap M hE κ d s i Y ε := by
  unfold listedTransferGap
  have hh := le_max_left ((listedSafeStatistic M hE κ d s i Y ε : ℝ) -
    (κ : ℝ) * listedRankStatistic M hE κ d s i ε) 0
  linarith

theorem listedRankStatistic_lower (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (s : Fin n → Option ℤ) (i : ℤ) (Y : Set (Fin n))
    (hY : Y ⊆ (trueGroup M d s i : Set (Fin n))) (hI : M.Indep Y)
    (hn : densityThreshold ≤ ((trueGroup M d s i).card : ℝ)) :
    (retainedFraction * Y.ncard - transferError * (trueGroup M d s i).card) / densityThreshold ≤
      tripleMaskExpectation (fun _ => densityRate) (fun _ => thinningRate) (fun _ => thinningRate)
        univ (fun D C T => fairParityExpectation (fun p =>
          (listedRankStatistic M hE ruleKappa (withMasks d D C T) s i (boolParity p) : ℝ))) := by
  have ht0 : 0 ≤ thinningRate := constants_positive.2.2.1.le
  have ht1 : thinningRate ≤ 1 := by norm_num [thinningRate]
  have hsafe := listedSafeStatistic_lower M hE ruleKappa ruleKappa_pos d s i Y hY hI
    (fun _ => thinningRate) (fun _ => ht0) (fun _ => ht1)
  have herr := listedTransferGap_parity_expectation_le M hE d s i Y hY hn
  have hkcast : ((ruleKappa : ℕ) : ℝ) = densityThreshold := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, densityThreshold]
  rw [hkcast] at hsafe
  have hdet (D C T : Finset (Fin n)) :
      fairParityExpectation (fun p => (listedSafeStatistic M hE ruleKappa
        (withMasks d D C T) s i Y (boolParity p) : ℝ)) ≤
      densityThreshold * fairParityExpectation (fun p => (listedRankStatistic M hE ruleKappa
        (withMasks d D C T) s i (boolParity p) : ℝ)) +
      fairParityExpectation (fun p => listedTransferGap M hE ruleKappa
        (withMasks d D C T) s i Y (boolParity p)) := by
    have h0 := listedSafe_le_rank_gap M hE ruleKappa (withMasks d D C T) s i Y (boolParity false)
    have h1 := listedSafe_le_rank_gap M hE ruleKappa (withMasks d D C T) s i Y (boolParity true)
    rw [hkcast] at h0 h1
    dsimp only [fairParityExpectation]
    calc
      _ ≤ _ := div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num : (0:ℝ) ≤ 2)
      _ = _ := by ring
  have hmean := tripleMaskExpectation_mono (fun _ : Fin n => densityRate)
    (fun _ => thinningRate) (fun _ => thinningRate) (fun _ => by norm_num [densityRate])
    (fun _ => by norm_num [densityRate])
    (fun _ => ht0) (fun _ => ht1) (fun _ => ht0) (fun _ => ht1) univ
    (fun D _ C _ T _ => hdet D C T)
  rw [tripleMaskExpectation_add, tripleMaskExpectation_mul] at hmean
  have hc := mul_le_mul_of_nonneg_right residual_error_constant
    (Nat.cast_nonneg (trueGroup M d s i).card)
  apply (div_le_iff₀ constants_positive.2.1).2
  rw [div_eq_mul_inv] at hsafe
  set Ez := tripleMaskExpectation (fun _ => densityRate) (fun _ => thinningRate) (fun _ => thinningRate)
    univ (fun D C T => fairParityExpectation (fun p =>
      (listedRankStatistic M hE ruleKappa (withMasks d D C T) s i (boolParity p) : ℝ)))
  set Eg := tripleMaskExpectation (fun _ => densityRate) (fun _ => thinningRate) (fun _ => thinningRate)
    univ (fun D C T => fairParityExpectation (fun p =>
      listedTransferGap M hE ruleKappa (withMasks d D C T) s i Y (boolParity p)))
  have h1 : retainedFraction * Y.ncard -
      densityRate * (trueGroup M d s i).card * (2 * densityThreshold)⁻¹ ≤
      densityThreshold * Ez + Eg := hsafe.trans hmean
  have h2 : Eg ≤ residualError * (trueGroup M d s i).card := herr
  have h3 := hc
  have h4 : densityRate * (trueGroup M d s i).card * (2 * densityThreshold)⁻¹ =
      densityRate / (2 * densityThreshold) * (trueGroup M d s i).card := by ring
  nlinarith

end MatroidProphet.MainAlgorithm

end OAI


