-- Prove2me | Definitions.hex_cc.hex_80.Def_MOAIProbabilityMatroidProphetFocalTransferB
-- name    : MOAIProbabilityMatroidProphetFocalTransferB
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T18:55:04.544196+00:00
-- url     : https://prove2.me/theorems/cc80da6b-8fe6-5298-9415-f9d0e7658411
-- title:
--   Matroid prophet MOAIProbabilityMatroidProphetFocalTransferB
-- statement:
--   Part of the FocalTransfer module of the one-sample matroid prophet construction (mvp593/math, retargeted v4.33.1). Split for the 300s compile cap.
-- source:
--   mvp593/math matroid-prophet/crest/package FocalTransfer part (Apache-2.0), retargeted v4.34.1->v4.33.1.

import Definitions.hex_47.hex_a1.Def_MOAIProbabilityMatroidProphetResidualCappedError
import Definitions.hex_f9.hex_06.Def_MOAIProbabilityMatroidProphetGroupConditioning
import Definitions.hex_1f.hex_ec.Def_MOAIProbabilityMatroidProphetSafeParity
import Definitions.hex_3b.hex_17.Def_MOAIProbabilityMatroidProphetFocalTransferA

namespace OAI

namespace MatroidProphet.MainAlgorithm
open Finset Pivots
variable {n : ℕ}

/-- The residual family of Lemma 5.3 with the manuscript's budget `|U|/κ`. -/
noncomputable def focalResidualFamily (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (κ : ℕ) (d : MainMasks n) (s : Fin n → Option ℤ) (i : ℤ) (ε : Fin 2) :
    Finset (Finset (Fin n)) :=
  let r := focalReference M d s i
  labeledResidualFamily M (trueGroup M d s i) κ
    (guardedPath M hE κ (groupMask M r s r.D) (groupMask M r s r.C) (focalIndex M d s i))
    (activation (focalIndex M d s i)) ε
    (fun b => lowerCompetition M hE κ (groupMask M r s r.D) (groupMask M r s r.C)
      (groupMask M r s r.T) b.val.val (focalIndex M d s i))

/-- The residual family with the capped budget `capBudget |U|`. -/
noncomputable def focalCappedFamily (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (κ : ℕ) (d : MainMasks n) (s : Fin n → Option ℤ) (i : ℤ) (ε : Fin 2) :
    Finset (Finset (Fin n)) :=
  let r := focalReference M d s i
  labeledResidualFamilyQ M (trueGroup M d s i) (capBudget (trueGroup M d s i).card)
    (guardedPath M hE κ (groupMask M r s r.D) (groupMask M r s r.C) (focalIndex M d s i))
    (activation (focalIndex M d s i)) ε
    (fun b => lowerCompetition M hE κ (groupMask M r s r.D) (groupMask M r s r.C)
      (groupMask M r s r.T) b.val.val (focalIndex M d s i))

lemma listedTransferGap_focal_le (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (d : MainMasks n) (s : Fin n → Option ℤ) (i : ℤ)
    (Y : Set (Fin n)) (hY : Y ⊆ (trueGroup M d s i : Set (Fin n)))
    (ε : Fin 2) (A B C : Finset (Fin n))
    (hA : A ⊆ trueGroup M d s i) (hB : B ⊆ trueGroup M d s i)
    (hC : C ⊆ trueGroup M d s i) :
    listedTransferGap M hE κ (focalMasks d (trueGroup M d s i) A B C) s i Y ε ≤
      (capturedMax (focalCappedFamily M hE κ d s i ε) (A ∪ B) : ℝ) +
        ((trueGroup M d s i).card : ℝ) *
          (if capBudget (trueGroup M d s i).card < A.card / κ then 1 else 0) := by
  classical
  by_cases hne : A.Nonempty
  · let f := focalMasks d (trueGroup M d s i) A B C
    have hg : groupMask M f s f.D (focalIndex M d s i) = (A : Set (Fin n)) :=
      focal_group_mask M d s i A B C d.D A hA hne hA
    have hDU : groupMask M f s f.D (focalIndex M d s i) ⊆ (trueGroup M d s i : Set (Fin n)) := by
      rw [hg]
      exact hA
    have hI : (f.D : Set (Fin n)) ∩ Y ⊆ groupMask M f s f.D (focalIndex M d s i) := by
      rw [hg, focal_density_inter M d s i A B C Y hY]
      exact Set.inter_subset_left
    have hOS : ((f.H ∪ f.D ∪ f.C : Finset (Fin n)) : Set (Fin n)) ∩
        (trueGroup M d s i : Set (Fin n)) ⊆ ((A ∪ B : Finset (Fin n)) : Set (Fin n)) := by
      have he := congrArg (fun X : Finset (Fin n) => (X : Set (Fin n)))
        (focal_observed_inter M d s i A B C hA hB)
      simpa only [coe_inter] using he.subset
    have h := nominalTransferGap_le_capped M hE κ hκ (groupMask M f s f.D)
      (groupMask M f s f.C) (groupMask M f s f.T) (focalIndex M d s i)
      (trueGroup M d s i) (A ∪ B) ((f.H ∪ f.D ∪ f.C : Finset (Fin n)) : Set (Fin n))
      ((f.D : Set (Fin n)) ∩ Y) hDU hI (union_subset hA hB) hOS
      (trueGroup_nonloop M d s i) ε (capBudget (trueGroup M d s i).card)
    rw [hg, Set.ncard_coe_finset] at h
    have hF := funext (focal_incoming_path M hE κ d s i A B C hA hB hC hne)
    have hK := funext (fun b : ParityWindow (activation (focalIndex M d s i)) ε =>
      focal_lowerCompetition M hE κ d s i A B C hA hB hC hne b.val.val)
    rw [hF, hK] at h
    simpa only [listedTransferGap, listedSafeStatistic_focal_nonempty M hE κ d s i A B C Y ε hA hne,
      listedRankStatistic_focal_nonempty M hE κ d s i A B C ε hA hne,
      nominalTransferGap, focalCappedFamily] using h
  · have hAe : A = ∅ := not_nonempty_iff_eq_empty.mp hne
    subst A
    rw [listedTransferGap, listedSafeStatistic_focal_empty, listedRankStatistic_focal_empty]
    simp only [Nat.cast_zero, mul_zero, sub_zero, max_self]
    apply add_nonneg (Nat.cast_nonneg _)
    apply mul_nonneg (Nat.cast_nonneg _)
    split_ifs <;> norm_num

lemma focalTransferGap_expectation_le (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (s : Fin n → Option ℤ) (i : ℤ) (Y : Set (Fin n))
    (hY : Y ⊆ (trueGroup M d s i : Set (Fin n)))
    (hn : densityThreshold ≤ ((trueGroup M d s i).card : ℝ)) (ε : Fin 2) :
    tripleMaskExpectation (fun _ => densityRate) (fun _ => thinningRate) (fun _ => thinningRate)
      (trueGroup M d s i) (fun A B C =>
        listedTransferGap M hE ruleKappa (focalMasks d (trueGroup M d s i) A B C) s i Y ε) ≤
      residualError * (trueGroup M d s i).card := by
  have ht0 : 0 ≤ thinningRate := constants_positive.2.2.1.le
  have ht1 : thinningRate ≤ 1 := by norm_num [thinningRate]
  have hu : densityRate + (1 - densityRate) * thinningRate ≤ maskUnionRate := le_rfl
  have hne : (trueGroup M d s i).Nonempty := by
    apply card_pos.mp
    have hp := lt_of_lt_of_le constants_positive.2.1 hn
    exact_mod_cast hp
  apply tripleMask_capped_error_le (fun _ => thinningRate) (fun _ => thinningRate)
    (fun _ => ht0) (fun _ => ht1) (fun _ => ht0) (fun _ => ht1) (fun _ => hu)
    (trueGroup M d s i) (focalCappedFamily M hE ruleKappa d s i ε)
  · exact labeledResidualFamilyQ_subsets M _ _ _ _ ε _
  · exact labeledResidualFamilyQ_card M hE (trueGroup M d s i) hne _ cappedThreshold
      two_le_cappedThreshold (capBudget_le _) _ _ ε _
  · have : ((ruleKappa : ℕ) : ℝ) ≤ (trueGroup M d s i).card := by
      simpa only [densityThreshold, Nat.cast_pow, Nat.cast_ofNat] using hn
    exact_mod_cast this
  · intro A hA B hB C hC
    exact listedTransferGap_focal_le M hE ruleKappa ruleKappa_pos d s i Y hY ε A B C hA hB hC

end MatroidProphet.MainAlgorithm

end OAI


