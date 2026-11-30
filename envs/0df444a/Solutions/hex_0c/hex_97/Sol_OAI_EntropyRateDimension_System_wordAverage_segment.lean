-- Prove2me | solution 1 for OAI.EntropyRateDimension.System.wordAverage_segment
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T06:01:25.583794+00:00
-- url     : https://prove2.me/submissions/0bc1e9c5-6571-4562-89ba-506e0e45546e

import Mathlib
import Definitions.hex_8d.hex_be.Def_SelfSimilar
import Definitions.hex_ea.hex_a1.Def_OAI_MeasureTheory_SelfSimilar_Basic
import Definitions.hex_46.hex_f6.Def_OAI_MeasureTheory_SelfSimilar_FiniteEntropy
import Definitions.hex_05.hex_3b.Def_OAI_MeasureTheory_SelfSimilar_FiniteDistribution
import Definitions.hex_f0.hex_16.Def_OAI_MeasureTheory_SelfSimilar_MeasureEntropy
import Definitions.hex_53.hex_8f.Def_OAI_MeasureTheory_SelfSimilar_RandomGrid
import Definitions.hex_9c.hex_5a.Def_OAI_MeasureTheory_SelfSimilar_Boundary
import Definitions.hex_94.hex_34.Def_OAI_MeasureTheory_SelfSimilar_TranslationGain
import Definitions.hex_3e.hex_ec.Def_OAI_MeasureTheory_SelfSimilar_FairPairs
import Definitions.hex_e5.hex_0d.Def_OAI_MeasureTheory_SelfSimilar_ProductLaw
import Definitions.hex_d3.hex_09.Def_OAI_MeasureTheory_SelfSimilar_GridCoupling
import Definitions.hex_66.hex_8b.Def_OAI_MeasureTheory_SelfSimilar_FiniteRefinement
import Definitions.hex_1d.hex_7e.Def_OAI_MeasureTheory_SelfSimilar_SumsetBound
import Definitions.hex_22.hex_e4.Def_OAI_MeasureTheory_SelfSimilar_WordTypes
import Definitions.hex_e7.hex_82.Def_OAI_MeasureTheory_SelfSimilar_DigitSumset
import Definitions.hex_64.hex_a6.Def_OAI_MeasureTheory_SelfSimilar_Bernoulli
import Definitions.hex_0c.hex_5d.Def_OAI_MeasureTheory_SelfSimilar_Coding
import Definitions.hex_aa.hex_f4.Def_OAI_MeasureTheory_SelfSimilar_InvariantLaw
import Definitions.hex_db.hex_23.Def_OAI_MeasureTheory_SelfSimilar_BallRatios
import Definitions.hex_ff.hex_ac.Def_OAI_MeasureTheory_SelfSimilar_BallIntegrability
import Definitions.hex_f3.hex_76.Def_OAI_MeasureTheory_SelfSimilar_CodingIntegrals
import Definitions.hex_97.hex_f4.Def_OAI_MeasureTheory_SelfSimilar_ErgodicAverages
import Definitions.hex_75.hex_03.Def_OAI_MeasureTheory_SelfSimilar_TriangularAverages
import Definitions.hex_10.hex_35.Def_OAI_MeasureTheory_SelfSimilar_BallLimits
import Definitions.hex_54.hex_cc.Def_OAI_MeasureTheory_SelfSimilar_RadiusGrowth
import Definitions.hex_3c.hex_05.Def_OAI_MeasureTheory_SelfSimilar_RadialLimit
import Definitions.hex_e1.hex_4e.Def_OAI_MeasureTheory_SelfSimilar_ExactDimension
import Definitions.hex_45.hex_d0.Def_OAI_MeasureTheory_SelfSimilar_UpperBound
import Definitions.hex_99.hex_ea.Def_OAI_MeasureTheory_SelfSimilar_Conditioning
import Definitions.hex_5e.hex_b7.Def_OAI_MeasureTheory_SelfSimilar_PairGain
import Definitions.hex_e6.hex_71.Def_OAI_MeasureTheory_SelfSimilar_TypedLaw
import Definitions.hex_f7.hex_58.Def_OAI_MeasureTheory_SelfSimilar_TailConvolution
import Definitions.hex_54.hex_e2.Def_OAI_MeasureTheory_SelfSimilar_FiniteVariance
import Definitions.hex_3d.hex_98.Def_OAI_MeasureTheory_SelfSimilar_SuffixLaw
import Definitions.hex_b3.hex_3a.Def_OAI_MeasureTheory_SelfSimilar_WordAverage

open OAI OAI.EntropyRateDimension OAI.EntropyRateDimension.System
universe uι uα
open scoped BigOperators
variable {α : Type uα} [Fintype α]
theorem h41n_sum_append {α : Type*} [Fintype α] {a b : ℕ} (g : (Fin (a+b) → α) → ℝ) :
    ∑ W, g W = ∑ x : Fin a → α, ∑ y : Fin b → α, g (Fin.append x y) := by
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]
  rfl

theorem solution (S : System α) {H j n : ℕ} (hH : j+n ≤ H) (f : List α → ℝ) :
    S.wordAverage H (fun W => f ((W.drop j).take n))=S.wordAverage n f := by
  obtain ⟨r, rfl⟩ : ∃ r, H = j + n + r := ⟨H - (j+n), by omega⟩
  have hww : ∀ {a b : ℕ} (x : Fin a → α) (y : Fin b → α),
      S.wordWeight (Fin.append x y) = S.wordWeight x * S.wordWeight y := by
    intro a b x y
    simp only [System.wordWeight]
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right]
  have hl : ∀ (a : Fin j → α) (b : Fin n → α) (c : Fin r → α),
      ((List.ofFn a ++ List.ofFn b ++ List.ofFn c).drop j).take n = List.ofFn b := by
    intro a b c
    rw [List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp)]
  unfold System.wordAverage
  rw [h41n_sum_append]
  rw [h41n_sum_append]
  simp only [hww, List.ofFn_fin_append, hl]
  trans ∑ a : Fin j → α, ∑ b : Fin n → α, S.wordWeight a * (S.wordWeight b * f (List.ofFn b))
  · apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    rw [show S.wordWeight a * (S.wordWeight b * f (List.ofFn b)) = (∑ c : Fin r → α, S.wordWeight c) *
      (S.wordWeight a * (S.wordWeight b * f (List.ofFn b))) by rw [S.wordWeight_sum, one_mul],
      Finset.sum_mul]
    apply Finset.sum_congr rfl; intro c _; ring
  · simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, S.wordWeight_sum, one_mul]

