-- Prove2me | solution 1 for GlobalTheory.FlagCurve.blk_curve_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:06:58.979293+00:00
-- url     : https://prove2.me/submissions/4081c4d6-07f8-4676-b696-5272d128709a

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorialStatement
import Definitions.hex_3e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDimStatement
import Definitions.hex_d9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossingStatement
import Definitions.hex_8a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLambdaEqTwoSumCrossingStatement
import Definitions.hex_b7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPointStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockFormCurveClassDegreeSum
import Theorems.hex_c4.hex_ef.Thm_GlobalTheory_FlagCurve_coeff_mono_X_mul
import Theorems.hex_ee.hex_b8.Thm_GlobalTheory_FlagCurve_volExp_eq
import Theorems.hex_6e.hex_40.Thm_GlobalTheory_FlagCurve_blkForm_eq
import Theorems.hex_fb.hex_bd.Thm_GlobalTheory_FlagCurve_toForm_pLow_eq
import Theorems.hex_38.hex_76.Thm_GlobalTheory_FlagCurve_card_crSet
import Theorems.hex_10.hex_22.Thm_GlobalTheory_FlagCurve_core_sum
import Theorems.hex_a8.hex_15.Thm_GlobalTheory_FlagCurve_coeff_curveCl_win
import Theorems.hex_64.hex_85.Thm_GlobalTheory_FlagCurve_coeff_curveCl_cr
import Theorems.hex_b0.hex_96.Thm_GlobalTheory_FlagFormDeg_volExp_eq
import Theorems.hex_3a.hex_a7.Thm_GlobalTheory_MultinomCoeff_coeff_mono_X_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
noncomputable section
open GlobalTheory GlobalTheory.FlagCurve
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.FlagCurve
theorem _root_.solution (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) (h1 : 1 ≤ j) (h2 : j < N) :
    ∑ τ : ι, formDeg (blkForm j τ * toForm (curveCl ι N j)) =
      (1 / (j : ℝ) - 1 / ((N : ℝ) - j)) *
        ∑ τ : ι, formDeg (toForm (pLow j τ 1 * curveCl ι N j) : FormPol ι N) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hd : (crSet ι N j).card = dimGr ι N j := card_crSet N j h2.le
  have hCr : (crSet ι N j).Nonempty := by
    rw [← Finset.card_pos, hd]
    unfold dimGr
    have : 0 < Fintype.card ι := Fintype.card_pos
    have : 0 < N - j := Nat.sub_pos_of_lt h2
    positivity
  set K : ℝ := 2 ^ (dimGr ι N j - 1) * ((dimGr ι N j - 1).factorial : ℝ) with hK
  set c : ℝ := coeff (mono (winSet ι N j)) (toForm (fibPt ι N j) : FormPol ι N) with hc
  have hL : ∑ τ : ι, formDeg (blkForm j τ * toForm (curveCl ι N j)) =
      K * ((Fintype.card ι : ℝ) * (2 * (j : ℝ) - N) * c) / (superFact N : ℝ) ^ Fintype.card ι := by
    simp only [formDeg, volExp_eq N j (ι := ι)]
    rw [← Finset.sum_div]
    congr 1
    have step : ∀ τ : ι, coeff (mono (winSet ι N j ∪ crSet ι N j)) (blkForm j τ * toForm (curveCl ι N j)) =
        ∑ p ∈ (winSet ι N j).filter (fun s => s.1 = τ),
          coeff (mono ((winSet ι N j ∪ crSet ι N j).erase p)) (toForm (curveCl ι N j) : FormPol ι N) := by
      intro τ
      rw [blkForm_eq, Finset.sum_mul, coeff_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      exact coeff_mono_X_mul _ _ (Finset.mem_union_left _ (Finset.mem_filter.mp hp).1) _
    simp only [step]
    rw [Finset.sum_fiberwise (winSet ι N j) (fun s => s.1)
      (fun p => coeff (mono ((winSet ι N j ∪ crSet ι N j).erase p)) (toForm (curveCl ι N j) : FormPol ι N))]
    rw [Finset.sum_congr rfl fun p hp => coeff_curveCl_win N j h2.le hCr hp, ← Finset.mul_sum,
      core_sum N j h1 h2]
  have hR : ∑ τ : ι, formDeg (toForm (pLow j τ 1 * curveCl ι N j) : FormPol ι N) =
      -((dimGr ι N j : ℝ) * K * c) / (superFact N : ℝ) ^ Fintype.card ι := by
    simp only [formDeg, volExp_eq N j (ι := ι)]
    rw [← Finset.sum_div]
    congr 1
    have step : ∀ τ : ι, coeff (mono (winSet ι N j ∪ crSet ι N j))
        (toForm (pLow j τ 1 * curveCl ι N j) : FormPol ι N) =
        -∑ q ∈ (crSet ι N j).filter (fun s => s.1 = τ),
          coeff (mono ((winSet ι N j ∪ crSet ι N j).erase q)) (toForm (curveCl ι N j) : FormPol ι N) := by
      intro τ
      rw [show (toForm (pLow j τ 1 * curveCl ι N j) : FormPol ι N) =
          toForm (pLow j τ 1 : Pol ι N) * toForm (curveCl ι N j) from map_mul _ _ _]
      rw [toForm_pLow_eq, neg_mul, coeff_neg, Finset.sum_mul, coeff_sum]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      exact coeff_mono_X_mul _ _ (Finset.mem_union_right _ (Finset.mem_filter.mp hp).1) _
    simp only [step]
    rw [Finset.sum_neg_distrib, Finset.sum_fiberwise (crSet ι N j) (fun s => s.1)
      (fun p => coeff (mono ((winSet ι N j ∪ crSet ι N j).erase p)) (toForm (curveCl ι N j) : FormPol ι N))]
    rw [Finset.sum_congr rfl fun q hq => coeff_curveCl_cr N j h2.le hq, Finset.sum_const, hd, nsmul_eq_mul, hK, hc]
    ring
  rw [hL, hR]
  have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hNj : (N : ℝ) - j ≠ 0 := by
    have : (j : ℝ) < N := by exact_mod_cast h2
    linarith
  have hdR : (dimGr ι N j : ℝ) = (Fintype.card ι : ℝ) * ((j : ℝ) * ((N : ℝ) - j)) := by
    unfold dimGr; push_cast [Nat.cast_sub h2.le]; ring
  rw [hdR]
  have hsf : ((superFact N : ℝ) ^ Fintype.card ι) ≠ 0 := by
    apply pow_ne_zero
    unfold superFact
    exact_mod_cast (Finset.prod_pos fun k _ => Nat.factorial_pos k).ne'
  field_simp
  ring
end GlobalTheory.FlagCurve
