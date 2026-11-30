-- Prove2me | solution 1 for Formalism.MainNotions.DIV.normU_le_of_Set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:30:58.911527+00:00
-- url     : https://prove2.me/submissions/3dc3cbd6-334d-485c-be9c-a0196f4d2711

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_31.hex_f0.Thm_Formalism_MainNotions_DIV_sum_fin_ite_ge
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV
theorem _root_.solution (D : D7) (L : SizeData₂ D) (Cn CP AP Cq Cs : ℝ) (hCn : 0 ≤ Cn) (j : ℕ)
    (w : D.what₂.Tau → ℤ) (hSet : placeRankTwoOne.SizeSettingLemmaThree D L Cn CP AP Cq j w) (hSz : placeRankTwoOne.Sizes D L Cs)
    (hEta : Formalism.MainNotions.SizeEta L) :
    placeRankTwoOne.normU D j w ≤ (7 + Cn) * ((D.R.f : ℝ) * D.R.m * L.sc.b) := by
  obtain ⟨-, -, hcl, hlow, -, hwin, -⟩ := hSet
  obtain ⟨-, -, -, -, -, -, -, -, -, hN, -, -, hkS, -⟩ := hSz
  have hx0 : 0 < L.sc.x := by linarith [L.sc.one_lt_alt]
  have hb0 : 0 < L.sc.b := by unfold Scale.b; exact Real.exp_pos _
  have hS0 := L.Sc_pos
  have hη0 := L.etaSz_pos
  have hw0 : 0 ≤ L.sc.w'' D.R.n := by
    unfold Scale.w'' Scale.b' Scale.a Scale.X' Scale.b; positivity
  have hk1 : (1 : ℝ) ≤ D.R.k := by
    have : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
    exact_mod_cast this
  have hm1 : (1 : ℝ) ≤ D.R.m := by
    have : 1 ≤ D.R.m := by have := D.R.two_le_m; omega
    exact_mod_cast this
  have hf1 : (1 : ℝ) ≤ D.R.f := by
    have : 1 ≤ D.R.f := by unfold Ranks.f Ranks.n; have := D.R.ord_pos; omega
    exact_mod_cast this
  have ht1 : (1 : ℝ) ≤ D.R.t := by
    have : 1 ≤ D.R.t := by have := D.R.rank_add_five_le; omega
    exact_mod_cast this
  have hr2k : (D.R.r : ℝ) ≤ 2 * D.R.k := by
    have : D.R.r ≤ 2 * D.R.k := by unfold Ranks.r; have := D.R.m_add_three_le_k; omega
    exact_mod_cast this
  have hrt : (D.R.r : ℝ) ≤ D.R.t := by
    have : D.R.r ≤ D.R.t := by unfold Ranks.r; have := D.R.rank_add_five_le; omega
    exact_mod_cast this
  have hrkm : (D.R.r : ℝ) ≤ D.R.k + D.R.m := by
    have : D.R.r ≤ D.R.k + D.R.m := by unfold Ranks.r; omega
    exact_mod_cast this
  have hr0 : (0 : ℝ) ≤ D.R.r := Nat.cast_nonneg _
  have hne : Nonempty D.what₂.Tau := Fintype.card_pos_iff.1 (by
    rw [D.what₂.card_Tau]; unfold Ranks.f Ranks.n; have := D.R.ord_pos; omega)
  obtain ⟨τ0⟩ := hne
  have hw2b : L.sc.w'' D.R.n ≤ 2 * L.sc.b := (hwin τ0).1.trans (hwin τ0).2

  have hrS : (D.R.r : ℝ) * L.Sc ≤ 4 * L.sc.b := by
    have : (D.R.r : ℝ) * L.Sc ≤ 2 * D.R.k * L.Sc := mul_le_mul_of_nonneg_right hr2k hS0.le
    nlinarith
  have hP : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 2 * D.R.f * (D.R.k : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 2 := one_le_pow₀ ht1
    have h3 : (1 : ℝ) ≤ (D.R.k : ℝ) ^ 3 := one_le_pow₀ hk1
    have h4 : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 2 * D.R.f := by nlinarith
    nlinarith
  have hηb : (D.R.t : ℝ) * L.etaSz ≤ L.sc.b := by
    have h1 := hEta.2.1
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : (D.R.t : ℝ) * L.etaSz ≤ (D.R.t : ℝ) * L.etaSz * ((D.R.t : ℝ) ^ 2 * D.R.f * (D.R.k : ℝ) ^ 3) :=
      le_mul_of_one_le_right (by positivity) hP
    have h3 : (D.R.t : ℝ) * L.etaSz * ((D.R.t : ℝ) ^ 2 * D.R.f * (D.R.k : ℝ) ^ 3) =
        L.etaSz * ((D.R.t : ℝ) ^ 3 * D.R.f * (D.R.k : ℝ) ^ 3) := by ring
    linarith
  have hrη : (D.R.r : ℝ) * L.etaSz ≤ L.sc.b :=
    (mul_le_mul_of_nonneg_right hrt hη0.le).trans hηb
  have hηb' : L.etaSz ≤ L.sc.b := by nlinarith
  have hNN : (D.R.r : ℝ) * ((D.R.r : ℝ) + D.R.t) ≤ L.sc.b := by
    have hNe : placeRankTwoOne.NN D = (D.R.k : ℝ) + D.R.m * ((D.R.t : ℝ) + 1) := by
      unfold placeRankTwoOne.NN Ranks.N; push_cast; ring
    have hN1 : (D.R.r : ℝ) ≤ placeRankTwoOne.NN D := by rw [hNe]; nlinarith
    have hN2 : (D.R.t : ℝ) ≤ placeRankTwoOne.NN D := by rw [hNe]; nlinarith
    have hN3 : (1 : ℝ) ≤ placeRankTwoOne.NN D := by linarith
    have h1 : (D.R.r : ℝ) * ((D.R.r : ℝ) + D.R.t) ≤ placeRankTwoOne.NN D * (2 * placeRankTwoOne.NN D) :=
      mul_le_mul hN1 (by linarith) (by linarith) (by linarith)
    have h2 : placeRankTwoOne.NN D * (2 * placeRankTwoOne.NN D) ≤ 4 * placeRankTwoOne.NN D ^ 3 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ placeRankTwoOne.NN D) (by linarith : (0:ℝ) ≤ placeRankTwoOne.NN D)]
    linarith
  set A : ℝ := L.Sc + L.etaSz + Cn * ((D.R.r : ℝ) + D.R.t) with hA
  have hCRT : 0 ≤ Cn * ((D.R.r : ℝ) + D.R.t) := by positivity
  have hrA : (D.R.r : ℝ) * A ≤ (5 + Cn) * L.sc.b := by
    have : (D.R.r : ℝ) * A = D.R.r * L.Sc + D.R.r * L.etaSz + Cn * ((D.R.r : ℝ) * ((D.R.r : ℝ) + D.R.t)) := by
      rw [hA]; ring
    have h2 : Cn * ((D.R.r : ℝ) * ((D.R.r : ℝ) + D.R.t)) ≤ Cn * L.sc.b := mul_le_mul_of_nonneg_left hNN hCn
    linarith
  have hterm : ∀ τ (i : Fin D.R.r), |(DV.kapW D j τ i : ℝ) - w τ| ≤
      A + (if D.R.k - 1 ≤ i.val then 2 * L.sc.b else 0) := by
    intro τ i
    by_cases h : i.val < D.R.k - 1
    · obtain ⟨h1, h2⟩ := hcl τ i h
      rw [if_neg (by omega), abs_le]
      constructor <;> linarith
    · rw [if_pos (by omega)]
      have h1 := hlow τ i (by omega)
      have hw := hwin τ
      have h3 : |((w τ : ℤ) : ℝ)| ≤ 2 * L.sc.b := by rw [abs_of_nonneg (by linarith)]; exact hw.2
      have h4 := abs_sub (DV.kapW D j τ i : ℝ) (w τ : ℝ)
      linarith
  have hrk : D.R.r = (D.R.k - 1) + D.R.m := by
    unfold Ranks.r; have := D.R.m_add_three_le_k; omega
  have hin : ∀ τ, (∑ i, |(DV.kapW D j τ i : ℝ) - w τ|) ≤ (5 + Cn) * L.sc.b + D.R.m * (2 * L.sc.b) := by
    intro τ
    calc (∑ i, |(DV.kapW D j τ i : ℝ) - w τ|)
        ≤ ∑ i : Fin D.R.r, (A + (if D.R.k - 1 ≤ i.val then 2 * L.sc.b else 0)) :=
          Finset.sum_le_sum fun i _ => hterm τ i
      _ = D.R.r * A + D.R.m * (2 * L.sc.b) := by
          rw [Finset.sum_add_distrib, sum_fin_ite_ge _ _ _ hrk, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by linarith
  unfold placeRankTwoOne.normU
  calc (∑ τ, ∑ i, |(DV.kapW D j τ i : ℝ) - w τ|)
      ≤ ∑ _τ : D.what₂.Tau, ((5 + Cn) * L.sc.b + D.R.m * (2 * L.sc.b)) := Finset.sum_le_sum fun τ _ => hin τ
    _ = D.R.f * ((5 + Cn) * L.sc.b + D.R.m * (2 * L.sc.b)) := by
        rw [Finset.sum_const, Finset.card_univ, D.what₂.card_Tau, nsmul_eq_mul]
    _ ≤ (7 + Cn) * ((D.R.f : ℝ) * D.R.m * L.sc.b) := by
        have h1 : (5 + Cn) * L.sc.b ≤ (5 + Cn) * L.sc.b * D.R.m :=
          le_mul_of_one_le_right (by positivity) hm1
        have h2 : (5 + Cn) * L.sc.b + D.R.m * (2 * L.sc.b) ≤ (7 + Cn) * (D.R.m * L.sc.b) := by linarith
        calc (D.R.f : ℝ) * ((5 + Cn) * L.sc.b + D.R.m * (2 * L.sc.b))
            ≤ D.R.f * ((7 + Cn) * (D.R.m * L.sc.b)) := mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = _ := by ring
end Formalism.MainNotions.DIV
