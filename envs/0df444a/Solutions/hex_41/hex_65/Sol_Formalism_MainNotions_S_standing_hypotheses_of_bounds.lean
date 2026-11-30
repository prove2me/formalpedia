-- Prove2me | solution 1 for Formalism.MainNotions.S.standing_hypotheses_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:43:44.695852+00:00
-- url     : https://prove2.me/submissions/a993e7ea-75bf-4781-b4b2-97665ad7aa75

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Theorems.hex_e7.hex_c2.Thm_Formalism_MainNotions_S_five_le_k
import Theorems.hex_1f.hex_fa.Thm_Formalism_MainNotions_S_one_le_f
import Theorems.hex_51.hex_47.Thm_Formalism_MainNotions_S_one_lt_scL
import Theorems.hex_82.hex_14.Thm_Formalism_MainNotions_S_bOne_succ
import Theorems.hex_d4.hex_39.Thm_Formalism_MainNotions_S_scale_le_x
import Theorems.hex_8b.hex_4c.Thm_Formalism_MainNotions_S_bOne_ge
import Theorems.hex_19.hex_14.Thm_Formalism_MainNotions_S_log_root_discriminant_le
import Theorems.hex_b0.hex_22.Thm_Formalism_MainNotions_S_hyp3
import Theorems.hex_9b.hex_98.Thm_Formalism_MainNotions_S_XX_le_m
import Theorems.hex_ce.hex_96.Thm_Formalism_MainNotions_S_max_power_le_half_width
import Theorems.hex_f9.hex_66.Thm_Formalism_MainNotions_S_first_node_le_b_cubed
import Theorems.hex_c3.hex_a5.Thm_Formalism_MainNotions_S_count_power_le_discriminant
import Theorems.hex_ba.hex_8f.Thm_Formalism_MainNotions_S_node_gaps_large
import Theorems.hex_13.hex_29.Thm_Formalism_MainNotions_S_type_prime_size_bounds
import Theorems.hex_91.hex_be.Thm_Formalism_MainNotions_S_row_parameter_gaps_large
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_64.hex_73.Thm_Formalism_MainNotions_five_le_k


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L)
namespace Formalism.MainNotions.S
theorem _root_.solution (Sz : SizesAt L) (Cl cT CT : ℝ) (hCl0 : 0 < Cl) (hClC : Cl ≤ P.CCount) (hClG : Cl ≤ P.Cgap)
    (hX1 : 2 * Cl ≤ XX L) (h2 : 2 ≤ XX L) (h3 : 5 / szTh L ≤ XX L)
    (r1 : 8 * L.CGam ≤ P.CkLow) (r2 : 2 ≤ D.host.rdE)
    (r3 : ∀ u, L.sc.b ^ (cT * (D.R.m : ℝ)) ≤ Tr D u ∧ Tr D u ≤ L.sc.b ^ (CT * (D.R.m : ℝ))) :
    StandingHypotheses D L P.CkLow Cl (P.CYL + 1) (1 / 4) 3 cT CT := by
  obtain ⟨SzN, SzM, SzK, SzKR, -, -, SzQ, -, -, -, -, -, -, -, SzNo, -, SzD, SzW, -, -, -, -, -⟩ := Sz
  have hCl : Cl ≤ XX L := by linarith
  have hk5 := five_le_k (D := D)
  have hf1 := one_le_f (D := D)
  have hm2 : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hL1 := one_lt_scL L
  have hx2 : 2 ≤ L.sc.x := le_trans h2 (scale_le_x L)
  have hxe : 1 ≤ L.sc.x ^ L.sc.eps := hL1.le
  have hlrd : 0 ≤ Real.log D.host.rdE := Real.log_nonneg (by linarith)
  have hv1 : 1 ≤ D.host.v := by
    have : D.host.v = D.host.rdE / 2 := rfl
    rw [this]; linarith
  have hlv : 0 ≤ Real.log D.host.v := Real.log_nonneg hv1
  have hDel0 : 0 ≤ (D.s.Del : ℝ) := by exact_mod_cast D.s.Del_pos.le
  have hmfL : 0 ≤ (D.R.m : ℝ) ^ 5 * D.R.f * L.sc.L := by positivity
  have hm1 : 1 ≤ D.R.m := le_trans (by norm_num) D.R.two_le_m
  refine ⟨r1, ?_, hyp3 L SzN SzM, D.R.f_le_k, P.logf_le, ?_, ?_, ?_, ?_, ?_, log_root_discriminant_le L SzN SzQ Cl hCl0 h2 h3 hCl,
    (type_prime_size_bounds L P 0).1, (type_prime_size_bounds L P 0).2, (type_prime_size_bounds L P 1).1, (type_prime_size_bounds L P 1).2, ?_, ?_, first_node_le_b_cubed L P SzK h2 h3, hv1,
    count_power_le_discriminant L P Cl hCl0 hClC, node_gaps_large L P SzNo Cl hCl, row_parameter_gaps_large L P Cl hClG, r3, le_trans hCl (XX_le_m L SzM), hCl0⟩
  · have a := P.k_low
    have b : P.CkLow * ((D.R.m : ℝ) ^ 5 * D.R.f * L.sc.L) ≤ P.CkLow * ((D.R.m : ℝ) ^ 5 * D.R.f * L.sc.L) * L.sc.x ^ L.sc.eps :=
      le_mul_of_one_le_right (mul_nonneg P.CkLow_pos.le hmfL) hxe
    unfold LevelStarExponents.jG at a
    linarith
  · have a := SzKR.2.2.2.2.2.2.2.2.2.2.2.1
    have b : Cl * L.sc.L ≤ XX L * L.sc.L := mul_le_mul_of_nonneg_right hCl (by linarith)
    unfold XX at b
    linarith
  · have a := SzKR.1
    have hm3 : (1 : ℝ) ≤ (D.R.m : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have c : (D.R.m : ℝ) ^ 2 * L.sc.L ≤ (D.R.m : ℝ) ^ 5 * D.R.f * L.sc.L * L.sc.x ^ L.sc.eps := by
      have c1 : (D.R.m : ℝ) ^ 2 * L.sc.L ≤ (D.R.m : ℝ) ^ 2 * L.sc.L * ((D.R.m : ℝ) ^ 3 * D.R.f * L.sc.x ^ L.sc.eps) := by
        apply le_mul_of_one_le_right (by positivity)
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm3 hf1) hxe
      calc _ ≤ _ := c1
        _ = _ := by ring
    have d : Cl * ((D.R.m : ℝ) ^ 2 * L.sc.L) ≤ XX L * ((D.R.m : ℝ) ^ 5 * D.R.f * L.sc.L * L.sc.x ^ L.sc.eps) :=
      mul_le_mul hCl c (by positivity) (by linarith)
    unfold XX at d
    linarith
  · intro τ j h1 hj
    have a := SzD.2.2.2.2.1
    have b := bOne_ge L P hx2 τ j h1 hj
    have c : 2 * Cl * ((D.R.m : ℝ) * D.R.k * D.s.Del) ≤ XX L * ((D.R.m : ℝ) * D.R.k * D.s.Del) :=
      mul_le_mul_of_nonneg_right hX1 (by positivity)
    unfold XX at c
    linarith
  · have a := SzD.2.2.2.2.2.2.2
    have c : Cl * ((D.R.m : ℝ) * Real.log D.host.v) ≤ XX L * ((D.R.m : ℝ) * Real.log D.host.v) :=
      mul_le_mul_of_nonneg_right hCl (by positivity)
    unfold XX at c
    linarith
  · have a := SzKR.2.2.2.2.2.2.2.1
    have c : Cl * ((D.R.m : ℝ) ^ 3 * L.sc.L * Real.log D.host.rdE) ≤
        XX L * ((D.R.m : ℝ) ^ 3 * L.sc.L * Real.log D.host.rdE) :=
      mul_le_mul_of_nonneg_right hCl (by positivity)
    unfold XX at c
    linarith
  · intro τ j h1 hj
    refine ⟨le_trans (max_power_le_half_width L SzK SzW Cl hCl0 h2 h3 hCl) (bOne_ge L P hx2 τ j h1 hj), ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [bOne_succ τ j (by omega), Real.rpow_two]
    exact L.b_le τ ⟨j, by omega⟩
  · intro τ
    have a := P.bm_le τ (by omega)
    have e : D.R.m = D.R.m - 1 + 1 := by omega
    have b := bOne_succ τ (D.R.m - 1) (by omega)
    rw [← e] at b
    have b0 : bOne D τ 1 = (((D.hc τ).b ⟨0, by omega⟩ : ℚ) : ℝ) := bOne_succ τ 0 (by omega)
    rw [b, b0]
    exact_mod_cast a
end Formalism.MainNotions.S
