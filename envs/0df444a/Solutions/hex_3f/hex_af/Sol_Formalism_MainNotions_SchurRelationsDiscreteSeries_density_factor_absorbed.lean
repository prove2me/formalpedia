-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.density_factor_absorbed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:52.792277+00:00
-- url     : https://prove2.me/submissions/9f059f21-45c9-4b40-a3cc-22e65b397cea

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_40.hex_e6.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_card_resid
import Theorems.hex_00.hex_49.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_primeSum_summable
import Theorems.hex_e6.hex_54.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_two_le_absNorm
import Theorems.hex_59.hex_38.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_num_pow
import Theorems.hex_1a.hex_21.Thm_Formalism_MainNotions_BridgeLemma_finrank_base_field_eq_degree
import Theorems.hex_b2.hex_49.Thm_Formalism_MainNotions_BridgeLemma_prime_ideal_norm_rpow_sum_le
import Theorems.hex_72.hex_36.Thm_Formalism_MainNotions_BridgeLemma_std_two_rS
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7b.hex_3a.Thm_Formalism_MainNotions_two_le_absNorm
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
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.BridgeLemma ValuativeRel IsDedekindDomain NumberField Ideal
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution (D : D7) (Ce : ℝ) (hCe : 8 ≤ Ce) (h1 : D.R.m ^ 4 ≤ D.R.f) (h2 : D.R.f ≤ D.R.k) :
    (1 + eSum D 4) * Real.exp (8 * BridgeLemma.qS D) ≤ 1 + eSum D Ce := by
  have hm := D.R.two_le_m
  have hmr : 2 * D.R.rS + 2 = D.R.m := std_two_rS D
  have hnum := num_pow D.R.k D.R.m D.R.f hm h1 h2
  have h16 : 16 ≤ D.R.m ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ D.R.m ^ 4 := Nat.pow_le_pow_left hm 4
  have h8 : 8 * D.R.m ≤ D.R.m ^ 4 := by
    have : 8 ≤ D.R.m ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ D.R.m ^ 3 := Nat.pow_le_pow_left hm 3
    calc 8 * D.R.m ≤ D.R.m ^ 3 * D.R.m := Nat.mul_le_mul_right _ this
      _ = D.R.m ^ 4 := by ring
  set s : ℕ := D.R.k - D.R.m with hs
  have hs3 : 3 ≤ s := by omega
  have hsR : (D.R.k : ℝ) - 2 * D.R.rS - 3 = (s : ℝ) - 1 := by
    have : (D.R.k : ℝ) = (s : ℝ) + (2 * D.R.rS + 2 : ℕ) := by
      rw [hmr, hs, Nat.cast_sub (by omega)]; ring
    rw [this]; push_cast; ring
  have hkR : (D.R.k : ℝ) = ((s : ℝ) - 1) + ((D.R.m : ℝ) + 1) := by
    have : D.R.k = s + D.R.m := by omega
    rw [this]; push_cast; ring
  set X : ℝ := ∑' p : HeightOneSpectrum (𝓞 D.host.F), ((absNorm p.asIdeal : ℕ) : ℝ) ^ (-((s : ℝ) - 1)) with hXdef
  have hsumX := primeSum_summable D.host.F ((s : ℝ) - 1) (by
    have : (3 : ℝ) ≤ s := by exact_mod_cast hs3
    linarith)
  have hX0 : 0 ≤ X := tsum_nonneg fun p => by positivity
  have hXle : X ≤ 1 / 4 := by
    have hle := prime_ideal_norm_rpow_sum_le D.host.F ((s : ℝ) - 1) (by
      have : (3 : ℝ) ≤ s := by exact_mod_cast hs3
      linarith)
    rw [finrank_base_field_eq_degree D] at hle
    have e : (2 : ℝ) ^ (2 - ((s : ℝ) - 1)) = 8 / 2 ^ s := by
      rw [show (2 : ℝ) - ((s : ℝ) - 1) = 3 - (s : ℝ) by ring, Real.rpow_sub (by norm_num), Real.rpow_natCast]; norm_num
    have hn : (32 : ℝ) * D.R.f ≤ 2 ^ s := by exact_mod_cast hnum
    have hp : (0 : ℝ) < 2 ^ s := by positivity
    have : (D.R.f : ℝ) * (8 / 2 ^ s) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_iff₀ hp]; linarith
    rw [e] at hle
    linarith
  have hterm : ∀ p : PlF D, (Nat.card 𝓀[(D.s.atP p).Fp] : ℝ) ^ (-(D.R.k : ℤ)) =
      ((absNorm p.asIdeal : ℕ) : ℝ) ^ (-(D.R.k : ℝ)) := by
    intro p
    rw [card_resid, zpow_neg, zpow_natCast, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hle8 : ∀ p : HeightOneSpectrum (𝓞 D.host.F), ((absNorm p.asIdeal : ℕ) : ℝ) ^ (-(D.R.k : ℝ)) ≤
      ((absNorm p.asIdeal : ℕ) : ℝ) ^ (-((s : ℝ) - 1)) / 8 := by
    intro p
    have hN : (2 : ℝ) ≤ ((absNorm p.asIdeal : ℕ) : ℝ) := by exact_mod_cast two_le_absNorm p
    have hN0 : (0 : ℝ) < ((absNorm p.asIdeal : ℕ) : ℝ) := by linarith
    rw [hkR, neg_add, Real.rpow_add hN0]
    have hm3 : (3 : ℝ) ≤ (D.R.m : ℝ) + 1 := by
      have : (2 : ℝ) ≤ D.R.m := by exact_mod_cast hm
      linarith
    have h8' : ((absNorm p.asIdeal : ℕ) : ℝ) ^ (-((D.R.m : ℝ) + 1)) ≤ 1 / 8 := by
      rw [Real.rpow_neg hN0.le]
      have : (8 : ℝ) ≤ ((absNorm p.asIdeal : ℕ) : ℝ) ^ ((D.R.m : ℝ) + 1) := by
        calc (8 : ℝ) = 2 ^ (3 : ℝ) := by norm_num
          _ ≤ 2 ^ ((D.R.m : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm3
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) hN (by positivity)
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have hpos : 0 ≤ ((absNorm p.asIdeal : ℕ) : ℝ) ^ (-((s : ℝ) - 1)) := by positivity
    calc ((absNorm p.asIdeal : ℕ) : ℝ) ^ (-((s : ℝ) - 1)) * ((absNorm p.asIdeal : ℕ) : ℝ) ^ (-((D.R.m : ℝ) + 1))
        ≤ ((absNorm p.asIdeal : ℕ) : ℝ) ^ (-((s : ℝ) - 1)) * (1 / 8) := mul_le_mul_of_nonneg_left h8' hpos
      _ = _ := by ring
  have hqS : BridgeLemma.qS D ≤ X / 8 := by
    unfold BridgeLemma.qS
    simp_rw [hterm]
    rw [hXdef, ← tsum_div_const]
    exact Summable.tsum_le_tsum hle8
      (Summable.of_nonneg_of_le (fun p => by positivity) hle8 (hsumX.div_const 8)) (hsumX.div_const 8)
  have hq0 : 0 ≤ BridgeLemma.qS D := by
    unfold BridgeLemma.qS
    exact tsum_nonneg fun p => zpow_nonneg (Nat.cast_nonneg _) _
  have hE : Real.exp (8 * BridgeLemma.qS D) ≤ 1 + 2 * X := by
    have h0 : 0 ≤ 8 * BridgeLemma.qS D := by positivity
    have h1' : 8 * BridgeLemma.qS D ≤ X := by linarith
    have hb := Real.exp_bound_div_one_sub_of_interval h0 (by linarith : 8 * BridgeLemma.qS D < 1)
    refine le_trans hb ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  unfold eSum
  rw [hsR]
  rw [← hXdef]
  have h4 : (0 : ℝ) ≤ 1 + 4 * X := by linarith
  calc (1 + 4 * X) * Real.exp (8 * BridgeLemma.qS D) ≤ (1 + 4 * X) * (1 + 2 * X) := mul_le_mul_of_nonneg_left hE h4
    _ ≤ 1 + Ce * X := by nlinarith
end Formalism.MainNotions.SchurRelationsDiscreteSeries
