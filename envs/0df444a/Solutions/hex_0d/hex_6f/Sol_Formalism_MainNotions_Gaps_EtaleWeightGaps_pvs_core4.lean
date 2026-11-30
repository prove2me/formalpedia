-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.pvs_core4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:48:46.093957+00:00
-- url     : https://prove2.me/submissions/3960731f-b254-41d5-8315-6cd5396e997f

import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_f3.hex_67.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PvsDimYPos
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_81.hex_2d.Def_Formalism_LocalRingCardinality_FourthPowerRankLeNF
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Theorems.hex_4c.hex_34.Thm_Formalism_LatticeBaseChangeAlt_four_term_sum_bound_of_parameters
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_14.hex_07.Thm_Formalism_MainNotions_Gaps_T0_levels_real
import Theorems.hex_3d.hex_1d.Thm_Formalism_MainNotions_Gaps_T0_total_le_of_bounds
import Theorems.hex_46.hex_90.Thm_Formalism_MainNotions_Gaps_T0_total_named_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (A E Cd Q R δ lδ d D T c g₀ G PH Prw Pη Pd PO PD PQ RR L κ F' f r SS PP C k b m δ₂ q DF ρ ρ' : ℝ)
    (hR : 0 ≤ R) (hRδ : R * δ ≤ d) (hδ : 0 ≤ δ) (hlδ0 : 0 ≤ lδ) (hlδ : lδ ≤ Pd) (hD : 1 ≤ D) (hT : 1 ≤ T)
    (hG : 0 ≤ G) (hPrw : 1 / 2 ≤ Prw) (hPrwH : Prw ≤ PH) (hPη : 0 ≤ Pη) (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (hf : 1 ≤ f) (hk : 1 ≤ k) (hm : 1 ≤ m) (hmk : m ≤ k) (hb : 0 < b) (hδ₂ : 0 < δ₂) (hδ₂1 : δ₂ ≤ 1) (hq : 0 < q)
    (hRR : 1 ≤ RR) (hg : 1 ≤ g₀) (hρ'0 : 0 ≤ ρ')
    (h1 : 2 * A ≤ δ * lδ + 2 * SS + 8 / 3 * D * (D + 4) * δ * Prw * L
      + 2 * (D + 4) * (D + 1) * δ * (2 * G + 6 * PH) * L)
    (h2 : 2 * E ≤ T * c * (g₀ * ((D + 1) * δ * (2 * G + 6 * PH) * L + 4 / 3 * D * δ * Prw * L) + δ * Pη))
    (hSS : SS ≤ δ * (G * F')) (hF : F' ≤ (D + 2) * L + 5 * f * r ^ 2 * T) (hS2 : T * L ≤ 2 * κ)
    (hdeep : Cd ≤ ρ * (PD * κ)) (hquot : Q ≤ ρ' * PQ * κ)
    (hρ : ρ ≤ ρ' + 22 * D ^ 2 * d / T) (hρ' : ρ' ≤ 22 * D ^ 2 * d / T)
    (h25P : (2 * G + 6 * PH + Prw) * 25 ≤ PP) (hPηP : Pη ≤ PP) (hPDP : PD ≤ PP)
    (hPD : 3 / 2 * (Pd + PO) ≤ PD) (hPO : 19 * (f * r ^ 2) ≤ PO)
    (hP1 : 60 * G + 180 * PH + 44 * PD + 22 * PQ ≤ PP ^ 2 * D)
    (hCK : 4 * C ≤ PP ^ 2 * f) (hS1 : κ ≤ C * k * f * b) (hbκ : b ≤ κ)
    (hS5 : PP ^ 3 * T ^ 2 ≤ b) (hT3 : PP ^ 4 * D ^ 3 * k * f / (m * δ₂) ≤ T)
    (hc : c = RR * PP * DF ^ 2 / q) (hTc : T * c * g₀ ≤ 1) (hql : RR ^ 4 * PP ^ 3 * DF ^ 2 ≤ q) :
    R * (A + E) + Cd + Q ≤ d * f * m * b * δ₂ := by
  have hT0 : 0 < T := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hPH : 0 ≤ PH := by linarith
  have hd : 0 ≤ d := le_trans (mul_nonneg hR hδ) hRδ
  have hfr : 0 ≤ f * r ^ 2 := by positivity
  have hPd0 : 0 ≤ Pd := le_trans hlδ0 hlδ
  have hPO0 : 0 ≤ PO := le_trans (by positivity) hPO
  have hPD0 : 0 ≤ PD := le_trans (by positivity) hPD

  have hPP87 : 87 ≤ PP := by linarith
  have hPP0 : 0 < PP := by linarith
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hmδ : 0 < m * δ₂ := by positivity
  have hT3' : PP ^ 4 * D ^ 3 * k * f ≤ T * (m * δ₂) := by rwa [div_le_iff₀ hmδ] at hT3
  have hD3 : 1 ≤ D ^ 3 := one_le_pow₀ hD
  have hPPsq : 87 * PP ≤ PP ^ 2 := by
    have := mul_le_mul_of_nonneg_right hPP87 hPP0.le
    rw [sq]; exact this
  have hPP2 : 2 ≤ PP ^ 2 := by linarith
  have hPP24 : PP ^ 2 ≤ PP ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)

  obtain ⟨PQ', hPQ0, hPQle, hP1'⟩ : ∃ PQ' : ℝ, 0 ≤ PQ' ∧ PQ ≤ PQ' ∧
      60 * G + 180 * PH + 44 * PD + 22 * PQ' ≤ PP ^ 2 * D := by
    rcases le_total 0 PQ with h | h
    · exact ⟨PQ, h, le_rfl, hP1⟩
    · refine ⟨0, le_rfl, h, ?_⟩
      have := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ PP ^ 2) hD
      linarith

  have lev := Formalism.MainNotions.Gaps.T0.levels_real A (2 * E) R δ d D T (T * c * g₀) c (Prw * L) G PH Pη L F' (f * r ^ 2)
    (4 / 3 * δ) (4 / 3 * (D + 4) * δ) ((D + 4) * (D + 1) * δ * (2 * G + 6 * PH) * L)
    ((D + 1) * δ * (2 * G + 6 * PH) * L) SS (G * F') lδ hR hRδ hδ hlδ0 hD0 hT0.le hc0 (by positivity) hTc
    (by positivity) (mul_le_mul_of_nonneg_right hPrwH hL) hG hPH hPη hL hfr
    (le_trans h1 (le_of_eq (by ring))) (le_trans h2 (le_of_eq (by ring))) hSS le_rfl
    (le_trans hF (le_of_eq (by ring))) le_rfl le_rfl le_rfl le_rfl

  have tn := Formalism.MainNotions.Gaps.T0.total_named_real d D T c G PH Pη Pd 0 0 0 RR T L κ (f * r ^ 2) lδ 0 0 hd hD hT hG hPH
    le_rfl le_rfl hκ hS2 hlδ0 hlδ (by rw [zero_add]; exact div_nonneg (mul_nonneg (by positivity) hd) hT0.le)
    (by rw [zero_mul, zero_div, mul_zero])

  have hDeep : Cd ≤ d * (44 * PD * D ^ 2 * κ / T) := by
    have hPDκ : 0 ≤ PD * κ := mul_nonneg hPD0 hκ
    have hρ44 : ρ ≤ 44 * D ^ 2 * d / T := by
      have e : 44 * D ^ 2 * d / T = 22 * D ^ 2 * d / T + 22 * D ^ 2 * d / T := by ring
      rw [e]; linarith
    have e2 : ρ * (PD * κ) ≤ 44 * D ^ 2 * d / T * (PD * κ) := mul_le_mul_of_nonneg_right hρ44 hPDκ
    have e3 : 44 * D ^ 2 * d / T * (PD * κ) = d * (44 * PD * D ^ 2 * κ / T) := by ring
    linarith

  have hQ' : Q ≤ d * (22 * PQ' * D ^ 2 * κ / T) := by
    have e1 : ρ' * PQ * κ ≤ ρ' * PQ' * κ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPQle hρ'0) hκ
    have e2 : ρ' * (PQ' * κ) ≤ 22 * D ^ 2 * d / T * (PQ' * κ) := mul_le_mul_of_nonneg_right hρ' (by positivity)
    have e3 : 22 * D ^ 2 * d / T * (PQ' * κ) = d * (22 * PQ' * D ^ 2 * κ / T) := by ring
    have e4 : ρ' * PQ' * κ = ρ' * (PQ' * κ) := by ring
    linarith

  have r1 : (60 * G + 180 * PH + 44 * PD + 22 * PQ') * D ^ 2 ≤ PP ^ 2 * D ^ 3 := by
    have a : 60 * G + 180 * PH + 44 * PD + 22 * PQ' ≤ PP ^ 2 * D := hP1'
    calc (60 * G + 180 * PH + 44 * PD + 22 * PQ') * D ^ 2 ≤ PP ^ 2 * D * D ^ 2 :=
          mul_le_mul_of_nonneg_right a (by positivity)
      _ = PP ^ 2 * D ^ 3 := by ring
  have r2 : 5 * G * (f * r ^ 2) + Pd ≤ PP ^ 3 := by
    have a1 : 50 * G ≤ PP := by linarith
    have a2 : 28 * (f * r ^ 2) ≤ PP := by linarith
    have a3 : Pd ≤ PP := by linarith
    have a4 : (50 * G) * (28 * (f * r ^ 2)) ≤ PP * PP := mul_le_mul a1 a2 (by positivity) hPP0.le
    have a5 : PP * PP * 87 ≤ PP ^ 3 := by
      have : PP ^ 3 = PP * PP * PP := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hPP87 (by positivity)
    have a6 : PP * PP = PP ^ 2 := by ring
    have a7 : (50 * G) * (28 * (f * r ^ 2)) = 280 * (5 * G * (f * r ^ 2)) := by ring
    linarith
  have r3 : Pη / 2 ≤ PP ^ 2 := by linarith
  have tp := Formalism.MainNotions.Gaps.T0.total_le_of_bounds d D T c RR T κ (60 * G + 180 * PH + 44 * PD + 22 * PQ')
    (5 * G * (f * r ^ 2) + Pd) (Pη / 2) 0 PP hd hT0 hc0 hκ hT0 r1 r2 r3 (by positivity)

  have hC0 : 0 ≤ C := by
    by_contra h
    have hkfb : 0 < k * f * b := by positivity
    have := mul_neg_of_neg_of_pos (not_le.mp h) hkfb
    have e : C * (k * f * b) = C * k * f * b := by ring
    linarith
  have hbase : PP ^ 2 * k ≤ T * (m * δ₂) := by
    have e1 : PP ^ 2 * k ≤ PP ^ 4 * D ^ 3 * k * f := by
      calc PP ^ 2 * k ≤ PP ^ 4 * k := by gcongr
        _ = PP ^ 4 * 1 * k * 1 := by ring
        _ ≤ PP ^ 4 * D ^ 3 * k * f := by gcongr
    exact le_trans e1 hT3'
  have hmδk : m * δ₂ ≤ k := by
    have := mul_le_mul_of_nonneg_left hδ₂1 (by linarith : (0 : ℝ) ≤ m)
    linarith
  have hTPP : PP ^ 2 ≤ T := by
    have : PP ^ 2 * k ≤ T * k := le_trans hbase (mul_le_mul_of_nonneg_left hmδk hT0.le)
    exact le_of_mul_le_mul_right this (by linarith)
  have ps0 : PP ^ 3 * T ≤ f * m * b * δ₂ / 4 := by
    have e4 : 4 ≤ T * (m * δ₂) := by
      have := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ PP ^ 2) hk
      linarith
    have e5 : 4 ≤ T * (f * m * δ₂) := by
      have : T * (m * δ₂) ≤ T * (f * m * δ₂) := by
        have : m * δ₂ ≤ f * m * δ₂ := by
          have := mul_le_mul_of_nonneg_right hf hmδ.le
          linarith
        exact mul_le_mul_of_nonneg_left this hT0.le
      linarith
    have e6 : PP ^ 3 * T * 4 ≤ PP ^ 3 * T * (T * (f * m * δ₂)) := mul_le_mul_of_nonneg_left e5 (by positivity)
    have e7 : PP ^ 3 * T * (T * (f * m * δ₂)) = PP ^ 3 * T ^ 2 * (f * m * δ₂) := by ring
    have e8 : PP ^ 3 * T ^ 2 * (f * m * δ₂) ≤ b * (f * m * δ₂) := mul_le_mul_of_nonneg_right hS5 (by positivity)
    linarith
  have ps1 : 4 * C * PP ^ 2 * D ^ 3 * k / (m * δ₂) ≤ T := by
    refine le_trans ?_ hT3
    apply div_le_div_of_nonneg_right _ hmδ.le
    calc 4 * C * PP ^ 2 * D ^ 3 * k = (4 * C) * (PP ^ 2 * D ^ 3 * k) := by ring
      _ ≤ (PP ^ 2 * f) * (PP ^ 2 * D ^ 3 * k) := mul_le_mul_of_nonneg_right hCK (by positivity)
      _ = PP ^ 4 * D ^ 3 * k * f := by ring
  have pg := Formalism.LatticeBaseChangeAlt.four_term_sum_bound_of_parameters d PP D κ T c RR T C k f b m δ₂ q DF g₀ hd hT0 le_rfl hPP0 hD hRR hq hC0 (by linarith)
    (by linarith) hb.le (by linarith) hδ₂ hS1 ps0 ps1 hc hg hTc hql hTPP hPP2
  have e0 : R * (A + E) = R * (A + 1 / 2 * (2 * E)) := by ring
  have e2 : d * ((60 * G + 180 * PH + 44 * PD + 22 * PQ') * D ^ 2 * κ / T + (5 * G * (f * r ^ 2) + Pd) * T
        + Pη / 2 * T * c + 0 * (1 / T + RR ^ 2 * c) * κ / T) =
      d * ((60 * G + 180 * PH + 40 * 0) * D ^ 2 * κ / T + (5 * G * (f * r ^ 2) + Pd) * T + Pη / 2 * T * c
        + 0 * (0 + 0) * (1 / T + RR ^ 2 * c) * κ / T) + d * (44 * PD * D ^ 2 * κ / T)
        + d * (22 * PQ' * D ^ 2 * κ / T) := by ring
  have e3 : (0 : ℝ) * 0 * κ = 0 := by ring
  rw [e0]
  linarith
end Formalism.MainNotions.Gaps.EtaleWeightGaps
