-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.barrierValuesFromDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:49:48.014133+00:00
-- url     : https://prove2.me/submissions/a4a46edb-30da-446a-9316-65465b39ba94

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_03.hex_d9.Thm_Renaud2019_Parisian_Bridges_expectedReflectedRecordWeight
import Theorems.hex_86.hex_74.Thm_Renaud2019_Parisian_Bridges_reflectedPrefixExitWeights
import Theorems.hex_63.hex_af.Thm_Renaud2019_Parisian_Bridges_barrierCashInLevels
import Theorems.hex_8b.hex_a4.Thm_Renaud2019_Parisian_Bridges_aboveBarrierCashSplit
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q x b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (hP : IsParisianPolicy L x (barrierStrategy L x b))
    (hPb : IsParisianPolicy L b (barrierStrategy L b b))
    (Z : ℝ → ℝ) (hZ : ∀ x, 0 < Z x) (g : ℝ) (hg : 0 < g)
    (hE : ∀ x a : ℝ, x ≤ a → 0 ≤ a →
      killedUpValue L p q x a = ENNReal.ofReal (Z x/Z a))
    (hDiag : occupationPolicyValue L p q b (barrierStrategy L b b) = ENNReal.ofReal (Z b/g)) :
    occupationPolicyValue L p q x (barrierStrategy L x b) = ENNReal.ofReal
      (if x ≤ b then Z x/g else x-b+Z b/g) := by
  by_cases hx : x ≤ b
  · rw [if_pos hx]
    let K (z y : ℝ) : ℝ≥0∞ := ∫⁻ ω,
      let T := firstUp L 0 y ω
      if T < ⊤ then ENNReal.ofReal
        (Real.exp (-q*T.toReal-p*(negativeOccupation
          (riskProcess L z (barrierStrategy L z b)) T.toNNReal ω).toReal))
      else 0 ∂P
    have H := (Bridges.reflectedPrefixExitWeights L p q b hp hq).2 x hx
    change K x (b-x) = killedUpValue L p q x b at H
    rw [hE x b hx hb] at H
    have hxL := (Bridges.barrierCashInLevels L p q x b hp hq hx hP).2
    have hbL := (Bridges.barrierCashInLevels L p q b b hp hq le_rfl hPb).2
    change occupationPolicyValue L p q x (barrierStrategy L x b) =
      ∫⁻ y in Ioi (0 : ℝ), K x (b-x+y) at hxL
    change occupationPolicyValue L p q b (barrierStrategy L b b) =
      ∫⁻ y in Ioi (0 : ℝ), K b (b-b+y) at hbL
    simp only [sub_self,zero_add] at hbL
    have hFact (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) :
        K x (b-x+y) = ENNReal.ofReal (Z x/Z b)*K b y := by
      have h := Bridges.expectedReflectedRecordWeight L hL p q b x (b-x) y hx le_rfl (le_of_lt hy)
      change K x (b-x+y) = K x (b-x)*K b y at h
      rwa [H] at h
    rw [hxL,setLIntegral_congr_fun measurableSet_Ioi hFact,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ←hbL,hDiag,←ENNReal.ofReal_mul (div_nonneg (hZ x).le (hZ b).le)]
    congr 1
    field_simp [(hZ b).ne']
  · rw [if_neg hx,Bridges.aboveBarrierCashSplit L p q b x (le_of_not_ge hx) hP.1 hPb.1,hDiag,
      ENNReal.ofReal_add (sub_nonneg.mpr (le_of_not_ge hx)) (div_nonneg (hZ b).le hg.le)]
