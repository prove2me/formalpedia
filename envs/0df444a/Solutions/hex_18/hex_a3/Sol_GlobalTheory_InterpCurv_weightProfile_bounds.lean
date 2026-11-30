-- Prove2me | solution 1 for GlobalTheory.InterpCurv.weightProfile_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:12:24.57029+00:00
-- url     : https://prove2.me/submissions/0050c9e3-448e-4460-8de9-cbc10d80dda7

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_42.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivFormulaStatement
import Definitions.hex_ff.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffDerivBoundStatement
import Definitions.hex_d4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticDerivBoundsStatement
import Definitions.hex_cc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivBoundsStatement
import Definitions.hex_c2.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRadiusDelNormBoundStatement
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticParameterBoundsOfDensityStatement
import Definitions.hex_7c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricGradientFormBound
import Theorems.hex_ba.hex_3e.Thm_GlobalTheory_InterpCurv_cutoff_flat
import Theorems.hex_0a.hex_2c.Thm_GlobalTheory_InterpCurv_logisticFactor_le
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_InterpCurv_logisticFactor_mem
import Theorems.hex_a1.hex_76.Thm_GlobalTheory_InterpCurv_weightProfile_eq
import Theorems.hex_16.hex_d0.Thm_GlobalTheory_T_cutoff_deriv_bound
import Theorems.hex_16.hex_48.Thm_GlobalTheory_T_logistic_deriv_bounds
import Theorems.hex_cb.hex_78.Thm_GlobalTheory_T_weightProfile_deriv_formula
import Theorems.hex_d8.hex_6b.Thm_GlobalTheory_T_weight_profile_deriv_bounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv
namespace GlobalTheory.InterpCurv
theorem _root_.solution {Cμ κ : ℝ} {χ : ℝ → ℝ} (hC : 0 ≤ Cμ) (hκ : 2 * Cμ + 2 < κ)
    (hχ : IsCutoff χ) : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ L : ℝ, 1 / 2 ≤ L → ∀ u : ℝ, 1 ≤ u →
      ContDiffAt ℝ 2 (weightProfile χ κ L t) u ∧ 0 ≤ weightProfile χ κ L t u ∧
      weightProfile χ κ L t u < 1 ∧
      |deriv (weightProfile χ κ L t) u| + |deriv (deriv (weightProfile χ κ L t)) u| ≤
        K₁ * (1 - weightProfile χ κ L t u) ∧
      |deriv (weightProfile χ κ L t) u| + |deriv (deriv (weightProfile χ κ L t)) u| ≤
        K₁ * (weightProfile χ κ L t u + Real.exp (-Cμ * u) * (1 - weightProfile χ κ L t u)) ∧
      deriv (weightProfile χ κ L t) u ^ 2 ≤ K₁ * weightProfile χ κ L t u *
        (weightProfile χ κ L t u + Real.exp (-Cμ * u) * (1 - weightProfile χ κ L t u)) := by
  obtain ⟨M, hM, hMb⟩ := GlobalTheory.T.cutoff_deriv_bound χ hχ
  have hκ0 : 0 < κ := by linarith
  refine ⟨(κ + κ ^ 2) + 100 * (M + 1) * (κ + 1) ^ 2, by positivity, ?_⟩
  intro t ht L hL u hu
  have hL0 : 0 < L := by linarith
  have hu0 : 0 < u := by linarith
  have hy0 : 0 < u / L := div_pos hu0 hL0
  obtain ⟨hcd, hd1, hd2⟩ := GlobalTheory.T.weightProfile_deriv_formula χ hχ κ L t u hL0 hu0
  obtain ⟨hσ0, hσ1⟩ := logisticFactor_mem κ L u
  have hc := hχ.mem (u / L) hy0.le
  have hρ := Real.exp_pos (-Cμ * u)
  have hf0 : 0 ≤ t * (χ (u / L) * logisticFactor κ L u) :=
    mul_nonneg ht.1 (mul_nonneg hc.1 hσ0.le)
  have hf1 : t * (χ (u / L) * logisticFactor κ L u) < 1 :=
    calc t * (χ (u / L) * logisticFactor κ L u) ≤ 1 * (1 * logisticFactor κ L u) :=
          mul_le_mul ht.2 (mul_le_mul_of_nonneg_right hc.2 hσ0.le) (mul_nonneg hc.1 hσ0.le)
            zero_le_one
      _ < 1 := by linarith
  have hK1 : 0 ≤ κ + κ ^ 2 := by positivity
  have hK2 : 0 ≤ 100 * (M + 1) * (κ + 1) ^ 2 := by positivity
  rw [hd1, hd2, weightProfile_eq]
  refine ⟨hcd, hf0, hf1, ?_⟩
  rcases lt_or_ge (u / L) 2 with hy2 | hy2
  · obtain ⟨e0, e1, e2⟩ := cutoff_flat hχ hy0 hy2
    obtain ⟨b1, b2, b3⟩ := GlobalTheory.T.logistic_deriv_bounds κ t (logisticFactor κ L u) (Real.exp (-Cμ * u)) hκ0 ht.1 ht.2
      hσ0 hσ1 hρ.le
    simp only [e0, e1, e2, zero_div, zero_mul, zero_add, one_mul, mul_zero, add_zero] at b1 b2 b3 hf0 hf1 ⊢
    have hg : 0 ≤ 1 - t * logisticFactor κ L u := by linarith
    refine ⟨b1.trans ?_, b2.trans ?_, b3.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK2) hg
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK2) (add_nonneg hf0 (mul_nonneg hρ.le hg))
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK2)
        hf0) (add_nonneg hf0 (mul_nonneg hρ.le hg))
  · have h2L : 2 * L ≤ u := by linarith [(le_div_iff₀ hL0).1 hy2]
    have hg : 0 ≤ 1 - t * (χ (u / L) * logisticFactor κ L u) := by linarith
    obtain ⟨s1, s2⟩ := logisticFactor_le hC hκ hL0 h2L hu
    obtain ⟨m1, m2, m3⟩ := hMb (u / L) hy0
    obtain ⟨b1, b2, b3⟩ := GlobalTheory.T.weight_profile_deriv_bounds κ M L t (χ (u / L)) (deriv χ (u / L))
      (deriv (deriv χ) (u / L)) (logisticFactor κ L u) (Real.exp (-Cμ * u)) hκ0 hM hL ht.1 ht.2
      hc.1 hc.2 m1 m2 m3 hσ0 s2 s1
    refine ⟨b1.trans ?_, b2.trans ?_, b3.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK1) hg
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK1) (add_nonneg hf0 (mul_nonneg hρ.le hg))
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK1)
        hf0) (add_nonneg hf0 (mul_nonneg hρ.le hg))
end GlobalTheory.InterpCurv
