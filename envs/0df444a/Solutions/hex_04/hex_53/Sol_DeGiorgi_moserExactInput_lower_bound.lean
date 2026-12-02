-- Prove2me | solution 1 for DeGiorgi.moserExactInput_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:37:23.802014+00:00
-- url     : https://prove2.me/submissions/24e82305-74db-4e71-b27d-6afc4cd129fb

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    -ε / 2 ≤ moserExactInput ε N t := by
  by_cases ht0 : t ≤ -ε / 2
  · have hσL : moserExactLeftTransition ε t = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      have : 1 + (2 / ε) * t ≤ 0 := by
        have hcoeff_nonneg : 0 ≤ 2 / ε := by positivity
        have hmul : (2 / ε) * t ≤ (2 / ε) * (-ε / 2) :=
          mul_le_mul_of_nonneg_left ht0 hcoeff_nonneg
        have hEq : (2 / ε) * (-ε / 2) = (-1 : ℝ) := by
          field_simp [hε.ne']
        linarith [hmul, hEq]
      exact this
    have hσR_nonneg : 0 ≤ Real.smoothTransition (N + 1 - t) := Real.smoothTransition.nonneg _
    have hσR_le : Real.smoothTransition (N + 1 - t) ≤ 1 := Real.smoothTransition.le_one _
    calc
      -ε / 2 ≤ 0 := by linarith
      _ ≤ moserExactInput ε N t := by
        dsimp [moserExactInput]
        have : 0 ≤ N * (1 - Real.smoothTransition (N + 1 - t)) := by
          have hfac : 0 ≤ 1 - Real.smoothTransition (N + 1 - t) := by linarith
          exact mul_nonneg hN hfac
        simpa [hσL] using this
  · have ht0' : -ε / 2 < t := lt_of_not_ge ht0
    have hσL_nonneg : 0 ≤ moserExactLeftTransition ε t := Real.smoothTransition.nonneg _
    have hσR_nonneg : 0 ≤ Real.smoothTransition (N + 1 - t) := Real.smoothTransition.nonneg _
    have hσR_le : Real.smoothTransition (N + 1 - t) ≤ 1 := Real.smoothTransition.le_one _
    have hterm1 : -ε / 2 ≤ t * moserExactLeftTransition ε t * Real.smoothTransition (N + 1 - t) := by
      have hmul_nonneg :
          0 ≤ moserExactLeftTransition ε t * Real.smoothTransition (N + 1 - t) := by
        positivity
      have hmul_le_one :
          moserExactLeftTransition ε t * Real.smoothTransition (N + 1 - t) ≤ 1 := by
        have hσL_le : moserExactLeftTransition ε t ≤ 1 := Real.smoothTransition.le_one _
        have hmul :
            moserExactLeftTransition ε t * Real.smoothTransition (N + 1 - t) ≤
              1 * Real.smoothTransition (N + 1 - t) := by
          exact mul_le_mul_of_nonneg_right hσL_le hσR_nonneg
        linarith
      by_cases ht_nonneg : 0 ≤ t
      · have hnonneg_term : 0 ≤ t * moserExactLeftTransition ε t * Real.smoothTransition (N + 1 - t) := by
          positivity
        linarith
      · have ht_neg : t < 0 := lt_of_not_ge ht_nonneg
        have hmono : t ≤ t * (moserExactLeftTransition ε t * Real.smoothTransition (N + 1 - t)) := by
          have hle := mul_le_mul_of_nonpos_left hmul_le_one ht_neg.le
          simpa using hle
        linarith
    have hterm2 : 0 ≤ N * (1 - Real.smoothTransition (N + 1 - t)) := by
      have hfac : 0 ≤ 1 - Real.smoothTransition (N + 1 - t) := by linarith
      exact mul_nonneg hN hfac
    dsimp [moserExactInput]
    linarith
end DeGiorgi
