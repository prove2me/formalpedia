-- Prove2me | solution 1 for DeGiorgi.deGiorgiLevel_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:28.168556+00:00
-- url     : https://prove2.me/submissions/25132dd3-e2d4-4055-8c9a-bb1527c9b4a6

import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Theorems.hex_1a.hex_e6.Thm_DeGiorgi_deGiorgiTail_sub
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
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution {lamStar : ℝ} (n : ℕ) :
    deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n =
      lamStar * (1 / 2 : ℝ) ^ (n + 2) := by
  calc
    deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n
        = lamStar * (deGiorgiTail n - deGiorgiTail (n + 1)) := by
            dsimp [deGiorgiLevel]
            ring
    _ = lamStar * (1 / 2 : ℝ) ^ (n + 2) := by rw [deGiorgiTail_sub]
end DeGiorgi
