-- Prove2me | solution 1 for DeGiorgi.moserRegTestCutoff_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:49:33.059238+00:00
-- url     : https://prove2.me/submissions/b436be5b-ff69-46e2-b50b-4e64de6336b9

import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Theorems.hex_b0.hex_91.Thm_DeGiorgi_moserRegTestPow_nonneg_of_nonneg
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
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {ε N p : ℝ}
    (hε : 0 < ε) (hN : 0 ≤ N) (hp : 1 < p) :
    ∀ x, 0 ≤ moserRegTestCutoff η u ε N p x := by
  intro x
  dsimp [moserRegTestCutoff]
  -- η x * (η x * f x) = η x ^ 2 * f x where f = moserRegTestPow ... ≥ 0
  have hf_nonneg : 0 ≤ moserRegTestPow ε N p (min (max (u x) 0) N) := by
    exact moserRegTestPow_nonneg_of_nonneg hε hN (le_min (le_max_right _ _) hN) hp
  have : η x * (η x * moserRegTestPow ε N p (min (max (u x) 0) N)) =
      η x ^ 2 * moserRegTestPow ε N p (min (max (u x) 0) N) := by ring
  rw [this]
  exact mul_nonneg (sq_nonneg _) hf_nonneg
end DeGiorgi
