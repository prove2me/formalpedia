-- Prove2me | solution 1 for DeGiorgi.coeffMulLpL_inner_gradLpOfWitness_eq_bilinFormOfCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:00:47.188162+00:00
-- url     : https://prove2.me/submissions/a124a102-2c0f-47e4-9c48-cac0d874ea4b

import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_79.Thm_DeGiorgi_MemW1pWitness_weakGrad_memLp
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
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (A : EllipticCoeff d Ω)
    {u v : E → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω) :
    ⟪coeffMulLpL A (gradLpOfWitness hu), gradLpOfWitness hv⟫_ℝ =
      bilinFormOfCoeff A hu hv := by
  rw [MeasureTheory.L2.inner_def, bilinFormOfCoeff]
  apply integral_congr_ae
  filter_upwards
    [coeffApplyLp_ae_eq A (gradLpOfWitness hu),
      MemLp.coeFn_toLp hu.weakGrad_memLp,
      MemLp.coeFn_toLp hv.weakGrad_memLp] with x hxA hxu hxv
  have hxcoeff :
      ((coeffMulLpL A) (gradLpOfWitness hu)) x = matMulE (A.a x) (hu.weakGrad x) := by
    simpa [coeffMulLpL, gradLpOfWitness, hxu] using hxA
  have hxgrad :
      (gradLpOfWitness hv) x = hv.weakGrad x := by
    simpa [gradLpOfWitness] using hxv
  simp [bilinFormIntegrandOfCoeff, hxcoeff, hxgrad]
end DeGiorgi
