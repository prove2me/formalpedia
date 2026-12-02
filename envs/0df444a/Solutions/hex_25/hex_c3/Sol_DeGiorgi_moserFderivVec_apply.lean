-- Prove2me | solution 1 for DeGiorgi.moserFderivVec_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:34:52.566069+00:00
-- url     : https://prove2.me/submissions/28d93dae-8e1f-4d6a-9730-3561defbb74f

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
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
    {η : E → ℝ} {x : E} (i : Fin d) :
    moserFderivVec η x i = (fderiv ℝ η x) (EuclideanSpace.single i 1) := by
  calc
    moserFderivVec η x i = inner ℝ (moserFderivVec η x) (EuclideanSpace.single i (1 : ℝ)) := by
      simpa using
        (EuclideanSpace.inner_single_right (i := i) (a := (1 : ℝ)) (moserFderivVec η x)).symm
    _ = ((InnerProductSpace.toDual ℝ E) (moserFderivVec η x)) (EuclideanSpace.single i (1 : ℝ)) := by
      rw [InnerProductSpace.toDual_apply_apply]
    _ = (fderiv ℝ η x) (EuclideanSpace.single i 1) := by
      simp [moserFderivVec]
end DeGiorgi
