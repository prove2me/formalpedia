-- Prove2me | solution 1 for DeGiorgi.solution_integrableOn_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:01:54.524023+00:00
-- url     : https://prove2.me/submissions/77f83d16-945e-4e56-a61a-0c9feb87c655

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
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
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} (hsol : IsSolution A.1 u) :
    IntegrableOn u (Metric.ball (0 : E) 1) volume := by
  letI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) 1)) := by
    refine ⟨?_⟩
    simpa [Measure.restrict_apply, measurableSet_ball] using
      (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := (1 : ℝ)))
  let hu : MemW1pWitness 2 u (Metric.ball (0 : E) 1) := MemW1p.someWitness hsol.1.1
  have hp : (1 : ENNReal) ≤ 2 := by norm_num
  simpa [IntegrableOn] using hu.memLp.integrable hp
end DeGiorgi
