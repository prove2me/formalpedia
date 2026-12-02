-- Prove2me | solution 1 for DeGiorgi.regularizedLogMeasurable_integrableOn_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:36:11.242093+00:00
-- url     : https://prove2.me/submissions/e9f4f9e5-e403-4599-9bf3-61bb6c8b9344

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_f1.hex_f1.Thm_DeGiorgi_regularizedLog_integrableOn_ball
import Theorems.hex_4b.hex_b1.Thm_DeGiorgi_regularizedLogMeasurable_ae_eq

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {x₀ : E} {R : ℝ}
    (hsub : Metric.ball x₀ R ⊆ Metric.ball (0 : E) 1)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn
      (regularizedLogMeasurable (A := A) hu_pos hsuper hε)
      (Metric.ball x₀ R) volume := by
  have hint :
      IntegrableOn (regularizedLogFun (u := u) hε) (Metric.ball x₀ R) volume :=
    regularizedLog_integrableOn_ball (d := d) (A := A) hu_pos hsuper hsub hε
  have hEq :
      regularizedLogFun (u := u) hε =ᵐ[volume.restrict (Metric.ball x₀ R)]
        regularizedLogMeasurable (A := A) hu_pos hsuper hε := by
    exact ae_mono (Measure.restrict_mono hsub le_rfl)
      (regularizedLogMeasurable_ae_eq (d := d) (A := A) hu_pos hsuper hε)
  exact hint.congr_fun_ae hEq
end DeGiorgi
