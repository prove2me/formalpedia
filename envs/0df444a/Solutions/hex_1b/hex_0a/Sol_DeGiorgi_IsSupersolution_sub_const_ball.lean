-- Prove2me | solution 1 for DeGiorgi.IsSupersolution.sub_const_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:26:33.044962+00:00
-- url     : https://prove2.me/submissions/de2572b7-7663-40fc-81ff-bfb067429908

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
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
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
namespace IsSupersolution
theorem _root_.solution
    {c : E} {r : ℝ} (_hr : 0 < r)
    {A : EllipticCoeff d (Metric.ball c r)} {u : E → ℝ}
    (hsuper : IsSupersolution A u) (k : ℝ) :
    IsSupersolution A (fun x => u x - k) := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball c r)) := by
    rw [MeasureTheory.isFiniteMeasure_iff]
    simpa using (measure_ball_lt_top (μ := volume) (x := c) (r := r))
  let hu : MemW1pWitness 2 u (Metric.ball c r) := MemW1p.someWitness hsuper.1
  let huShift : MemW1pWitness 2 (fun x => u x - k) (Metric.ball c r) :=
    hu.sub_const Metric.isOpen_ball k
  refine ⟨huShift.memW1p, ?_⟩
  intro hv φ hφ0 hφ hφ_nonneg
  let huBackRaw : MemW1pWitness 2 (fun x => (u x - k) - (-k)) (Metric.ball c r) :=
    hv.sub_const Metric.isOpen_ball (-k)
  let huBack : MemW1pWitness 2 u (Metric.ball c r) :=
    MemW1pWitness.of_ae_eq (Ω := Metric.ball c r)
      (Filter.Eventually.of_forall fun x => by ring) huBackRaw
  have hineq : 0 ≤ bilinFormOfCoeff A huBack hφ := hsuper.2 huBack φ hφ0 hφ hφ_nonneg
  exact hineq
end IsSupersolution
end DeGiorgi
