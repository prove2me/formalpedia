-- Prove2me | solution 1 for DeGiorgi.IsSupersolution.neg_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:26:49.639465+00:00
-- url     : https://prove2.me/submissions/d59cc547-5fa7-4319-9941-4c2e9399e0fc

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_c8.hex_bd.Thm_DeGiorgi_bilinFormOfCoeff_smul_left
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
    (hsuper : IsSupersolution A u) :
    IsSubsolution A (fun x => -u x) := by
  let hu : MemW1pWitness 2 u (Metric.ball c r) := MemW1p.someWitness hsuper.1
  let hneg : MemW1pWitness 2 (fun x => -u x) (Metric.ball c r) := by
    simpa using hu.smul (-1)
  refine ⟨hneg.memW1p, ?_⟩
  intro hv φ hφ0 hφ hφ_nonneg
  let huBackRaw : MemW1pWitness 2 (fun x => (-1 : ℝ) * (-u x)) (Metric.ball c r) := hv.smul (-1)
  let huBack : MemW1pWitness 2 u (Metric.ball c r) :=
    MemW1pWitness.of_ae_eq (Ω := Metric.ball c r)
      (Filter.Eventually.of_forall fun x => by ring) huBackRaw
  have hineq : 0 ≤ bilinFormOfCoeff A huBack hφ := hsuper.2 huBack φ hφ0 hφ hφ_nonneg
  have hsmul : bilinFormOfCoeff A huBack hφ = -bilinFormOfCoeff A hv hφ := by
    change bilinFormOfCoeff A (hv.smul (-1)) hφ = -bilinFormOfCoeff A hv hφ
    simpa using (bilinFormOfCoeff_smul_left (-1) A hv hφ)
  rw [hsmul] at hineq
  linarith
end IsSupersolution
end DeGiorgi
