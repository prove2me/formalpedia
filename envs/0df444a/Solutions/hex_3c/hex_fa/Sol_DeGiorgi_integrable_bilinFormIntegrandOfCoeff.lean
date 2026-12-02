-- Prove2me | solution 1 for DeGiorgi.integrable_bilinFormIntegrandOfCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:50:39.498255+00:00
-- url     : https://prove2.me/submissions/ac14f4a6-fc97-4186-bdcd-b8fd525d4e1b

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_d3.hex_a3.Thm_DeGiorgi_aestronglyMeasurable_bilinFormIntegrandOfCoeff
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_25.hex_8b.Thm_DeGiorgi_EllipticCoeff_mixed_bound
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
    {Ω : Set E} {u v : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω) :
    Integrable (bilinFormIntegrandOfCoeff A hu hv) (volume.restrict Ω) := by
  let μ : Measure E := volume.restrict Ω
  have hprod_memLp :
      MemLp (fun x => ‖hu.weakGrad x‖ * ‖hv.weakGrad x‖) 1 μ := by
    simpa [Pi.mul_def, mul_comm] using (hv.weakGrad_memLp.norm.mul hu.weakGrad_memLp.norm)
  have hdom_int :
      Integrable (fun x => A.Λ * (‖hu.weakGrad x‖ * ‖hv.weakGrad x‖)) μ := by
    rw [← memLp_one_iff_integrable]
    exact hprod_memLp.const_mul A.Λ
  have hbound :
      ∀ᵐ x ∂μ, ‖bilinFormIntegrandOfCoeff A hu hv x‖ ≤
        A.Λ * (‖hu.weakGrad x‖ * ‖hv.weakGrad x‖) := by
    filter_upwards [A.mixed_bound] with x hx
    simpa [bilinFormIntegrandOfCoeff, real_inner_comm, mul_assoc, mul_comm, mul_left_comm] using
      hx (hu.weakGrad x) (hv.weakGrad x)
  exact Integrable.mono' hdom_int
    (aestronglyMeasurable_bilinFormIntegrandOfCoeff A hu hv)
    hbound
end DeGiorgi
