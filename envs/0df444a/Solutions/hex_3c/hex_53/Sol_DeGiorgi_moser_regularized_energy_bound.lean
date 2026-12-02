-- Prove2me | solution 1 for DeGiorgi.moser_regularized_energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:52:34.975975+00:00
-- url     : https://prove2.me/submissions/59dd7e9d-6529-4c0a-869e-de954db0a772

import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
import Theorems.hex_65.hex_4e.Thm_DeGiorgi_moser_exact_regularized_energy_bound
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
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p ρ Cη ε N : ℝ}
    (hp : 1 < p)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hsub : IsSubsolution A.1 u)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) ρ)
    (hqual :
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) ρ)),
        x ∈ tsupport η → max (u x) 0 < N)
    (hpInt : IntegrableOn (fun x => (ε + |max (u x) 0|) ^ p)
        (Metric.ball (0 : E) ρ) volume) :
    let hwReg := moserExactRegPowerCutoffWitness (d := d) (u := u) (η := η)
      (ε := ε) (N := N) (p := p) (Cη := Cη)
      hε hN hu1 hη hη_bound hη_grad_bound
    ∫ x in Metric.ball (0 : E) ρ, ‖hwReg.weakGrad x‖ ^ 2 ∂volume ≤
      2 * Cη ^ 2 * (A.1.Λ * (p / (p - 1)) ^ 2 + 1) *
        ∫ x in Metric.ball (0 : E) ρ, (ε + |max (u x) 0|) ^ p ∂volume := by
  simpa using
    moser_exact_regularized_energy_bound
      (d := d) A (u := u) (η := η) (p := p) (ρ := ρ) (Cη := Cη) (ε := ε) (N := N)
      hp hρ hρ1 hε hN hsub hu1 hη hη_nonneg hη_bound hη_grad_bound hη_sub_ball hqual hpInt
end DeGiorgi
