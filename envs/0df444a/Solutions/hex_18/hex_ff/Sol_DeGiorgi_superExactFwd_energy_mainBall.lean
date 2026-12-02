-- Prove2me | solution 1 for DeGiorgi.superExactFwd_energy_mainBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:18:30.633534+00:00
-- url     : https://prove2.me/submissions/d98fcd6e-ee64-40c8-9174-0e8dab96c223

import Definitions.hex_a6.hex_d1.Def_DeGiorgi_Supersolutions_ForwardIteration_Basics
import Definitions.hex_c1.hex_89.Def_DeGiorgi_Supersolutions_ForwardIteration_Energy
import Theorems.hex_aa.hex_99.Thm_DeGiorgi_superPowerCutoffFwd_energy_bound_reg
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_58.hex_c3.Thm_DeGiorgi_HasWeakPartialDeriv_ae_eq
import Theorems.hex_d3.hex_7e.Thm_DeGiorgi_MemW1pWitness_ae_eq
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_6a.hex_0e.Thm_DeGiorgi_superEpsSeq_pos
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 1000000
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |u x| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∀ n,
      let hwvBig : MemW1pWitness 2
          (superExactPowerCutoff η u (superEpsSeq n) (p / 2))
          (Metric.ball (0 : E) 1) :=
        superExactPowerCutoffWitness (d := d) (u := u) (η := η)
          (ε := superEpsSeq n) (a := p / 2) (s := s) (Cη := Cη)
          (superEpsSeq_pos n) (by linarith) (hsuper.1.someWitness)
          hη hη_bound hη_grad_bound hη_sub_ball
      let hwv : MemW1pWitness 2
          (superExactPowerCutoff η u (superEpsSeq n) (p / 2))
          (Metric.ball (0 : E) s) :=
        hwvBig.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 - p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s,
            superExactShiftPow (superEpsSeq n) p (u x) ∂volume := by
  intro n
  let Ω : Set E := Metric.ball (0 : E) s
  let μ : Measure E := volume.restrict Ω
  let hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1) := hsuper.1.someWitness
  let hwvBig : MemW1pWitness 2
      (superExactPowerCutoff η u (superEpsSeq n) (p / 2))
      (Metric.ball (0 : E) 1) :=
    superExactPowerCutoffWitness (d := d) (u := u) (η := η)
      (ε := superEpsSeq n) (a := p / 2) (s := s) (Cη := Cη)
      (superEpsSeq_pos n) (by linarith) hu1 hη hη_bound hη_grad_bound hη_sub_ball
  let hwv : MemW1pWitness 2
      (superExactPowerCutoff η u (superEpsSeq n) (p / 2))
      Ω :=
    hwvBig.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
  obtain ⟨hwvReg, -, henergyReg⟩ :=
    superPowerCutoffFwd_energy_bound_reg (d := d) hd A
      (u := u) (η := η) (p := p) (s := s) (Cη := Cη) (ε := superEpsSeq n)
      hp hp1 (superEpsSeq_pos n) hs hs1 hu_pos hsuper hpInt hη hη_bound hη_grad_bound
      hη_sub_ball
  have hae_grad :
      hwvReg.weakGrad =ᵐ[μ] hwv.weakGrad := by
    simpa [μ, Ω, hwv] using
      (MemW1pWitness.ae_eq (d := d) Metric.isOpen_ball hwvReg hwv)
  have hgrad_sq_eq :
      ∫ x in Ω, ‖hwvReg.weakGrad x‖ ^ 2 ∂volume =
        ∫ x in Ω, ‖hwv.weakGrad x‖ ^ 2 ∂volume := by
    exact integral_congr_ae (hae_grad.fun_comp (fun z => ‖z‖ ^ 2))
  calc
    ∫ x in Ω, ‖hwv.weakGrad x‖ ^ 2 ∂volume
        = ∫ x in Ω, ‖hwvReg.weakGrad x‖ ^ 2 ∂volume := by
            symm
            exact hgrad_sq_eq
    _ ≤ 2 * Cη ^ 2 * (A.1.Λ * (p / (1 - p)) ^ 2 + 1) *
          ∫ x in Ω, superExactShiftPow (superEpsSeq n) p (u x) ∂volume := henergyReg
end DeGiorgi
