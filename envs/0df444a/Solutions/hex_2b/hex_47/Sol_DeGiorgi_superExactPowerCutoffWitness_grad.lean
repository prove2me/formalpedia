-- Prove2me | solution 1 for DeGiorgi.superExactPowerCutoffWitness_grad
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:09:17.547661+00:00
-- url     : https://prove2.me/submissions/fcbe07e2-a846-409c-a6ed-10f307579514

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_56.hex_9d.Thm_DeGiorgi_superExactPowerCutoffRegWitness_grad
import Theorems.hex_27.hex_89.Thm_DeGiorgi_superEtaWitness_grad
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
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
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {ε a s Cη : ℝ}
    (hε : 0 < ε) (ha : a < 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s)
    (x : E) (i : Fin d) :
    (superExactPowerCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (a := a)
      (s := s) (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound hη_sub_ball).weakGrad x i =
      η x * deriv (superExactShiftReg ε a) (u x) * hu1.weakGrad x i +
        (fderiv ℝ η x) (EuclideanSpace.single i 1) * superExactShiftPow ε a (u x) := by
  rw [show
      (superExactPowerCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (a := a)
        (s := s) (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound hη_sub_ball).weakGrad x i =
      (superExactPowerCutoffRegWitness (d := d) (u := u) (η := η) (ε := ε) (a := a)
        (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound).weakGrad x i +
        ε ^ a * (superEtaWitness (d := d) (η := η) (s := s) hη hη_sub_ball).weakGrad x i by
      simp [superExactPowerCutoffWitness, MemW1pWitness.add, MemW1pWitness.smul,
        smul_eq_mul],
    superExactPowerCutoffRegWitness_grad (d := d) (u := u) (η := η) (ε := ε) (a := a)
      (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound x i,
    superEtaWitness_grad (d := d) (η := η) (s := s) hη hη_sub_ball x i]
  simp [superExactShiftPow, superExactShiftReg]
  ring
end DeGiorgi
