-- Prove2me | solution 1 for DeGiorgi.superExactPowerCutoffWitness_norm_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:14:12.303285+00:00
-- url     : https://prove2.me/submissions/06cd1f2e-fd91-49cd-a2d8-a70b5cc37aef

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_2b.hex_47.Thm_DeGiorgi_superExactPowerCutoffWitness_grad
import Theorems.hex_77.hex_ac.Thm_DeGiorgi_super_norm_fderiv_eq_norm_partials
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
    (x : E) :
    ‖(superExactPowerCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (a := a)
      (s := s) (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound hη_sub_ball).weakGrad x‖ ^ 2 ≤
      2 * (η x ^ 2 * (deriv (superExactShiftReg ε a) (u x)) ^ 2 * ‖hu1.weakGrad x‖ ^ 2) +
      2 * (‖fderiv ℝ η x‖ ^ 2 * (superExactShiftPow ε a (u x)) ^ 2) := by
  have hterm : ∀ i : Fin d,
      (superExactPowerCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (a := a)
        (s := s) (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound hη_sub_ball).weakGrad x i ^ 2 ≤
      2 * (η x * deriv (superExactShiftReg ε a) (u x) * hu1.weakGrad x i) ^ 2 +
      2 * ((fderiv ℝ η x) (EuclideanSpace.single i 1) *
        superExactShiftPow ε a (u x)) ^ 2 := by
    intro i
    rw [superExactPowerCutoffWitness_grad (d := d) (u := u) (η := η) (ε := ε) (a := a)
      (s := s) (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound hη_sub_ball x i]
    nlinarith [sq_nonneg
      (η x * deriv (superExactShiftReg ε a) (u x) * hu1.weakGrad x i -
        (fderiv ℝ η x) (EuclideanSpace.single i 1) * superExactShiftPow ε a (u x))]
  rw [EuclideanSpace.norm_eq (𝕜 := ℝ),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  simp_rw [Real.norm_eq_abs, sq_abs]
  rw [EuclideanSpace.norm_eq (𝕜 := ℝ) (hu1.weakGrad x),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  simp_rw [Real.norm_eq_abs, sq_abs]
  rw [show ‖fderiv ℝ η x‖ ^ 2 = ∑ i : Fin d,
      ((fderiv ℝ η x) (EuclideanSpace.single i 1)) ^ 2 by
    rw [super_norm_fderiv_eq_norm_partials (d := d) (f := η) (x := x),
      EuclideanSpace.norm_eq (𝕜 := ℝ),
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
    simp_rw [Real.norm_eq_abs, sq_abs]]
  calc
    ∑ i,
        (superExactPowerCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (a := a)
          (s := s) (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound hη_sub_ball).weakGrad x i ^ 2
        ≤ ∑ i,
            (2 * (η x * deriv (superExactShiftReg ε a) (u x) * hu1.weakGrad x i) ^ 2 +
              2 * ((fderiv ℝ η x) (EuclideanSpace.single i 1) *
                superExactShiftPow ε a (u x)) ^ 2) := by
            exact Finset.sum_le_sum fun i _ => hterm i
    _ =
        2 * (η x ^ 2 * deriv (superExactShiftReg ε a) (u x) ^ 2 *
          ∑ i, hu1.weakGrad x i ^ 2) +
        2 * ((∑ i, ((fderiv ℝ η x) (EuclideanSpace.single i 1)) ^ 2) *
          superExactShiftPow ε a (u x) ^ 2) := by
          have hring : ∀ i : Fin d,
              2 * (η x * deriv (superExactShiftReg ε a) (u x) * hu1.weakGrad x i) ^ 2 +
                2 * ((fderiv ℝ η x) (EuclideanSpace.single i 1) *
                  superExactShiftPow ε a (u x)) ^ 2 =
              2 * (η x ^ 2 * deriv (superExactShiftReg ε a) (u x) ^ 2 *
                (hu1.weakGrad x i ^ 2)) +
                2 * (((fderiv ℝ η x) (EuclideanSpace.single i 1)) ^ 2 *
                  superExactShiftPow ε a (u x) ^ 2) := by
            intro i
            ring
          simp_rw [hring, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [mul_comm, mul_left_comm, mul_assoc, ← Finset.mul_sum]
end DeGiorgi
