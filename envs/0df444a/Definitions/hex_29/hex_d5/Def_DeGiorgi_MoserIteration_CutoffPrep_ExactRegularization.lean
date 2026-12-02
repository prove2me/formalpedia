-- Prove2me | Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
-- name    : DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T23:42:22.075028+00:00
-- url     : https://prove2.me/theorems/29d5dc7a-76da-5f1f-8bd2-bec38153118d
-- title:
--   Exact Regularization
-- statement:
--   Definitions and structural lemmas for Exact Regularization, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_32.hex_16.Thm_DeGiorgi_moserExactRegPow_contDiff
import Theorems.hex_c5.hex_23.Thm_DeGiorgi_moserExactRegPow_deriv_bounded
import Theorems.hex_a6.hex_a1.Thm_DeGiorgi_moserExactRegPow_eq_shifted_of_nonneg_le_N
import Theorems.hex_88.hex_20.Thm_DeGiorgi_moserExactRegTestPow_contDiff
import Theorems.hex_c1.hex_67.Thm_DeGiorgi_moserExactRegTestPow_deriv_bounded
import Theorems.hex_0c.hex_f7.Thm_DeGiorgi_moserExactRegTestPow_eq_shifted_of_nonneg_le_N
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
noncomputable def moserPosPartWitnessUnitBall
    {u : E → ℝ}
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    MemW1pWitness 2 (fun x => max (u x) 0) (Metric.ball (0 : E) 1) := by
  let happrox0 :=
    moser_shiftApprox_on_ball_of_unitBall (d := d) (u := u) (s := (1 : ℝ)) (θ := 0)
      (by norm_num) (by norm_num) hu1
  let hw0 : MemW1pWitness 2 (positivePartSub u 0) (Metric.ball (0 : E) 1) :=
    positivePartSub_memW1pWitness_on_ball (d := d) (x₀ := (0 : E)) (s := (1 : ℝ))
      (by norm_num) hu1 0 happrox0
  have hEq : positivePartSub u 0 = fun x => max (u x) 0 := by
    funext x
    simp [positivePartSub]
  refine
    { memLp := by
        simpa [hEq] using hw0.memLp
      weakGrad := hw0.weakGrad
      weakGrad_component_memLp := hw0.weakGrad_component_memLp
      isWeakGrad := by
        simpa [hEq] using hw0.isWeakGrad }
noncomputable def moserExactRegPosPartWitness
    {u : E → ℝ} {ε N p : ℝ}
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    MemW1pWitness 2
      (fun x => moserExactRegPow ε N p (max (u x) 0))
      (Metric.ball (0 : E) 1) := by
  let hwPos := moserPosPartWitnessUnitBall (d := d) (u := u) hu1
  have hzero :
      moserExactRegPow ε N p 0 = 0 := by
    rw [moserExactRegPow_eq_shifted_of_nonneg_le_N (ε := ε) (N := N) (p := p) hε le_rfl hN]
    ring_nf
  exact
    (MemW1pWitness.comp_smooth_bounded
      (d := d) Metric.isOpen_ball hwPos
      (moserExactRegPow ε N p)
      (moserExactRegPow_contDiff (ε := ε) (N := N) (p := p) hε hN)
      hzero
      (moserExactRegPow_deriv_bounded (ε := ε) (N := N) (p := p) hε hN))
noncomputable def moserExactRegPowerCutoff
    (η u : E → ℝ) (ε N p : ℝ) : E → ℝ :=
  fun x => η x * moserExactRegPow ε N p (max (u x) 0)
noncomputable def moserExactRegPowerCutoffWitness
    {u η : E → ℝ} {ε N p Cη : ℝ}
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη) :
    MemW1pWitness 2
      (moserExactRegPowerCutoff η u ε N p)
      (Metric.ball (0 : E) 1) := by
  let hwReg :=
    moserExactRegPosPartWitness (d := d) (u := u) (ε := ε) (N := N) (p := p) hε hN hu1
  have hCη_nonneg : 0 ≤ Cη := by
    exact le_trans (norm_nonneg _) (hη_grad_bound (0 : E))
  exact hwReg.mul_smooth_bounded Metric.isOpen_ball hη
    (C₀ := 1) (C₁ := Cη) (by norm_num) hCη_nonneg hη_bound hη_grad_bound
noncomputable def moserExactRegTestCutoff
    (η u : E → ℝ) (ε N p : ℝ) : E → ℝ :=
  fun x => η x * (η x * moserExactRegTestPow ε N p (max (u x) 0))
noncomputable def moserExactRegTestCutoffWitness
    {u η : E → ℝ} {ε N p Cη : ℝ}
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη) :
    MemW1pWitness 2
      (moserExactRegTestCutoff η u ε N p)
      (Metric.ball (0 : E) 1) := by
  let hwTest :
      MemW1pWitness 2
        (fun x => moserExactRegTestPow ε N p (max (u x) 0))
        (Metric.ball (0 : E) 1) := by
      let hwPos := moserPosPartWitnessUnitBall (d := d) (u := u) hu1
      have hzero :
          moserExactRegTestPow ε N p 0 = 0 := by
        rw [moserExactRegTestPow_eq_shifted_of_nonneg_le_N (ε := ε) (N := N) (p := p) hε le_rfl hN]
        ring_nf
      exact
        (MemW1pWitness.comp_smooth_bounded
          (d := d) Metric.isOpen_ball hwPos
          (moserExactRegTestPow ε N p)
          (moserExactRegTestPow_contDiff (ε := ε) (N := N) (p := p) hε hN)
          hzero
          (moserExactRegTestPow_deriv_bounded (ε := ε) (N := N) (p := p) hε hN))
  have hCη_nonneg : 0 ≤ Cη := by
    exact le_trans (norm_nonneg _) (hη_grad_bound (0 : E))
  let hwη :=
    hwTest.mul_smooth_bounded Metric.isOpen_ball hη
      (C₀ := 1) (C₁ := Cη) (by norm_num) hCη_nonneg hη_bound hη_grad_bound
  exact
    hwη.mul_smooth_bounded Metric.isOpen_ball hη
      (C₀ := 1) (C₁ := Cη) (by norm_num) hCη_nonneg hη_bound hη_grad_bound
def moserEpsSeq (n : ℕ) : ℝ := (((n : ℝ) + 1) : ℝ)⁻¹
end DeGiorgi


