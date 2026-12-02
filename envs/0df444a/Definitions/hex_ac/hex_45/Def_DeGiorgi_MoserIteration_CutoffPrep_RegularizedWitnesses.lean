-- Prove2me | Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
-- name    : DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T23:43:44.590716+00:00
-- url     : https://prove2.me/theorems/ac4569ce-1e64-5c0d-b9f2-bc28e32e0f82
-- title:
--   Regularized Witnesses
-- statement:
--   Definitions and structural lemmas for Regularized Witnesses, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedWitnesses.lean

import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_a4.hex_38.Thm_DeGiorgi_moserRegPow_contDiff
import Theorems.hex_fd.hex_90.Thm_DeGiorgi_moserRegPow_deriv_bounded
import Theorems.hex_33.hex_94.Thm_DeGiorgi_moserRegPow_eq_zero_of_nonpos
import Theorems.hex_01.hex_31.Thm_DeGiorgi_moserRegTestPow_contDiff
import Theorems.hex_5e.hex_fd.Thm_DeGiorgi_moserRegTestPow_deriv_bounded
import Theorems.hex_4f.hex_93.Thm_DeGiorgi_moserRegTestPow_eq_zero_of_nonpos

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
noncomputable def moserRegClippedPosPartWitness
    {u : E → ℝ} {s ε N p : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hε : 0 < ε) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    MemW1pWitness 2
      (fun x => moserRegPow ε N p (min (max (u x) 0) N))
      (Metric.ball (0 : E) s) := by
  let hwClip :=
    moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1
  exact (MemW1pWitness.comp_smooth_bounded
    (d := d) Metric.isOpen_ball hwClip (moserRegPow ε N p)
    (moserRegPow_contDiff (ε := ε) (N := N) (p := p) hε hN)
    (moserRegPow_eq_zero_of_nonpos (ε := ε) (N := N) (p := p) hε hN (le_rfl : (0 : ℝ) ≤ 0))
    (moserRegPow_deriv_bounded (ε := ε) (N := N) (p := p) hε hN))
noncomputable def moserRegPowerCutoffWitness
    {u η : E → ℝ} {s ε N p Cη : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hε : 0 < ε) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη) :
    MemW1pWitness 2
      (fun x => η x * moserRegPow ε N p (min (max (u x) 0) N))
      (Metric.ball (0 : E) s) := by
  let hwReg :=
    moserRegClippedPosPartWitness (d := d) (u := u) (s := s) (ε := ε) (N := N) (p := p)
      hs hs1 hε hN hu1
  have hCη_nonneg : 0 ≤ Cη := by
    have := hη_grad_bound (0 : E)
    exact le_trans (norm_nonneg _) this
  exact hwReg.mul_smooth_bounded Metric.isOpen_ball hη
    (C₀ := 1) (C₁ := Cη) (by norm_num) hCη_nonneg hη_bound hη_grad_bound
noncomputable def moserRegTestCutoff
    (η u : E → ℝ) (ε N p : ℝ) : E → ℝ :=
  fun x => η x * (η x * moserRegTestPow ε N p (min (max (u x) 0) N))
noncomputable def moserRegTestCutoffWitness
    {u η : E → ℝ} {s ε N p Cη : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hε : 0 < ε) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη) :
    MemW1pWitness 2
      (moserRegTestCutoff η u ε N p)
      (Metric.ball (0 : E) s) := by
  let hwTest :
      MemW1pWitness 2
        (fun x => moserRegTestPow ε N p (min (max (u x) 0) N))
        (Metric.ball (0 : E) s) :=
    (MemW1pWitness.comp_smooth_bounded
      (d := d) Metric.isOpen_ball
      (moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1)
      (moserRegTestPow ε N p)
      (moserRegTestPow_contDiff (ε := ε) (N := N) (p := p) hε hN)
      (moserRegTestPow_eq_zero_of_nonpos (ε := ε) (N := N) (p := p) hε hN (le_rfl : (0 : ℝ) ≤ 0))
      (moserRegTestPow_deriv_bounded (ε := ε) (N := N) (p := p) hε hN))
  have hCη_nonneg : 0 ≤ Cη := by
    have := hη_grad_bound (0 : E)
    exact le_trans (norm_nonneg _) this
  let hwη :=
    hwTest.mul_smooth_bounded Metric.isOpen_ball hη
      (C₀ := 1) (C₁ := Cη) (by norm_num) hCη_nonneg hη_bound hη_grad_bound
  exact
    hwη.mul_smooth_bounded Metric.isOpen_ball hη
      (C₀ := 1) (C₁ := Cη) (by norm_num) hCη_nonneg hη_bound hη_grad_bound
end DeGiorgi


