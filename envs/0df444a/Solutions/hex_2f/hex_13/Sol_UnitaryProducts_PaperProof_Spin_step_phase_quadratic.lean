-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.step_phase_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:29:06.309138+00:00
-- url     : https://prove2.me/submissions/6f8dd67b-ea8b-4cf4-8b26-08fb2b0677c3

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_d6.hex_56.Thm_UnitaryProducts_PaperProof_Spin_phase_cos_ne_endpoints
public import Theorems.hex_8a.hex_2b.Thm_UnitaryProducts_PaperProof_Spin_stepPhase_zero
public import Theorems.hex_ed.hex_a8.Thm_UnitaryProducts_PaperProof_Spin_quadratic_remainder
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {ω : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π) :
    (fun ε : ℝ ↦ stepPhase ω ε - ω / 2) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
  obtain ⟨hneg, hpos⟩ := phase_cos_ne_endpoints hω hω2
  have harg : HasDerivAt (fun ε : ℝ ↦ Real.cos (ω / 2) * Real.cos ε) 0 0 := by
    simpa using (Real.hasDerivAt_cos (0 : ℝ)).const_mul (Real.cos (ω / 2))
  have hd : HasDerivAt (stepPhase ω) 0 0 :=
    (((Real.hasDerivAt_arccos hneg hpos).comp_of_eq 0 harg (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  have hout : ContDiffAt ℝ 2 Real.arccos (Real.cos (ω / 2) * Real.cos 0) := by
    simpa using Real.contDiffAt_arccos hneg hpos
  have hc : ContDiffAt ℝ 2 (stepPhase ω) 0 := hout.comp 0 (by fun_prop)
  simpa only [stepPhase_zero hω hω2] using quadratic_remainder hc hd.deriv
end UnitaryProducts.PaperProof.Spin
