-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.step_phase_axis_eventually
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:01.796951+00:00
-- url     : https://prove2.me/submissions/3a8cdbfc-613f-47f8-9ed0-2bbd24a4e91d

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_5e.hex_43.Thm_UnitaryProducts_PaperProof_Spin_step_phase_axis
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
theorem _root_.solution {ω : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π) (θ : ℝ) :
    ∀ᶠ T : ℕ in atTop, step ω (θ / (2 * T)) =
      evol (angleAxis (stepAngle ω (θ / (2 * T)))) (stepPhase ω (θ / (2 * T))) := by
  have he : Tendsto (fun T : ℕ ↦ θ / (2 * T)) atTop (𝓝 0) := by
    simpa only [div_div] using tendsto_const_div_atTop_nhds_zero_nat (θ / 2)
  have hc : Tendsto (fun T : ℕ ↦ Real.cos (θ / (2 * T))) atTop (𝓝 1) := by
    simpa only [Real.cos_zero, Function.comp_def] using
      Real.continuous_cos.continuousAt.tendsto.comp he
  filter_upwards [(tendsto_order.1 hc).1 0 zero_lt_one] with T hT
  exact step_phase_axis hω hω2 hT
end UnitaryProducts.PaperProof.Spin
