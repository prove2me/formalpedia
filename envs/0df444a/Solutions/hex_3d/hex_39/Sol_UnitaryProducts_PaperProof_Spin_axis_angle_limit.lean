-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.axis_angle_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:25:01.828158+00:00
-- url     : https://prove2.me/submissions/0bb9cf83-3eaf-4967-bdf8-1c3dfd177531

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (θ : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (θ / (2 * n) - Real.arctan (θ / (π * n)))) atTop
      (𝓝 ((π - 2) * θ / (2 * π))) := by
  have hd := Real.hasDerivAt_arctan 0
  have hds := (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto
  rw [dslope_same, hd.deriv] at hds
  norm_num only [zero_pow (by decide : 2 ≠ 0), add_zero, div_one] at hds
  have hx : Tendsto (fun n : ℕ ↦ θ / (π * n)) atTop (𝓝 0) := by
    simpa only [div_div] using tendsto_const_div_atTop_nhds_zero_nat (θ / π)
  have hh := (hds.comp hx).const_mul (θ / π)
  simp only [mul_one] at hh
  have hscaled : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.arctan (θ / (π * n)))
      atTop (𝓝 (θ / π)) := by
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_def]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have he := sub_smul_dslope Real.arctan 0 (θ / (π * n))
    simp only [sub_zero, Real.arctan_zero, smul_eq_mul] at he
    rw [← he]
    field_simp
  have he : Tendsto (fun n : ℕ ↦ (n : ℝ) * (θ / (2 * n))) atTop (𝓝 (θ / 2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  convert he.sub hscaled using 1
  · funext n
    ring
  · congr 1
    field_simp
end UnitaryProducts.PaperProof.Spin
