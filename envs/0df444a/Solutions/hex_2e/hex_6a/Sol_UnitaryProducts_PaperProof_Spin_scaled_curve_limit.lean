-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.scaled_curve_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:28:26.734736+00:00
-- url     : https://prove2.me/submissions/f5c79a15-9fc9-4dbe-a062-fddc4b013e09

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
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
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (hd : HasDerivAt f v 0) (θ : ℝ) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) • (f (θ / T) - f 0)) atTop (𝓝 (θ • v)) := by
  have hds := (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto
  rw [dslope_same, hd.deriv] at hds
  have hh := (hds.comp (tendsto_const_div_atTop_nhds_zero_nat θ)).const_smul θ
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with T hT
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
  dsimp only [Function.comp_def]
  have he := sub_smul_dslope f 0 (θ / T)
  simp only [sub_zero] at he
  rw [← he, smul_smul]
  congr 1
  field_simp
end UnitaryProducts.PaperProof.Spin
