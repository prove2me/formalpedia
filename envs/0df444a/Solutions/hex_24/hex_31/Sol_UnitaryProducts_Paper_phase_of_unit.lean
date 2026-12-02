-- Prove2me | solution 1 for UnitaryProducts.Paper.phase_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:27:36.495893+00:00
-- url     : https://prove2.me/submissions/fd91b9f0-4c8b-4e1f-ab96-82a993035b2f

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_47.hex_1f.Def_UnitaryProducts_Walks_TrackedBands
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {z : ℂ} (hz : ‖z‖ = 1) (a : ℝ) :
    ∃ θ ∈ Ico a (a+2 * π), z=Complex.exp (-I*(θ:ℂ)) := by
  have h1 : z=Complex.exp (-I*((-arg z:ℝ) : ℂ)) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [hz,Complex.ofReal_one,one_mul]
    congr 1; push_cast; ring
  refine ⟨toIcoMod two_pi_pos a (-arg z),toIcoMod_mem_Ico _ _ _,h1.trans ?_⟩
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-toIcoDiv two_pi_pos a (-arg z),?_⟩
  rw [toIcoMod,zsmul_eq_mul]
  push_cast
  ring
end UnitaryProducts.Paper
