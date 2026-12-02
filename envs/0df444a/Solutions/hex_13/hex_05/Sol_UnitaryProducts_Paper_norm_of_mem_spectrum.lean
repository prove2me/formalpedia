-- Prove2me | solution 1 for UnitaryProducts.Paper.norm_of_mem_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:27:38.646701+00:00
-- url     : https://prove2.me/submissions/ccaf888e-4829-4891-ab6b-aa5fc3d75051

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
theorem _root_.solution {U : 𝕄} (hU : star U * U = 1) {z : ℂ}
    (hz : z ∈ spectrum ℂ U) : ‖z‖=1 :=
  mem_sphere_zero_iff_norm.mp (spectrum.subset_circle_of_unitary (𝕜 := ℂ)
    (Matrix.mem_unitaryGroup_iff'.mpr hU) hz)
end UnitaryProducts.Paper
