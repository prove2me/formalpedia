-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameBound_eq_closedForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:11:11.309673+00:00
-- url     : https://prove2.me/submissions/59875bb2-a80e-4461-ae98-06edf129a61e

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Theorems.hex_3f.hex_b0.Thm_UnitaryProducts_Corrector_frameCoeff_series_eq_cot


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx0 : 0 < x) (hx : x < 2 * π) :
    frameBound x = (1 - (x / 2) * Real.cot (x / 2)) / x ^ 2 :=
  frameCoeff_series_eq_cot hx0.ne' ((abs_of_pos hx0).trans_lt hx)
end UnitaryProducts.Corrector
