-- Prove2me | solution 1 for UnitaryProducts.Paper.frameBound_eq_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:30:22.506166+00:00
-- url     : https://prove2.me/submissions/6a426a10-13ce-410c-8228-7c3423e4d9dd

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5c.hex_91.Def_UnitaryProducts_Walks_SharpComparison
public import Theorems.hex_3b.hex_f5.Thm_UnitaryProducts_Corrector_frameBound_eq_closedForm


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts
namespace UnitaryProducts.Paper
theorem _root_.solution {x : ℝ} (hx0 : 0 < x) (hx : x < 2 * π) :
    frameBound x = (1-(x/2)*Real.cot (x/2))/x^2 :=
  Corrector.frameBound_eq_closedForm hx0 hx
end UnitaryProducts.Paper
