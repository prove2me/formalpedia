-- Prove2me | solution 1 for UnitaryProducts.Prose.hasDerivAt_log_denominator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:35:58.958411+00:00
-- url     : https://prove2.me/submissions/7cef55a5-0fe7-4ef0-b2ea-5c4eb2440fe3

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks

set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {V : ℝ → A} {D : A} {s u : ℝ} (hV : HasDerivAt V D s) :
    HasDerivAt (fun r ↦ 1 + u • (V r - 1)) (u • D) s :=
  ((hV.sub_const 1).const_smul u).const_add 1
end UnitaryProducts.Prose
