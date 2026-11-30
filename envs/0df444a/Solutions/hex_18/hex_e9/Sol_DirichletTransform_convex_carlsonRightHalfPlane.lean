-- Prove2me | solution 1 for DirichletTransform.convex_carlsonRightHalfPlane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:46:56.19446+00:00
-- url     : https://prove2.me/submissions/806a106a-34a5-49d5-b3ae-ddaf18dc4697

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution : Convex ℝ carlsonRightHalfPlane := by
  exact convex_halfSpace_re_gt 0
end DirichletTransform
