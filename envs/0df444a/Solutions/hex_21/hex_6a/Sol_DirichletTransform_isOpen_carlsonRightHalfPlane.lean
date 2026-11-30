-- Prove2me | solution 1 for DirichletTransform.isOpen_carlsonRightHalfPlane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:47:48.33857+00:00
-- url     : https://prove2.me/submissions/40b7aa49-5644-4cc8-98bd-138d45a8375e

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
theorem _root_.solution : IsOpen carlsonRightHalfPlane := by
  exact isOpen_lt continuous_const Complex.continuous_re
end DirichletTransform
