-- Prove2me | solution 2 for Auto.Kern_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:47.752426+00:00
-- url     : https://prove2.me/submissions/02b447fa-ea2e-4650-be12-65a75efe1cf6

module
public import Mathlib
public import Definitions.hex_68.hex_93.Def_Triangular_Defs
public import Definitions.hex_f5.hex_87.Def_Triangular_Auto_TriangularHT
set_option autoImplicit true
@[expose] public section
public section
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology Real
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology Real
public section
open scoped ENNReal NNReal
open MeasureTheory Filter Topology Real
open Auto
noncomputable section
theorem solution (m : ℕ) (a b t : ℝ) : Kern m a b t = ∫ s in a..b, kernIntegrand m s t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
