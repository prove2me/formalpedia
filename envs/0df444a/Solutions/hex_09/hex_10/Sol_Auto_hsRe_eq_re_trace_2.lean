-- Prove2me | solution 2 for Auto.hsRe_eq_re_trace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:42.855275+00:00
-- url     : https://prove2.me/submissions/a94de12d-4ab9-4064-8570-b1f3f1a33b90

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
open Auto
noncomputable section
attribute [local instance] Auto._p2m_local_instance_5846efa9ac_1611
attribute [local instance] Auto._p2m_local_instance_5846efa9ac_1612
variable {n : Type*} [Fintype n] [DecidableEq n] {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
omit [DecidableEq n]
theorem solution (X Y : Matrix n n ℂ) : hsRe X Y = ((Xᴴ * Y).trace).re := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
