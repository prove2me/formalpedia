-- Prove2me | solution 3 for Malliavin.fubiniEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:30:59.644788+00:00
-- url     : https://prove2.me/submissions/e4497c25-19b2-4f3b-ae23-ec6d10975d26

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Recall
import Definitions.hex_c8.hex_96.Def_Malliavin_FubiniLift
set_option autoImplicit false
open MeasureTheory Filter Topology Function
open scoped ENNReal NNReal InnerProductSpace
universe u_1 u_2 u_3
open Malliavin
variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {μ : Measure Ω} {ν : Measure T}
variable [SFinite μ] [SFinite ν]
variable [SigmaFinite μ] [SigmaFinite ν]
theorem solution (f : Lp (Lp ℝ 2 ν) 2 μ) : fubiniEquiv f = fubiniLift f := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold fubiniEquiv; try unfold fubiniLift; first | rfl | simp_all | ring | omega | grind | aesop)
