-- Prove2me | solution 1 for Auto.aux_reduction_hzero_bump_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:49:23.953524+00:00
-- url     : https://prove2.me/submissions/e9aa6ce0-7341-43b6-8736-831f10cf43ac

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (N s : ℝ) :
    Continuous (fun x : ℝ => scaledBracketBumpReal N s x) := by
  unfold scaledBracketBumpReal
  have hbase : Continuous (fun x : ℝ => 1 + |s⁻¹ * x|) := by fun_prop
  apply continuous_const.mul
  rw [continuous_iff_continuousAt]
  intro x
  exact hbase.continuousAt.rpow_const (Or.inl (by positivity))
end Auto
