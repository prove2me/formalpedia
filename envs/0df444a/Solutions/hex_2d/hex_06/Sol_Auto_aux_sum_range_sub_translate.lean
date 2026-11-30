-- Prove2me | solution 1 for Auto.aux_sum_range_sub_translate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:46:04.270731+00:00
-- url     : https://prove2.me/submissions/e1bb98c4-5906-4bf7-9e57-3a114b9d9ba2

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {A : Type*} [AddCommGroup A]
    (f : ℤ → A) (a : ℤ) (N : ℕ) :
    (∑ r ∈ Finset.range N, (f (a + r) - f (a + r + 1))) =
      f a - f (a + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    abel_nf
end Auto
