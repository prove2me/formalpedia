-- Prove2me | solution 1 for Auto.aux_abs_mToK_le_mToK_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:54:03.924022+00:00
-- url     : https://prove2.me/submissions/2b9d241d-7b9f-4cc8-8be1-e809c5b419c7

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) (M : MKernel k)
    (z : RealVector k × ℝ) :
    |mToK k hk M z| ≤ mToK k hk (fun y => |M y|) z := by
  unfold mToK
  simpa using
    (abs_integral_le_integral_abs
      (f := fun p : RealVector (k - 1) => M (mToKPoint k hk z p)))
end Auto
