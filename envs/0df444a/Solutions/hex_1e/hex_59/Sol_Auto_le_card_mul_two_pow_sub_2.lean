-- Prove2me | solution 2 for Auto.le_card_mul_two_pow_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:07:41.247604+00:00
-- url     : https://prove2.me/submissions/9e16f4ae-7192-4271-9360-2bea90a84a1f

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_5a.hex_13.Thm_Auto_le_mul_two_pow_sub

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    m ≤ k * 2 ^ (m - k) := by
  calc
    m = k + (m - k) := (Nat.add_sub_of_le hkm).symm
    _ ≤ k * 2 ^ (m - k) := le_mul_two_pow_sub k (m - k) hk
end Auto
