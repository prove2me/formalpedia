-- Prove2me | solution 1 for Auto.sorted_prefix_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:00:10.787401+00:00
-- url     : https://prove2.me/submissions/2f57cc56-634c-4df2-b2a1-f8266399fd65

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
public import Theorems.hex_5f.hex_59.Thm_Auto_decreasingSort_mono
public import Theorems.hex_65.hex_86.Thm_Auto_decreasingSort_bijective

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {J : ℕ} (d : Fin J → ℝ)
    (hd : ∀ j, 0 ≤ d j) (m : Fin J) :
    ((m.val + 1 : ℕ) : ℝ) * (d (decreasingSort d m)) ^ (2 : ℕ) ≤
      ∑ j ∈ sortedPrefix d m, (d j) ^ (2 : ℕ) := by
  calc
    ((m.val + 1 : ℕ) : ℝ) * (d (decreasingSort d m)) ^ (2 : ℕ) =
        ∑ i ∈ Finset.Iic m, (d (decreasingSort d m)) ^ (2 : ℕ) := by
      rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.Iic m, (d (decreasingSort d i)) ^ (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (sq_le_sq₀ (hd _) (hd _)).mpr
      exact decreasingSort_mono d (Finset.mem_Iic.mp hi)
    _ = ∑ j ∈ sortedPrefix d m, (d j) ^ (2 : ℕ) := by
      unfold sortedPrefix
      rw [Finset.sum_image]
      intro i hi j hj hij
      exact (decreasingSort_bijective d).1 hij
end Auto
