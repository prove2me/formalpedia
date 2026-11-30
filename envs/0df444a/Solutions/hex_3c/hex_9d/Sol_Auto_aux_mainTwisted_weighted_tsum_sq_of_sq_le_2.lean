-- Prove2me | solution 2 for Auto.aux_mainTwisted_weighted_tsum_sq_of_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:54:47.657783+00:00
-- url     : https://prove2.me/submissions/bf5b6875-8386-4c65-9a05-6defd66cdca8

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Real
namespace Auto
theorem _root_.solution {J : ℕ}
    (a : ℕ → Fin J → ℝ≥0∞) (u : ℕ → ℝ≥0∞) (e : ℕ → Fin J → ℝ≥0∞)
    (h : ∀ q j, (a q j) ^ 2 ≤ u q * e q j) :
    ∑ j, (∑' q, a q j) ^ 2 ≤
      (∑' q, u q) * ∑' q, ∑ j, e q j := by
  have hroot : ∀ q j, a q j ≤ (u q) ^ (1 / (2 : ℝ)) * (e q j) ^ (1 / (2 : ℝ)) := by
    intro q j
    calc
      a q j = ((a q j) ^ 2) ^ (1 / (2 : ℝ)) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      _ ≤ (u q * e q j) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow (h q j) (by positivity)
      _ = (u q) ^ (1 / (2 : ℝ)) * (e q j) ^ (1 / (2 : ℝ)) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  have hsquare : ∀ j : Fin J,
      (∑' q, a q j) ^ 2 ≤ (∑' q, u q) * ∑' q, e q j := by
    intro j
    have htsum : ∑' q, a q j ≤
        (∑' q, ((u q) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∑' q, ((e q j) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      apply ENNReal.tsum_le_of_sum_range_le
      intro N
      calc
        ∑ q ∈ Finset.range N, a q j ≤
            ∑ q ∈ Finset.range N, (u q) ^ (1 / (2 : ℝ)) *
              (e q j) ^ (1 / (2 : ℝ)) :=
          Finset.sum_le_sum fun q _ => hroot q j
        _ ≤ (∑ q ∈ Finset.range N, ((u q) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^
              (1 / (2 : ℝ)) *
            (∑ q ∈ Finset.range N, ((e q j) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^
              (1 / (2 : ℝ)) :=
          ENNReal.inner_le_Lp_mul_Lq (Finset.range N)
            (fun q => (u q) ^ (1 / (2 : ℝ)))
            (fun q => (e q j) ^ (1 / (2 : ℝ))) Real.HolderConjugate.two_two
        _ ≤ (∑' q, ((u q) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∑' q, ((e q j) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          gcongr <;> exact ENNReal.sum_le_tsum _
    calc
      (∑' q, a q j) ^ 2 ≤
          ((∑' q, ((u q) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∑' q, ((e q j) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left' htsum 2
      _ = (∑' q, u q) * ∑' q, e q j := by
        simp only [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
  calc
    ∑ j, (∑' q, a q j) ^ 2 ≤
        ∑ j, (∑' q, u q) * ∑' q, e q j :=
      Finset.sum_le_sum fun j _ => hsquare j
    _ = (∑' q, u q) * ∑ j, ∑' q, e q j := by rw [Finset.mul_sum]
    _ = (∑' q, u q) * ∑' q, ∑ j, e q j := by
      congr 1
      rw [← tsum_fintype (L := .unconditional _) (fun j : Fin J => ∑' q, e q j)]
      rw [← ENNReal.tsum_comm]
      apply tsum_congr
      intro q
      exact tsum_fintype (L := .unconditional _) _
end Auto
