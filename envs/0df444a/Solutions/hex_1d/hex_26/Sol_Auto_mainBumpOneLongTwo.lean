-- Prove2me | solution 1 for Auto.mainBumpOneLongTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:06:10.585266+00:00
-- url     : https://prove2.me/submissions/22ae1ed3-ae80-4d3c-b9d4-339c20acd15e

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_14.hex_cb.Thm_Auto_aux_mainBumpOneLongTwo_extend_dyadic_chain
public import Theorems.hex_c6.hex_29.Thm_Auto_aux_mainBumpOneLongTwo_sum_range_two_mul
public import Theorems.hex_b5.hex_3a.Thm_Auto_aux_mainBumpOneLongTwo_sum_range_two_mul_add_one
public import Theorems.hex_11.hex_d3.Thm_Auto_aux_mainBumpOneLongTwo_nonWhitneySkip_prefix_le
public import Theorems.hex_68.hex_4e.Thm_Auto_aux_mainBumpOneLongTwo_pairEnergy_even
public import Theorems.hex_d5.hex_f0.Thm_Auto_aux_mainBumpOneLongTwo_pairEnergy_odd
public import Theorems.hex_56.hex_68.Thm_Auto_aux_mainBumpOneLongTwo_chain_pairEnergy_eq
public import Theorems.hex_d3.hex_a0.Thm_Auto_shift_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (f : ReductionNormalizedTuple n) (J : ℕ) (hJ : 0 < J)
    (k : aux_dyadicChain J) :
    ∑ j : Fin J,
      eLpNorm
        (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc)) (fun u ↦ phi0 u)
              (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.succ)) (fun u ↦ phi1 u)
              (fun i y ↦ f.1 i y) x)
        2 volume ^ 2 ≤
      ENNReal.ofReal (C_mainBumpOneLongTwo n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  classical
  obtain ⟨a, ha, hrestrict⟩ := aux_mainBumpOneLongTwo_extend_dyadic_chain J k
  have hleft :
      (∑ j : Fin J,
        eLpNorm
          (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
                (fun u ↦ phi0 u) (fun i y ↦ f.1 i y) x -
              twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.succ))
                (fun u ↦ phi1 u) (fun i y ↦ f.1 i y) x)
          2 volume ^ 2) =
        ∑ m ∈ Finset.range J, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a m := by
    calc
      (∑ j : Fin J,
        eLpNorm
          (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
                (fun u ↦ phi0 u) (fun i y ↦ f.1 i y) x -
              twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.succ))
                (fun u ↦ phi1 u) (fun i y ↦ f.1 i y) x)
          2 volume ^ 2) =
          ∑ j : Fin J, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a j := by
            apply Finset.sum_congr rfl
            intro j hj
            exact aux_mainBumpOneLongTwo_chain_pairEnergy_eq a J k hrestrict phi0 phi1 f j
      _ = ∑ m ∈ Finset.range J, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a m := by
            rw [← Fin.sum_univ_eq_sum_range (aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a) J]
  rw [hleft]
  rcases Nat.even_or_odd' J with ⟨K, rfl | rfl⟩
  · rw [aux_mainBumpOneLongTwo_sum_range_two_mul]
    have hevenEq :
        (∑ r ∈ Finset.range K, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r)) =
          ∑ r : Fin K,
            eLpNorm
              (fun x ↦ twistedAverageAtScale (a (2 * (r : ℤ))) (fun u ↦ phi0 u)
                    (fun i y ↦ f.1 i y) x -
                  twistedAverageAtScale (a (2 * (r : ℤ) + 1)) (fun u ↦ phi1 u)
                    (fun i y ↦ f.1 i y) x)
              2 volume ^ 2 := by
      calc
        (∑ r ∈ Finset.range K, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r)) =
            ∑ r : Fin K, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r) := by
              rw [← Fin.sum_univ_eq_sum_range
                (fun r => aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r)) K]
        _ = _ := by
              apply Finset.sum_congr rfl
              intro r hr
              exact aux_mainBumpOneLongTwo_pairEnergy_even phi0 phi1 f a r
    have heven :
        (∑ r ∈ Finset.range K, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r)) ≤
          ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) *
            ENNReal.ofReal (((2 * K : ℕ) : ℝ) ^ variationExponent n) := by
      rw [hevenEq]
      exact aux_mainBumpOneLongTwo_nonWhitneySkip_prefix_le hn a ha phi0 phi1 hpair f K
        (2 * K) (by omega)
    let b : ℤ → ℝ := fun z => a (z + 1)
    have hb : SpacedSequence b := by
      dsimp [b]
      exact shift_mem_A ha 1
    have hoddEq :
        (∑ r ∈ Finset.range K, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r + 1)) =
          ∑ r : Fin K,
            eLpNorm
              (fun x ↦ twistedAverageAtScale (b (2 * (r : ℤ))) (fun u ↦ phi0 u)
                    (fun i y ↦ f.1 i y) x -
                  twistedAverageAtScale (b (2 * (r : ℤ) + 1)) (fun u ↦ phi1 u)
                    (fun i y ↦ f.1 i y) x)
              2 volume ^ 2 := by
      calc
        (∑ r ∈ Finset.range K, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r + 1)) =
            ∑ r : Fin K, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r + 1) := by
              rw [← Fin.sum_univ_eq_sum_range
                (fun r => aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r + 1)) K]
        _ = _ := by
              apply Finset.sum_congr rfl
              intro r hr
              exact aux_mainBumpOneLongTwo_pairEnergy_odd phi0 phi1 f a r
    have hodd :
        (∑ r ∈ Finset.range K, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r + 1)) ≤
          ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) *
            ENNReal.ofReal (((2 * K : ℕ) : ℝ) ^ variationExponent n) := by
      rw [hoddEq]
      exact aux_mainBumpOneLongTwo_nonWhitneySkip_prefix_le hn b hb phi0 phi1 hpair f K
        (2 * K) (by omega)
    calc
      (∑ r ∈ Finset.range K, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r)) +
          ∑ r ∈ Finset.range K, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r + 1) ≤
          (ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) *
            ENNReal.ofReal (((2 * K : ℕ) : ℝ) ^ variationExponent n)) +
          (ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) *
            ENNReal.ofReal (((2 * K : ℕ) : ℝ) ^ variationExponent n)) := add_le_add heven hodd
      _ = ENNReal.ofReal (C_mainBumpOneLongTwo n) *
          ENNReal.ofReal (((2 * K : ℕ) : ℝ) ^ variationExponent n) := by
            rw [C_mainBumpOneLongTwo, ENNReal.ofReal_mul (by norm_num)]
            norm_num
            ring
  · rw [aux_mainBumpOneLongTwo_sum_range_two_mul_add_one]
    have hevenEq :
        (∑ r ∈ Finset.range (K + 1), aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r)) =
          ∑ r : Fin (K + 1),
            eLpNorm
              (fun x ↦ twistedAverageAtScale (a (2 * (r : ℤ))) (fun u ↦ phi0 u)
                    (fun i y ↦ f.1 i y) x -
                  twistedAverageAtScale (a (2 * (r : ℤ) + 1)) (fun u ↦ phi1 u)
                    (fun i y ↦ f.1 i y) x)
              2 volume ^ 2 := by
      calc
        (∑ r ∈ Finset.range (K + 1), aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r)) =
            ∑ r : Fin (K + 1), aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r) := by
              rw [← Fin.sum_univ_eq_sum_range
                (fun r => aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r)) (K + 1)]
        _ = _ := by
              apply Finset.sum_congr rfl
              intro r hr
              exact aux_mainBumpOneLongTwo_pairEnergy_even phi0 phi1 f a r
    have heven :
        (∑ r ∈ Finset.range (K + 1),
          aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r)) ≤
          ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) *
            ENNReal.ofReal (((2 * K + 1 : ℕ) : ℝ) ^ variationExponent n) := by
      rw [hevenEq]
      exact aux_mainBumpOneLongTwo_nonWhitneySkip_prefix_le hn a ha phi0 phi1 hpair f (K + 1)
        (2 * K + 1) (by omega)
    let b : ℤ → ℝ := fun z => a (z + 1)
    have hb : SpacedSequence b := by
      dsimp [b]
      exact shift_mem_A ha 1
    have hoddEq :
        (∑ r ∈ Finset.range K, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r + 1)) =
          ∑ r : Fin K,
            eLpNorm
              (fun x ↦ twistedAverageAtScale (b (2 * (r : ℤ))) (fun u ↦ phi0 u)
                    (fun i y ↦ f.1 i y) x -
                  twistedAverageAtScale (b (2 * (r : ℤ) + 1)) (fun u ↦ phi1 u)
                    (fun i y ↦ f.1 i y) x)
              2 volume ^ 2 := by
      calc
        (∑ r ∈ Finset.range K, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r + 1)) =
            ∑ r : Fin K, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r + 1) := by
              rw [← Fin.sum_univ_eq_sum_range
                (fun r => aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r + 1)) K]
        _ = _ := by
              apply Finset.sum_congr rfl
              intro r hr
              exact aux_mainBumpOneLongTwo_pairEnergy_odd phi0 phi1 f a r
    have hodd :
        (∑ r ∈ Finset.range K, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r + 1)) ≤
          ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) *
            ENNReal.ofReal (((2 * K + 1 : ℕ) : ℝ) ^ variationExponent n) := by
      rw [hoddEq]
      exact aux_mainBumpOneLongTwo_nonWhitneySkip_prefix_le hn b hb phi0 phi1 hpair f K
        (2 * K + 1) (by omega)
    calc
      (∑ r ∈ Finset.range (K + 1), aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r)) +
          ∑ r ∈ Finset.range K, aux_mainBumpOneLongTwo_pairEnergy phi0 phi1 f a (2 * r + 1) ≤
          (ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) *
            ENNReal.ofReal (((2 * K + 1 : ℕ) : ℝ) ^ variationExponent n)) +
          (ENNReal.ofReal (C_inductPositiveTermsReductionNonWhitneySkip n) *
            ENNReal.ofReal (((2 * K + 1 : ℕ) : ℝ) ^ variationExponent n)) :=
              add_le_add heven hodd
      _ = ENNReal.ofReal (C_mainBumpOneLongTwo n) *
          ENNReal.ofReal (((2 * K + 1 : ℕ) : ℝ) ^ variationExponent n) := by
            rw [C_mainBumpOneLongTwo, ENNReal.ofReal_mul (by norm_num)]
            norm_num
            ring
end Auto
