-- Prove2me | solution 2 for Auto.finite_rpow_norm_le_sqroot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:01:56.581058+00:00
-- url     : https://prove2.me/submissions/387fffa5-e9bf-4062-abc3-aa3919676e8a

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
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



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
    (hd : ∀ i, 0 ≤ d i) {r : ℝ} (hr : 2 ≤ r) :
    (∑ i, d i ^ r) ^ (1 / r) ≤
      (∑ i, d i ^ (2 : ℕ)) ^ (1 / (2 : ℝ)) := by
  let S : ℝ := ∑ i, d i ^ (2 : ℕ)
  let p : ℝ := r / 2
  have hrpos : 0 < r := by linarith
  have hp : 1 ≤ p := by
    dsimp [p]
    linarith
  have hpminus : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hS : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hy (i : Fin J) : 0 ≤ d i ^ (2 : ℕ) := sq_nonneg _
  have hyS (i : Fin J) : d i ^ (2 : ℕ) ≤ S := by
    dsimp [S]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hpow (i : Fin J) : d i ^ r = (d i ^ (2 : ℕ)) ^ p := by
    calc
      d i ^ r = d i ^ ((2 : ℝ) * p) := by
        congr 1
        dsimp [p]
        ring
      _ = (d i ^ (2 : ℝ)) ^ p := Real.rpow_mul (hd i) _ _
      _ = (d i ^ (2 : ℕ)) ^ p :=
        congrArg (fun z : ℝ ↦ z ^ p) (Real.rpow_natCast (d i) 2)
  have hterm (i : Fin J) :
      (d i ^ (2 : ℕ)) ^ p ≤ d i ^ (2 : ℕ) * S ^ (p - 1) := by
    calc
      (d i ^ (2 : ℕ)) ^ p = (d i ^ (2 : ℕ)) ^ (1 + (p - 1)) := by
        congr 1
        ring
      _ = (d i ^ (2 : ℕ)) ^ (1 : ℝ) * (d i ^ (2 : ℕ)) ^ (p - 1) :=
        Real.rpow_add_of_nonneg (hy i) zero_le_one hpminus
      _ ≤ (d i ^ (2 : ℕ)) ^ (1 : ℝ) * S ^ (p - 1) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hy i) (hyS i) hpminus) (hy i)
      _ = d i ^ (2 : ℕ) * S ^ (p - 1) := by rw [Real.rpow_one]
  have hsum : (∑ i, d i ^ r) ≤ S ^ p := by
    calc
      (∑ i, d i ^ r) = ∑ i, (d i ^ (2 : ℕ)) ^ p := by
        apply Finset.sum_congr rfl
        intro i _
        exact hpow i
      _ ≤ ∑ i, d i ^ (2 : ℕ) * S ^ (p - 1) := by
        exact Finset.sum_le_sum fun i _ ↦ hterm i
      _ = S * S ^ (p - 1) := by
        rw [Finset.sum_mul]
      _ = S ^ p := by
        calc
          S * S ^ (p - 1) = S ^ (1 : ℝ) * S ^ (p - 1) := by rw [Real.rpow_one]
          _ = S ^ (1 + (p - 1)) :=
            (Real.rpow_add_of_nonneg hS zero_le_one hpminus).symm
          _ = S ^ p := by
            congr 1
            ring
  have hsum_nonneg : 0 ≤ ∑ i, d i ^ r :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hd i) _
  calc
    (∑ i, d i ^ r) ^ (1 / r) ≤ (S ^ p) ^ (1 / r) :=
      Real.rpow_le_rpow hsum_nonneg hsum (by positivity)
    _ = S ^ (1 / (2 : ℝ)) := by
      rw [← Real.rpow_mul hS]
      congr 1
      dsimp [p]
      field_simp
end Auto
