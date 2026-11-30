-- Prove2me | solution 1 for Auto.aux_prism_weight_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:07:56.503758+00:00
-- url     : https://prove2.me/submissions/a67e2c92-4111-41e4-8a4f-d1db90925efb

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (m : ℕ) :
    (∑ i : Fin (m + 1),
      (if i.1 < m then ((2 : ℝ) ^ (i.1 + 1))⁻¹ else ((2 : ℝ) ^ m)⁻¹)) = 1 := by
  classical
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, zero_add, pow_one]
      have htail (i : Fin (m + 1)) :
          (if (Fin.succ i).1 < m + 1 then
              ((2 : ℝ) ^ ((Fin.succ i).1 + 1))⁻¹ else ((2 : ℝ) ^ (m + 1))⁻¹) =
            (2 : ℝ)⁻¹ *
              (if i.1 < m then ((2 : ℝ) ^ (i.1 + 1))⁻¹ else ((2 : ℝ) ^ m)⁻¹) := by
        simp only [Fin.val_succ]
        by_cases hi : i.1 < m
        · rw [if_pos (by omega), if_pos hi]
          rw [show i.1 + 1 + 1 = (i.1 + 1) + 1 by omega, pow_succ, mul_inv_rev]
        · rw [if_neg (by omega), if_neg hi, pow_succ, mul_inv_rev]
      calc
        (2 : ℝ)⁻¹ +
            ∑ i : Fin (m + 1),
              (if (Fin.succ i).1 < m + 1 then
                  ((2 : ℝ) ^ ((Fin.succ i).1 + 1))⁻¹ else
                    ((2 : ℝ) ^ (m + 1))⁻¹) =
            (2 : ℝ)⁻¹ +
              ∑ i : Fin (m + 1), (2 : ℝ)⁻¹ *
                (if i.1 < m then ((2 : ℝ) ^ (i.1 + 1))⁻¹ else ((2 : ℝ) ^ m)⁻¹) := by
              congr 2
              funext i
              exact htail i
        _ = (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ *
              ∑ i : Fin (m + 1),
                (if i.1 < m then ((2 : ℝ) ^ (i.1 + 1))⁻¹ else ((2 : ℝ) ^ m)⁻¹) := by
              rw [Finset.mul_sum]
        _ = 1 := by rw [ih]; norm_num
end Auto
