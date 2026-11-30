-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.defect_of_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:24:22.480133+00:00
-- url     : https://prove2.me/submissions/9e5c15e5-64a6-4e47-8be6-06719b1efdac

import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
import Theorems.hex_f6.hex_8f.Thm_ReciprocityTheory_GeometryOfNumbersTheory_isLittleO_pow_mul_log
import Theorems.hex_d4.hex_4d.Thm_ReciprocityTheory_GeometryOfNumbersTheory_isLittleO_shift_pow_mul_log
import Theorems.hex_ab.hex_9f.Thm_ReciprocityTheory_GeometryOfNumbersTheory_powLog_mono
import Theorems.hex_15.hex_af.Thm_ReciprocityTheory_GeometryOfNumbersTheory_powLog_nonneg
import Theorems.hex_10.hex_a5.Thm_ReciprocityTheory_GeometryOfNumbersTheory_chiP_add_sub_le
import Theorems.hex_13.hex_0b.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_chiP_succ_sub_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open Filter Topology Asymptotics
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (D k : ℕ) (δ hh C : ℝ) (hδ : 0 ≤ δ) (chi : ℕ → ℝ)
    (hlo : ∀ n : ℕ, k + 1 ≤ n → δ * chiP D (n - k) - C * (n : ℝ) ^ D * Real.log (n + 1) ≤ chi n)
    (hhi : ∀ n : ℕ, 1 ≤ n → chi n ≤ δ * chiP D (n + k) + C * (n : ℝ) ^ D * Real.log (n + 1)) :
    (fun n => hsDefect D chi (δ * hh) n - δ * hsDefect D (chiP D) hh n) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (D + 1) := by
  obtain ⟨C', hC'⟩ := exists_chiP_succ_sub_le D
  set T : ℕ → ℝ := fun n =>
    ∑ j ∈ Finset.range k, |C'| * (((n + j : ℕ) : ℝ) ^ D * Real.log (((n + j : ℕ) : ℝ) + 1))
    with hT_def
  have hT : T =o[atTop] fun n : ℕ => (n : ℝ) ^ (D + 1) := by
    have := IsLittleO.fun_sum (s := Finset.range k)
      (A := fun j n => |C'| * (((n + j : ℕ) : ℝ) ^ D * Real.log (((n + j : ℕ) : ℝ) + 1)))
      (fun j _ => (isLittleO_shift_pow_mul_log D j).const_mul_left |C'|)
    exact this
  have hW : (fun n : ℕ => δ * T n + |C| * ((n : ℝ) ^ D * Real.log ((n : ℝ) + 1))) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (D + 1) :=
    (hT.const_mul_left δ).add ((isLittleO_pow_mul_log D).const_mul_left |C|)
  refine IsBigO.trans_isLittleO ?_ hW
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hX0 := powLog_nonneg D n
  have hCX : C * (n : ℝ) ^ D * Real.log (n + 1) ≤ |C| * ((n : ℝ) ^ D * Real.log ((n : ℝ) + 1)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) hX0
  have hCX' : -(|C| * ((n : ℝ) ^ D * Real.log ((n : ℝ) + 1))) ≤ C * (n : ℝ) ^ D * Real.log (n + 1) := by
    rw [mul_assoc, neg_mul_eq_neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_abs_le C) hX0
  have hT0 : 0 ≤ T n := Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (powLog_nonneg D (n + j))

  have hup := hhi n (by omega)
  have hd1 := chiP_add_sub_le D C' hC' k n (by omega)
  have hd1' := mul_le_mul_of_nonneg_left hd1 hδ
  rw [mul_sub] at hd1'

  have hlow := hlo n hn
  have hm : n - k + k = n := by omega
  have hd2 := chiP_add_sub_le D C' hC' k (n - k) (by omega)
  rw [hm] at hd2
  have hTm : T (n - k) ≤ T n := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact powLog_mono D (by omega)
  have hd2' := mul_le_mul_of_nonneg_left (hd2.trans hTm) hδ
  rw [mul_sub] at hd2'
  have hTn : T n = ∑ j ∈ Finset.range k,
      |C'| * (((n + j : ℕ) : ℝ) ^ D * Real.log (((n + j : ℕ) : ℝ) + 1)) := rfl
  rw [← hTn] at hd1'
  have hW0 : 0 ≤ δ * T n + |C| * ((n : ℝ) ^ D * Real.log ((n : ℝ) + 1)) :=
    add_nonneg (mul_nonneg hδ hT0) (mul_nonneg (abs_nonneg _) hX0)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hW0, one_mul, abs_le]
  have he : hsDefect D chi (δ * hh) n - δ * hsDefect D (chiP D) hh n = chi n - δ * chiP D n := by
    simp only [hsDefect]; ring
  rw [he]
  constructor <;> linarith
end ReciprocityTheory.GeometryOfNumbersTheory
