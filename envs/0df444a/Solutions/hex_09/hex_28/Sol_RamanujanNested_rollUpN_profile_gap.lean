-- Prove2me | solution 1 for RamanujanNested.rollUpN_profile_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:55:09.903237+00:00
-- url     : https://prove2.me/submissions/d55b45dc-5cf8-4cef-be0d-7954e7d41fd0

module
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Definitions.hex_a9.hex_ff.Def_RamanujanNested_ProfileGap
public import Theorems.hex_f8.hex_be.Thm_RamanujanNested_rollUpN_succ


set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) :
    ∀ (d : ℕ) (a R : ℕ → ℝ), (∀ k, 1 ≤ R (k + 1)) →
      (∀ k, R (k + 1) ^ n = 1 + a (k + 1) * R (k + 2)) →
      1 ≤ rollUpN n a 1 d ∧ 0 ≤ R 1 - rollUpN n a 1 d ∧
        R 1 - rollUpN n a 1 d ≤ R 1 * ∏ j ∈ range d, (1 - 1 / R (j + 1)) := by
  intro d
  induction d with
  | zero =>
    intro a R hR ha
    have h1 : 1 ≤ R 1 := by simpa using hR 0
    have h0 : rollUpN n a 1 0 = 1 := rfl
    rw [h0]
    refine ⟨le_refl 1, ?_, ?_⟩
    · linarith
    · simp only [Finset.range_zero, Finset.prod_empty, mul_one]
      linarith
  | succ d ih =>
    intro a R hR ha
    have hx : 1 ≤ R 1 := by simpa using hR 0
    have hy : 1 ≤ R 2 := by simpa using hR 1
    have hrel : R 1 ^ n = 1 + a 1 * R 2 := by simpa using ha 0
    -- the shifted problem
    have hR' : ∀ k, 1 ≤ (fun j => R (j + 1)) (k + 1) := fun k => hR (k + 1)
    have ha' : ∀ k, (fun j => R (j + 1)) (k + 1) ^ n =
        1 + (fun j => a (j + 1)) (k + 1) * (fun j => R (j + 1)) (k + 2) := fun k => ha (k + 1)
    obtain ⟨hu1, hu0, hugap⟩ := ih (fun j => a (j + 1)) (fun j => R (j + 1)) hR' ha'
    set u := rollUpN n (fun j => a (j + 1)) 1 d with hu_def
    have hu1' : 1 ≤ u := hu1
    have huy : R 2 - u ≤ R 2 * ∏ j ∈ range d, (1 - 1 / R (j + 2)) := hugap
    have huy0 : 0 ≤ R 2 - u := hu0
    have hn0 : n ≠ 0 := by omega
    -- a 1 is nonnegative
    have hxn : 1 ≤ R 1 ^ n := one_le_pow₀ hx
    have ha1 : 0 ≤ a 1 := by
      by_contra hneg
      have hneg' : a 1 < 0 := not_le.mp hneg
      have : a 1 * R 2 < 0 := mul_neg_of_neg_of_pos hneg' (by linarith)
      linarith
    -- the truncation s
    have hsucc : rollUpN n a 1 (d + 1) = (1 + a 1 * u) ^ (1 / (n : ℝ)) := rollUpN_succ n a 1 d
    set s := rollUpN n a 1 (d + 1) with hs_def
    have hbase : 1 ≤ 1 + a 1 * u := by
      have : 0 ≤ a 1 * u := mul_nonneg ha1 (by linarith)
      linarith
    have hs1 : 1 ≤ s := by
      rw [hsucc]; exact Real.one_le_rpow hbase (by positivity)
    have hspow : s ^ n = 1 + a 1 * u := by
      rw [hsucc, one_div]
      exact Real.rpow_inv_natCast_pow (by linarith) hn0
    -- s ≤ R 1 and the key inequality
    have hdiff : R 1 ^ n - s ^ n = a 1 * (R 2 - u) := by
      rw [hrel, hspow]; ring
    have hdiff0 : 0 ≤ R 1 ^ n - s ^ n := by
      rw [hdiff]; exact mul_nonneg ha1 huy0
    have hsx : s ≤ R 1 := by
      by_contra hlt
      have hlt' : R 1 < s := not_le.mp hlt
      have := pow_lt_pow_left₀ hlt' (by linarith) hn0
      linarith
    -- geometric sums
    have hG := geom_sum₂_mul (R 1) s n
    have hH := geom_sum_mul (R 1) n
    set G := ∑ i ∈ range n, R 1 ^ i * s ^ (n - 1 - i) with hG_def
    set H := ∑ i ∈ range n, R 1 ^ i with hH_def
    have hHG : H ≤ G := by
      apply Finset.sum_le_sum
      intro i _
      have : 1 ≤ s ^ (n - 1 - i) := one_le_pow₀ hs1
      have hxi : 0 ≤ R 1 ^ i := by positivity
      exact le_mul_of_one_le_right hxi this
    have hHpos : 0 < H := by
      have : (∑ i ∈ range n, (1 : ℝ)) ≤ H := by
        apply Finset.sum_le_sum
        intro i _
        exact one_le_pow₀ hx
      simp at this
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    -- (R1 - s) * R2 ≤ (R1 - 1) * (R2 - u)
    have hkey : (R 1 - s) * R 2 ≤ (R 1 - 1) * (R 2 - u) := by
      have e1 : (R 1 - s) * G = a 1 * (R 2 - u) := by
        rw [← hdiff, ← hG]; ring
      have e2 : a 1 * R 2 = H * (R 1 - 1) := by
        rw [hH]; linarith [hrel]
      have hxs : 0 ≤ R 1 - s := by linarith
      have hy0 : 0 ≤ R 2 := by linarith
      have h3 : (R 1 - s) * R 2 * H ≤ (R 1 - s) * R 2 * G := by
        apply mul_le_mul_of_nonneg_left hHG (mul_nonneg hxs hy0)
      have h4 : (R 1 - s) * R 2 * G = H * (R 1 - 1) * (R 2 - u) := by
        calc (R 1 - s) * R 2 * G = ((R 1 - s) * G) * R 2 := by ring
          _ = a 1 * (R 2 - u) * R 2 := by rw [e1]
          _ = (a 1 * R 2) * (R 2 - u) := by ring
          _ = H * (R 1 - 1) * (R 2 - u) := by rw [e2]
      have h5 : (R 1 - s) * R 2 * H ≤ ((R 1 - 1) * (R 2 - u)) * H := by
        calc (R 1 - s) * R 2 * H ≤ (R 1 - s) * R 2 * G := h3
          _ = H * (R 1 - 1) * (R 2 - u) := h4
          _ = ((R 1 - 1) * (R 2 - u)) * H := by ring
      exact le_of_mul_le_mul_right h5 hHpos
    have hxs0 : 0 ≤ R 1 - s := by linarith
    -- combine with the induction hypothesis
    refine ⟨hs1, hxs0, ?_⟩
    have hy0 : 0 < R 2 := by linarith
    have hx1 : 0 ≤ R 1 - 1 := by linarith
    have hP : (R 1 - s) * R 2 ≤ (R 1 - 1) * (R 2 * ∏ j ∈ range d, (1 - 1 / R (j + 2))) := by
      calc (R 1 - s) * R 2 ≤ (R 1 - 1) * (R 2 - u) := hkey
        _ ≤ (R 1 - 1) * (R 2 * ∏ j ∈ range d, (1 - 1 / R (j + 2))) :=
          mul_le_mul_of_nonneg_left huy hx1
    have hP' : R 1 - s ≤ (R 1 - 1) * ∏ j ∈ range d, (1 - 1 / R (j + 2)) := by
      have : (R 1 - s) * R 2 ≤ ((R 1 - 1) * ∏ j ∈ range d, (1 - 1 / R (j + 2))) * R 2 := by
        calc (R 1 - s) * R 2 ≤ (R 1 - 1) * (R 2 * ∏ j ∈ range d, (1 - 1 / R (j + 2))) := hP
          _ = ((R 1 - 1) * ∏ j ∈ range d, (1 - 1 / R (j + 2))) * R 2 := by ring
      exact le_of_mul_le_mul_right this hy0
    have hprod : ∏ j ∈ range (d + 1), (1 - 1 / R (j + 1)) =
        (∏ j ∈ range d, (1 - 1 / R (j + 2))) * (1 - 1 / R 1) := by
      exact Finset.prod_range_succ' (fun j => 1 - 1 / R (j + 1)) d
    have hxpos : 0 < R 1 := by linarith
    have hxne : R 1 ≠ 0 := ne_of_gt hxpos
    have hxe : R 1 - 1 = R 1 * (1 - 1 / R 1) := by
      rw [mul_sub, mul_one, mul_one_div_cancel hxne]
    calc R 1 - s ≤ (R 1 - 1) * ∏ j ∈ range d, (1 - 1 / R (j + 2)) := hP'
      _ = R 1 * ∏ j ∈ range (d + 1), (1 - 1 / R (j + 1)) := by
        rw [hprod, hxe]; ring
end RamanujanNested
