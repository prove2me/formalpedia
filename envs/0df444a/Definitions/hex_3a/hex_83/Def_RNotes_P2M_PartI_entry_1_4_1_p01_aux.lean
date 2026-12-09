-- Prove2me | Definitions.hex_3a.hex_83.Def_RNotes_P2M_PartI_entry_1_4_1_p01_aux
-- name    : RNotes_P2M_PartI_entry_1_4_1_p01_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-08T23:49:00.463428+00:00
-- url     : https://prove2.me/theorems/3a83db11-72ac-505d-8e0f-87f33d8b32e4
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_4_1_p01_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_4_1_p01_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_4_1_p01_aux of the rnote repository at 91815bf1.

import Definitions.hex_1b.hex_0b.Def_RNotes_P2M_PartI_entry_1_4_1_aux
import Definitions.hex_4c.hex_2b.Def_RNotes_P2M_PartI_entry_1_4_1_sqrt_aux
import Definitions.hex_15.hex_98.Def_RNotes_P2M_PartI_entry_1_4_1_orbit
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

open Filter
open RNotes
open scoped Topology

/-!
# Convergence of the quadratic product and its reciprocal

The factor `1 + c*q^(n+1) + q^(2(n+1))` and its reciprocal are multipliable
on the open disk, for any coefficient `c`.
-/
namespace RamanujanLostNotebook.PartI

/-- Absolute summability of the deviations of the quadratic factors from one. -/
theorem quadratic_deviation_summable (q c : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖c * q ^ (n + 1) + q ^ (2 * (n + 1))‖) := by
  have hs : Summable (fun n : ℕ => ‖q‖ ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
  apply (hs.mul_left (‖c‖ + 1)).of_norm_bounded
  intro n
  have hp : ‖q‖ ^ (2 * (n + 1)) ≤ ‖q‖ ^ (n + 1) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  calc
    ‖‖c * q ^ (n + 1) + q ^ (2 * (n + 1))‖‖ =
        ‖c * q ^ (n + 1) + q ^ (2 * (n + 1))‖ := by simp
    _ ≤ ‖c * q ^ (n + 1)‖ + ‖q ^ (2 * (n + 1))‖ := norm_add_le _ _
    _ = ‖c‖ * ‖q‖ ^ (n + 1) + ‖q‖ ^ (2 * (n + 1)) := by
      rw [norm_mul, norm_pow, norm_pow]
    _ ≤ ‖c‖ * ‖q‖ ^ (n + 1) + ‖q‖ ^ (n + 1) := add_le_add_right hp _
    _ = (‖c‖ + 1) * ‖q‖ ^ (n + 1) := by ring

/-- The positive-exponent quadratic product converges on the open disk. -/
theorem quadratic_multipliable (q c : ℂ) (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ =>
      1 + c * q ^ (1 + 1 * n) + q ^ (2 * (1 + 1 * n))) := by
  have hs := quadratic_deviation_summable q c hq
  have hm := multipliable_one_add_of_summable hs
  apply hm.congr
  intro n
  have he : 1 + 1 * n = n + 1 := by omega
  rw [he]
  ring

/-- A crude quantitative bound for the reciprocal near one. -/
lemma norm_one_div_one_add_sub_one_le (w : ℂ) (hw : ‖w‖ ≤ 1/2) :
    ‖1 / (1 + w) - 1‖ ≤ 2 * ‖w‖ := by
  have h1w : (1:ℝ)/2 ≤ ‖1 + w‖ := by
    have h : (1:ℝ) ≤ ‖1 + w‖ + ‖w‖ := by
      have h2 := norm_sub_le (1 + w) w
      simpa using h2
    linarith
  have hne : 1 + w ≠ 0 := by
    intro h
    have h0 : ‖1+w‖ = 0 := by simp [h]
    linarith
  have hfac : 1 / (1 + w) - 1 = -(w / (1 + w)) := by
    field_simp [hne]
    ring
  rw [hfac, norm_neg, norm_div]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg w]

/-- The reciprocal of the quadratic product converges on the open disk. -/
theorem quadratic_recip_multipliable (q c : ℂ) (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ =>
      1 / (1 + c * q ^ (1 + 1 * n) + q ^ (2 * (1 + 1 * n))) ^ 1) := by
  let w : ℕ → ℂ := fun n => c * q ^ (n + 1) + q ^ (2 * (n + 1))
  have hw : Summable (fun n => ‖w n‖) := by
    dsimp only [w]
    exact quadratic_deviation_summable q c hq
  have hqpow : Tendsto (fun n : ℕ => q ^ (n+1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    have h2 : Tendsto (fun n : ℕ => q ^ n * q) atTop (𝓝 (0 * q)) :=
      h1.mul tendsto_const_nhds
    simpa [pow_succ] using h2
  have hq2pow : Tendsto (fun n : ℕ => q ^ (2*(n+1))) atTop (𝓝 0) := by
    have hq2 : ‖q ^ 2‖ < 1 := by
      rw [norm_pow]
      nlinarith [norm_nonneg q, hq]
    have h1 : Tendsto (fun n : ℕ => (q ^ 2) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq2
    have h2 : Tendsto (fun n : ℕ => (q ^ 2) ^ n * q ^ 2) atTop (𝓝 (0 * q ^ 2)) :=
      h1.mul tendsto_const_nhds
    simpa [pow_succ, pow_mul] using h2
  have hw0 : Tendsto (fun n : ℕ => w n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => c * q ^ (n+1)) atTop (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul hqpow
    have h3 := h1.add hq2pow
    simpa [w] using h3
  have hsmall : ∀ᶠ n : ℕ in atTop, ‖w n‖ ≤ 1/2 := by
    have hnorm : Tendsto (fun n : ℕ => ‖w n‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero] using
        continuous_norm.continuousAt.tendsto.comp hw0
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hnorm) (1/2) (by norm_num)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt : ‖w n‖ < 1/2 := by
      have hlt' := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt'
    exact le_of_lt hlt
  have hbound : ∀ᶠ n : ℕ in atTop, ‖‖1 / (1 + w n) ^ 1 - 1‖‖ ≤ 2 * ‖w n‖ := by
    filter_upwards [hsmall] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simpa using norm_one_div_one_add_sub_one_le (w n) hn
  have hsum : Summable (fun n => ‖1 / (1 + w n) ^ 1 - 1‖) :=
    (hw.mul_left 2).of_norm_bounded_eventually_nat hbound
  have hm : Multipliable (fun n => 1 + (1 / (1 + w n) ^ 1 - 1)) :=
    multipliable_one_add_of_summable hsum
  apply hm.congr
  intro n
  dsimp only [w]
  have he1 : 1 + 1 * n = n + 1 := by omega
  rw [he1]
  ring

end RamanujanLostNotebook.PartI


