-- Prove2me | solution 1 for Helfgott.prop_13_1_2_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-05T10:07:52.073256+00:00
-- url     : https://prove2.me/submissions/7f9319bf-0a34-47f4-ad19-769ffb3a7d47

import Theorems.hex_9e.hex_2c.Thm_Helfgott_abel_le_book
import Theorems.hex_59.hex_90.Thm_Helfgott_layer_le_book
import Mathlib
open MeasureTheory Set Finset
open scoped BigOperators

/-
Direct port of `prop_13_1_2` from calr3/ternary-goldbach MinorArcs/Prop1312.lean,
using the platform-proved `Helfgott.layer_le_book` and `Helfgott.abel_le_book`.
-/

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {u v : Ω → ℝ} (hu : Integrable u μ) (huv : Integrable (fun ω => u ω * v ω) μ)
    (hu0 : ∀ ω, 0 ≤ u ω) {M : ℕ → Set Ω} (hM : ∀ n, MeasurableSet (M n))
    (hmono : Monotone M)
    {g H : ℕ → ℝ} {r₀ r₁ : ℕ} (h01 : r₀ ≤ r₁)
    (hg : ∀ n, r₀ ≤ n → n < r₁ → g (n + 1) ≤ g n) (hg0 : 0 ≤ g r₁)
    (hv : ∀ n, r₀ ≤ n → n ≤ r₁ → ∀ ω ∉ M n, v ω ≤ g n)
    (hH : ∀ n, r₀ ≤ n → n < r₁ → ∫ ω in M (n + 1), u ω ∂μ ≤ H n)
    (hH1 : ∫ ω, u ω ∂μ ≤ H r₁) :
    ∫ ω in (M r₀)ᶜ, u ω * v ω ∂μ ≤
      g r₀ * (H r₀ - ∫ ω in M r₀, u ω ∂μ) +
        ∑ n ∈ Finset.Ioc r₀ r₁, g n * (H n - H (n - 1)) := by
  set I : ℕ → ℝ := fun n => ∫ ω in M n, u ω ∂μ with hI
  have hlast : ∫ ω in (M r₁)ᶜ, u ω * v ω ∂μ ≤ g r₁ * ((∫ ω, u ω ∂μ) - I r₁) := by
    have h1 : ∫ ω in (M r₁)ᶜ, u ω * v ω ∂μ ≤ ∫ ω in (M r₁)ᶜ, g r₁ * u ω ∂μ := by
      refine setIntegral_mono_on huv.integrableOn (hu.integrableOn.const_mul _)
        (hM _).compl fun ω hω => ?_
      rw [mul_comm (g r₁)]
      exact mul_le_mul_of_nonneg_left (hv r₁ h01 le_rfl ω hω) (hu0 ω)
    rw [integral_const_mul] at h1
    have h2 : ∫ ω in (M r₁)ᶜ, u ω ∂μ = (∫ ω, u ω ∂μ) - I r₁ := by
      have ht := integral_add_compl (hM r₁) hu
      simp only [hI]; linarith
    rwa [h2] at h1
  have hl := Helfgott.layer_le_book μ hu huv hu0 hM hmono (K := r₁)
    (fun n h1 h2 => hv n h1 h2.le) r₁ h01 le_rfl
  set f : ℕ → ℝ := fun n => if n < r₁ then I (n + 1) - I n else (∫ ω, u ω ∂μ) - I r₁ with hf
  have hsum : ∑ n ∈ Finset.Ico r₀ r₁, g n * (I (n + 1) - I n) +
        g r₁ * ((∫ ω, u ω ∂μ) - I r₁) = ∑ n ∈ Finset.Icc r₀ r₁, f n * g n := by
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_succ_top (by omega)]
    congr 1
    · refine sum_congr rfl fun n hn => ?_
      have hnlt : n < r₁ := (mem_Ico.1 hn).2
      simp only [hf, if_pos hnlt]; ring
    · simp only [hf, if_neg (lt_irrefl _)]; ring
  have hS : ∀ n, r₀ ≤ n → n ≤ r₁ → ∑ m ∈ Finset.Icc r₀ n, f m ≤ H n - I r₀ := by
    intro n hn hn1
    have tele : ∀ k, r₀ ≤ k → k ≤ r₁ → ∑ m ∈ Finset.Ico r₀ k, f m = I k - I r₀ := by
      intro k hk hk1
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [sum_Ico_succ_top hk, ih (by omega)]
        simp only [hf, if_pos (show k < r₁ by omega)]; ring
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_succ_top hn, tele n hn hn1]
    rcases lt_or_eq_of_le hn1 with h | h
    · simp only [hf, if_pos h]; linarith [hH n hn h]
    · subst h; simp only [hf, if_neg (lt_irrefl _)]; linarith
  have habel := Helfgott.abel_le_book (F := fun n => H n - I r₀) h01 hg hg0 hS
  have e3 : ∑ n ∈ Finset.Ioc r₀ r₁, g n * ((H n - I r₀) - (H (n - 1) - I r₀)) =
      ∑ n ∈ Finset.Ioc r₀ r₁, g n * (H n - H (n - 1)) :=
    sum_congr rfl fun n _ => by ring
  rw [e3] at habel
  linarith
