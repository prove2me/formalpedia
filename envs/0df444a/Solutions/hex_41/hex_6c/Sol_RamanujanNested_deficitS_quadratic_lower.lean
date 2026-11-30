-- Prove2me | solution 1 for RamanujanNested.deficitS_quadratic_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:06:03.768737+00:00
-- url     : https://prove2.me/submissions/f7e239de-a659-42ac-937e-eb350281fc93

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_65.hex_38.Thm_RamanujanNested_deficitS_growth_even
section
namespace RamanujanNested
open Finset
open Filter Topology
private theorem quadS_step {n : ℕ} (hn : 2 ≤ n) (hne : Even n) {N₀ M : ℝ}
    (hN₀ : 2 ≤ N₀) (hM : 2 ≤ M)
    (ih : deficitS n N₀ * (M * (M - 1)) / (N₀ * (N₀ - 1)) ≤ deficitS n M) :
    deficitS n N₀ * ((M + 1) * M) / (N₀ * (N₀ - 1)) ≤ deficitS n (M + 1) := by
  have hMpos : (0 : ℝ) < M - 1 := by linarith
  have hN0pos : (0 : ℝ) < N₀ * (N₀ - 1) := by nlinarith
  have hratio_nonneg : (0 : ℝ) ≤ (M + 1) / (M - 1) := by positivity
  have hgrow : deficitS n M * (M + 1) / (M - 1) ≤ deficitS n (M + 1) := by
    rw [div_le_iff₀ hMpos]
    exact deficitS_growth_even hn hne hM
  have step : deficitS n N₀ * (M * (M - 1)) / (N₀ * (N₀ - 1)) * ((M + 1) / (M - 1)) ≤
      deficitS n M * ((M + 1) / (M - 1)) :=
    mul_le_mul_of_nonneg_right ih hratio_nonneg
  have eq1 : deficitS n N₀ * (M * (M - 1)) / (N₀ * (N₀ - 1)) * ((M + 1) / (M - 1)) =
      deficitS n N₀ * ((M + 1) * M) / (N₀ * (N₀ - 1)) := by
    field_simp
  have eq2 : deficitS n M * ((M + 1) / (M - 1)) = deficitS n M * (M + 1) / (M - 1) := by ring
  rw [eq1, eq2] at step
  exact le_trans step hgrow
end RamanujanNested
end

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (hne : Even n) {N₀ : ℝ} (hN₀ : 2 ≤ N₀) :
    ∀ j : ℕ, deficitS n N₀ * ((N₀ + (j : ℝ)) * (N₀ + (j : ℝ) - 1)) / (N₀ * (N₀ - 1)) ≤
      deficitS n (N₀ + (j : ℝ)) := by
  have hC0pos : (0 : ℝ) < N₀ * (N₀ - 1) := by nlinarith
  intro j
  induction j with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    rw [mul_div_assoc, div_self (ne_of_gt hC0pos), mul_one]
  | succ m ih =>
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hNm : (2 : ℝ) ≤ N₀ + (m : ℝ) := by linarith
    have hstep := quadS_step hn hne hN₀ hNm ih
    have hcast : (N₀ + ((m + 1 : ℕ) : ℝ)) = (N₀ + (m : ℝ)) + 1 := by push_cast; ring
    rw [hcast]
    have hsimp : (N₀ + (m : ℝ)) + 1 - 1 = N₀ + (m : ℝ) := by ring
    rw [hsimp]
    exact hstep
end RamanujanNested
