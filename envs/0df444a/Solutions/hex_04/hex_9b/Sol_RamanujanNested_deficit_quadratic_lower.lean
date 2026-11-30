-- Prove2me | solution 1 for RamanujanNested.deficit_quadratic_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:35:36.170122+00:00
-- url     : https://prove2.me/submissions/a66e27a3-61ad-407f-8744-fb2c29293f83

module
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_38.hex_00.Def_RamanujanNested_HerschfeldClosure
public import Theorems.hex_9d.hex_5d.Thm_RamanujanNested_deficit_growth
section
namespace RamanujanNested
open Filter Topology
section Basic
end Basic
private theorem quad_step {N₀ M : ℝ} (hN₀ : 2 ≤ N₀) (hM : 2 ≤ M)
    (ih : deficit N₀ * (M * (M - 1)) / (N₀ * (N₀ - 1)) ≤ deficit M) :
    deficit N₀ * ((M + 1) * M) / (N₀ * (N₀ - 1)) ≤ deficit (M + 1) := by
  have hMpos : (0 : ℝ) < M - 1 := by linarith
  have hN0pos : (0 : ℝ) < N₀ * (N₀ - 1) := by nlinarith
  have hratio_nonneg : (0 : ℝ) ≤ (M + 1) / (M - 1) := by positivity
  have hgrow := deficit_growth hM
  have step : deficit N₀ * (M * (M - 1)) / (N₀ * (N₀ - 1)) * ((M + 1) / (M - 1)) ≤
      deficit M * ((M + 1) / (M - 1)) :=
    mul_le_mul_of_nonneg_right ih hratio_nonneg
  have eq1 : deficit N₀ * (M * (M - 1)) / (N₀ * (N₀ - 1)) * ((M + 1) / (M - 1)) =
      deficit N₀ * ((M + 1) * M) / (N₀ * (N₀ - 1)) := by
    field_simp
  have eq2 : deficit M * ((M + 1) / (M - 1)) = deficit M * (M + 1) / (M - 1) := by ring
  rw [eq1, eq2] at step
  exact le_trans step hgrow
end RamanujanNested
end

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {N₀ : ℝ} (hN₀ : 2 ≤ N₀) :
    ∀ j : ℕ, deficit N₀ * ((N₀ + (j : ℝ)) * (N₀ + (j : ℝ) - 1)) / (N₀ * (N₀ - 1)) ≤
      deficit (N₀ + (j : ℝ)) := by
  have hC0pos : (0 : ℝ) < N₀ * (N₀ - 1) := by nlinarith
  intro j
  induction j with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    rw [mul_div_assoc, div_self (ne_of_gt hC0pos), mul_one]
  | succ n ih =>
    have hnnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hNn : (2 : ℝ) ≤ N₀ + (n : ℝ) := by linarith
    have hstep := quad_step hN₀ hNn ih
    have hcast : (N₀ + ((n + 1 : ℕ) : ℝ)) = (N₀ + (n : ℝ)) + 1 := by push_cast; ring
    rw [hcast]
    have hsimp : (N₀ + (n : ℝ)) + 1 - 1 = N₀ + (n : ℝ) := by ring
    rw [hsimp]
    exact hstep
end RamanujanNested
