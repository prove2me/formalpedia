-- Prove2me | solution 1 for DensityHalesJewett.density_ge_threshold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:53.587849+00:00
-- url     : https://prove2.me/submissions/a7c6bfb7-6083-45e8-ad57-00d97afe3a11

module
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_ad.hex_56.Def_DensityHalesJewett_Word
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.mem_fiber

set_option autoImplicit true
@[expose] public section
public section
open Finset
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) (a b : ℝ) (hf₁ : ∀ x, f x ≤ 1)
    (hba : b < a) (havg : a ≤ 𝔼 x : X, f x) :
    (a - b) / (1 - b) ≤
      ((Finset.univ.filter fun x ↦ b ≤ f x).dens : ℝ) := by
  classical
  let H := Finset.univ.filter fun x ↦ b ≤ f x
  change (a - b) / (1 - b) ≤ (H.dens : ℝ)
  have h1b : 0 < 1 - b := by
    rw [sub_pos]
    exact hba.trans_le <| havg.trans <|
      Finset.expect_le Finset.univ_nonempty fun x _ ↦ hf₁ x
  rw [div_le_iff₀ h1b, sub_le_iff_le_add]
  apply havg.trans
  convert Finset.expect_le_expect (s := Finset.univ) (f := f)
    (g := fun x ↦ b + (1 - b) * Set.indicator (H : Set X) 1 x) ?_ using 1
  · symm
    rw [Finset.expect_add_distrib]
    simp only [Fintype.expect_const, ← Finset.mul_expect, Finset.expect_indicator_one]
    ring
  · intro x _
    by_cases hx : b ≤ f x <;> simp [H, hx] <;> linarith [hf₁ x]
end DensityHalesJewett
