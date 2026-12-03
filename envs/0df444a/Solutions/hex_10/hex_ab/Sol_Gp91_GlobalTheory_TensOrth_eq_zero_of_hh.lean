-- Prove2me | solution 1 for Gp91.GlobalTheory.TensOrth.eq_zero_of_hh
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:13:21.110085+00:00
-- url     : https://prove2.me/submissions/fc473eab-a268-4473-84bb-a8f396dfb3bd

import Mathlib
import Definitions.hex_b6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPrAlt

open BranchingSupport
open scoped InnerProductSpace BigOperators
set_option autoImplicit false

theorem solution {k r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (Γ : Matrix ι ι ℂ) (hΓ : Γ * Γ = 1) (R : Rep k r) (x : ι → R.H)
    (h : hh Γ R x (fun c => ∑ j, Γ c j • x j) = 0) (c : ι) : x c = 0 := by
  let z : ι → R.H := fun i => ∑ j, Γ i j • x j
  have hs : (∑ i, ⟪z i, z i⟫_ℂ) = 0 := by
    simpa only [hh, z, inner_sum, inner_smul_right] using h
  have hr : (∑ i, (⟪z i, z i⟫_ℂ).re) = 0 := by
    simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re hs
  have hz (i : ι) : z i = 0 := by
    have hre : (⟪z i, z i⟫_ℂ).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => inner_self_nonneg (𝕜 := ℂ) (x := z j))).mp hr i (Finset.mem_univ i)
    have hn : ‖z i‖ ^ 2 = 0 := (norm_sq_eq_re_inner (𝕜 := ℂ) (z i)).trans hre
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have hsq (a : ι) : (∑ i, Γ a i • z i) = x a := by
    simp only [z, Finset.smul_sum, smul_smul]
    calc
      _ = ∑ j, (∑ i, Γ a i * Γ i j) • x j := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
      _ = x a := by
        change (∑ j, (Γ * Γ) a j • x j) = x a
        rw [hΓ]
        simp [Matrix.one_apply]
  calc
    x c = ∑ i, Γ c i • z i := (hsq c).symm
    _ = 0 := by simp [hz]
