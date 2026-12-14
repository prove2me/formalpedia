-- Prove2me | solution 1 for GabayMercier.DualAlgorithm.eq_3_11
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:24.951626+00:00
-- url     : https://prove2.me/submissions/9ca00353-4f2d-4c16-9e05-7cac508b40c3

import Mathlib
import Definitions.hex_a0.hex_84.Def_InertialFB_IFB_ConvexAnalysis
import Definitions.hex_98.hex_26.Def_GabayMercier_DualAlgorithm_Model

open Filter Topology InertialFB.IFB GabayMercier.DualAlgorithm

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem solution (A : V →L[ℝ] Y) (f₁ : Y → ℝ) (f₁' : Y → Y) (f₂ : Y → EReal)
    (b : StrongDual ℝ V) (γ α : ℝ) (h : StandingHyp A f₁ f₁' f₂ γ α) (r ρ : ℝ) (hr : 0 < r)
    (hρ : 0 < ρ) (v : ℕ → V) (y lam : ℕ → Y) (hrun : IsModifiedDualRun A f₁' f₂ b r ρ v y lam)
    (vs : V) (ys ls : Y) (hsp : IsSaddlePoint (lagrangian A f₁ f₂ b) vs ys ls) :
    ∀ n : ℕ, ∀ w : V, r * inner ℝ (A (v (n + 1) - vs)) (A w) =
      inner ℝ (r • (y n - ys) - (lam n - ls)) (A w) := by
  have hfin : f₂ ys ≠ ⊤ := by
    obtain ⟨z, hz⟩ := h.f₂_proper.2
    have hlt : lagrangian A f₁ f₂ b vs ys ls < ⊤ :=
      lt_of_le_of_lt (hsp.2 vs z) (EReal.add_lt_top (EReal.coe_ne_top _) hz)
    intro ht
    rw [lagrangian, ht, EReal.coe_add_top] at hlt
    exact lt_irrefl _ hlt
  have cancel {a c : ℝ} (hle : (a : EReal) + f₂ ys ≤ (c : EReal) + f₂ ys) : a ≤ c := by
    rw [← EReal.coe_toReal hfin (h.f₂_proper.1 ys), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    exact le_of_add_le_add_right hle
  have hfeas : A vs = ys := by
    have hmax := cancel (hsp.1 (ls + (A vs - ys)))
    rw [inner_add_left] at hmax
    by_contra hne
    have hpos := real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
    linarith only [hmax, hpos]
  have hdir (u : V) : b u ≤ inner ℝ ls (A u) := by
    have hmin := cancel (hsp.2 (vs + u) ys)
    simp only [map_add, hfeas, sub_self, inner_zero_right, add_sub_cancel_left] at hmin
    linarith only [hmin]
  intro n w
  have hb : b w = inner ℝ ls (A w) := by
    have hneg := hdir (-w)
    rw [map_neg, map_neg, inner_neg_right] at hneg
    exact le_antisymm (hdir w) (neg_le_neg_iff.mp hneg)
  have hstep := (hrun n).1 w
  simp only [map_sub, hfeas, inner_sub_left, real_inner_smul_left, hb] at hstep ⊢
  linarith only [hstep]
