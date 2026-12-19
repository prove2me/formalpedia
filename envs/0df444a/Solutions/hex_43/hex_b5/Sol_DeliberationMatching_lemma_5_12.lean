-- Prove2me | solution 1 for DeliberationMatching.lemma_5_12
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:50:11.579384+00:00
-- url     : https://prove2.me/submissions/b0af5893-111d-4a9e-b4d8-bb195a8b467c

import Mathlib
import Definitions.hex_fe.hex_18.Def_DeliberationMatching_MassModel

set_option autoImplicit false

open DeliberationMatching

private lemma abs_le_sup {V : Type} {s : Finset V} (f : V → ℝ) {i : V} (hi : i ∈ s) :
    |f i| ≤ supNormOn s f := by
  have h := Finset.le_sup (f := fun j => ‖f j‖₊) hi
  simpa [Real.norm_eq_abs, supNormOn] using (show (‖f i‖₊ : ℝ) ≤ supNormOn s f from h)

private lemma sup_bound {V : Type} {s : Finset V} {f : V → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, |f i| ≤ b) : supNormOn s f ≤ b := by
  change (s.sup fun i => ‖f i‖₊ : NNReal) ≤ (⟨b, hb⟩ : NNReal)
  apply Finset.sup_le
  intro i hi
  change (‖f i‖₊ : ℝ) ≤ b
  simpa [Real.norm_eq_abs] using h i hi

private lemma avg_bound {V : Type} {s : Finset V} (σ : V → V) (hs : ∀ i ∈ s, σ i ∈ s)
    (f g : V → ℝ) (he : ∀ i, g i = (f i + f (σ i)) / 2) :
    supNormOn s g ≤ supNormOn s f := by
  apply sup_bound (by unfold supNormOn; positivity)
  intro i hi
  rw [he]
  have a := abs_le.mp (abs_le_sup f hi)
  have b := abs_le.mp (abs_le_sup f (hs i hi))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem solution {V : Type} [Fintype V] [DecidableEq V] (ρ : V → ℝ) (hρ : IsMassDistribution ρ)
    (X Y : V → ℝ) (R : ℝ) (hR : 0 < R) (u v : V) (huv : u ≠ v) (hρuv : ρ u = ρ v) :
    Phi R ρ (Function.update (Function.update X u ((X u + X v) / 2)) v ((X u + X v) / 2))
        (Function.update (Function.update Y u ((Y u + Y v) / 2)) v ((Y u + Y v) / 2)) ≤
      Phi R ρ X Y := by
  let σ := Equiv.swap u v
  let avg := fun f : V → ℝ => Function.update (Function.update f u ((f u + f v) / 2)) v ((f u + f v) / 2)
  have havg (f : V → ℝ) (i : V) : avg f i = (f i + f (σ i)) / 2 := by
    by_cases hi : i = u
    · subst i; simp [avg, σ, huv]
    by_cases hj : i = v
    · subst i; simp [avg, σ, add_comm]
    simp [avg, σ, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hr (i : V) : ρ (σ i) = ρ i := by
    by_cases hi : i = u
    · subst i; simp [σ, hρuv]
    by_cases hj : i = v
    · subst i; simp [σ, hρuv]
    rw [show σ i = i from Equiv.swap_apply_of_ne_of_ne hi hj]
  have hs : ∀ i ∈ massSupport ρ, σ i ∈ massSupport ρ := by simp [massSupport, hr]
  have hx := avg_bound σ hs X (avg X) (havg X)
  have hy := avg_bound σ hs Y (avg Y) (havg Y)
  have hxy := avg_bound σ hs (X + Y) (avg X + avg Y) (by
    intro i; simp only [Pi.add_apply, havg]; ring)
  have hz (i : V) : zmin ρ (avg X) (avg Y) i ≤ (zmin ρ X Y i + zmin ρ X Y (σ i)) / 2 := by
    have h (j : V) := le_refl (zmin ρ X Y j)
    have hi := h i
    have hj := h (σ i)
    unfold zmin zminOn at hi hj ⊢
    rw [max_le_iff, max_le_iff] at hi hj ⊢
    rw [havg, havg]
    exact ⟨⟨by linarith [hi.1.1, hj.1.1], by linarith [hi.1.2, hj.1.2]⟩, by linarith [hi.2, hj.2]⟩
  let f := fun i => ρ i * (X i + (R + 1) * Y i + R * zmin ρ X Y i)
  change Phi R ρ (avg X) (avg Y) ≤ ∑ i, f i
  calc
    _ ≤ ∑ i, (f i + f (σ i)) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      dsimp only [f]
      rw [hr, havg, havg]
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hz i) hR.le) (hρ.1 i)
      linarith
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp σ f]; ring
