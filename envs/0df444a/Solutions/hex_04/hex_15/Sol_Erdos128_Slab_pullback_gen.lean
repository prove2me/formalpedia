-- Prove2me | solution 1 for Erdos128.Slab.pullback_gen
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:48:29.03046+00:00
-- url     : https://prove2.me/submissions/b3cc17e7-83aa-4842-92ed-92fee8b85d03

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab

section
namespace Erdos128.Slab

open Finset

noncomputable section

theorem sum_five (f : Fin 5 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := Fin.sum_univ_five f

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable (c : Fin 5 → V)

variable {G c}

end

end Erdos128.Slab
end

section
namespace Erdos128.Slab

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

omit [DecidableEq V] in
theorem mass_nonneg {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (f : V → Fin 5) (j : Fin 5) :
    0 ≤ mass f x j :=
  sum_nonneg fun v _ => by split_ifs <;> simp [hx0 v]

omit [DecidableEq V] in
theorem sum_fiber_mul (f : V → Fin 5) (y : V → ℝ) (φ : Fin 5 → ℝ) :
    ∑ v, y v * φ (f v) = ∑ a, φ a * ∑ v, if f v = a then y v else 0 := by
  have : ∀ v, y v * φ (f v) = ∑ a, if f v = a then y v * φ a else 0 := by
    intro v; rw [sum_ite_eq]; simp
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v _ => by split_ifs <;> ring

end

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in
theorem solution {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (f : V → Fin 5) (z : Fin 5 → ℝ)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ mass f x j) (hzs : ∑ j, z j = 1 / 2)
    (used : Finset (Fin 5)) (hused : ∀ j, z j ≠ 0 → j ∈ used) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ e5 z + badIn G f used x := by
  set m := mass f x with hm
  set y : V → ℝ := fun v => x v * z (f v) / m (f v) with hy
  have hy0 : ∀ v, 0 ≤ y v := fun v =>
    div_nonneg (mul_nonneg (hx0 v) (hz _).1) (mass_nonneg hx0 f _)
  have hyx : ∀ v, y v ≤ x v := by
    intro v
    rcases (mass_nonneg hx0 f (f v)).lt_or_eq with hpos | h0
    · rw [hy, div_le_iff₀ hpos]
      exact mul_le_mul_of_nonneg_left (hz _).2 (hx0 v)
    · have h0' : m (f v) = 0 := h0.symm
      simp only [hy, h0', div_zero]; exact hx0 v
  have hyz : ∀ v, z (f v) = 0 → y v = 0 := fun v h => by simp [hy, h]
  have hfib : ∀ a, ∑ v, (if f v = a then y v else 0) = z a := by
    intro a
    have : ∀ v, (if f v = a then y v else 0) = (if f v = a then x v else 0) * (z a / m a) := by
      intro v; split_ifs with h
      · simp only [hy, h]; ring
      · simp
    simp only [this, ← sum_mul]
    change m a * (z a / m a) = z a
    rcases (mass_nonneg hx0 f a).lt_or_eq with hpos | h0
    · rw [← mul_div_assoc]; exact mul_div_cancel_left₀ (z a) hpos.ne'
    · have : z a = 0 := le_antisymm (h0 ▸ (hz a).2) (hz a).1
      simp [this]
  have hL : ∀ φ : Fin 5 → ℝ, ∑ v, y v * φ (f v) = ∑ a, φ a * z a := by
    intro φ; rw [sum_fiber_mul]; exact sum_congr rfl fun a _ => by rw [hfib a]
  refine ⟨y, fun v => ⟨hy0 v, hyx v⟩, ?_, ?_⟩
  · rw [← hzs]
    calc ∑ v, y v = ∑ v, ∑ a, (if f v = a then y v else 0) := by
          refine sum_congr rfl fun v _ => ?_; rw [sum_ite_eq]; simp
      _ = ∑ a, ∑ v, (if f v = a then y v else 0) := sum_comm
      _ = ∑ a, z a := sum_congr rfl fun a _ => hfib a
  · set g : Fin 5 → Fin 5 → ℝ := fun a b => if cycAdj a b then 1 else 0 with hg
    have hpt : ∀ u v, (if G.Adj u v then y u * y v else 0) ≤
        y u * (y v * g (f u) (f v)) +
        (if G.Adj u v ∧ ¬ cycAdj (f u) (f v) ∧ f u ∈ used ∧ f v ∈ used then x u * x v
          else 0) := by
      intro u v
      have hg0 : 0 ≤ y u * (y v * g (f u) (f v)) :=
        mul_nonneg (hy0 u) (mul_nonneg (hy0 v) (by simp only [hg]; split_ifs <;> norm_num))
      have hb : 0 ≤ (if G.Adj u v ∧ ¬ cycAdj (f u) (f v) ∧ f u ∈ used ∧ f v ∈ used then
          x u * x v else 0) := by
        split_ifs <;> simp [mul_nonneg (hx0 u) (hx0 v)]
      have hyy : y u * y v ≤ x u * x v := mul_le_mul (hyx u) (hyx v) (hy0 v) (hx0 u)
      by_cases huv : G.Adj u v
      · rw [if_pos huv]
        by_cases hc : cycAdj (f u) (f v)
        · have : g (f u) (f v) = 1 := by simp only [hg]; rw [if_pos hc]
          rw [this, mul_one]; linarith
        by_cases hu : f u ∈ used
        · by_cases hv : f v ∈ used
          · rw [if_pos ⟨huv, hc, hu, hv⟩]; linarith
          · have : y v = 0 := hyz v (by by_contra h; exact hv (hused _ h))
            rw [this, mul_zero]; linarith
        · have : y u = 0 := hyz u (by by_contra h; exact hu (hused _ h))
          rw [this, zero_mul]; linarith
      · rw [if_neg huv]; linarith
    have hgood : ∑ u, ∑ v, y u * (y v * g (f u) (f v)) = 2 * e5 z := by
      have h1 : ∀ u, ∑ v, y u * (y v * g (f u) (f v)) = y u * ∑ b, g (f u) b * z b := by
        intro u; rw [← mul_sum, hL (fun b => g (f u) b)]
      simp only [h1]
      rw [hL (fun a => ∑ b, g a b * z b)]
      simp [e5, sum_five, hg, cycAdj]
      ring
    have hsum := sum_le_sum fun u (_ : u ∈ univ) => sum_le_sum fun v (_ : v ∈ univ) => hpt u v
    simp only [sum_add_distrib] at hsum
    rw [hgood] at hsum
    unfold edgeW badIn
    linarith
