-- Prove2me | solution 1 for BellRegret.Representation.lemma2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:39:49.607575+00:00
-- url     : https://prove2.me/submissions/cd21e391-afd5-42af-b8d5-5e14f6eef2f9

import Definitions.hex_be.hex_6f.Def_BellRegret_Representation_Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
open BellRegret.Representation
set_option autoImplicit false

private theorem twoProb {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1) :
    IsProbVec ![p, q] := by
  constructor
  · intro i
    fin_cases i
    · exact hp
    · exact hq
  · simpa [Fin.sum_univ_two] using hs

private theorem gapCal {c d c' d' : ℝ} (hc : 0 ≤ c) (hd : 0 < d)
    (h : ∀ p q : ℝ, IsProbVec ![p, q] → p * c = q * d → p * c' = q * d') :
    d * c' = c * d' := by
  have hdc : 0 < d + c := add_pos_of_pos_of_nonneg hd hc
  have hv := twoProb (div_nonneg hd.le hdc.le) (div_nonneg hc hdc.le)
    (by rw [← add_div, div_self hdc.ne'])
  have he := h _ _ hv (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm d c])
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at he
  exact (div_left_inj' hdc.ne').mp he

private theorem skewPos {u : ℝ → ℝ → ℝ}
    (hx : ∀ y, StrictMono (fun x => u x y)) (hy : ∀ x, StrictAnti (fun y => u x y))
    {a b : ℝ} (h : b < a) : 0 < u a b - u b a :=
  sub_pos.mpr ((hy b h).trans (hx b h))

private theorem skewStep {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hA2 : Assumption2 u v) {a b c : ℝ} (hs : v b - v a = v c - v b) :
    u c b - u b c = u b a - u a b := by
  obtain ⟨h₁,h₂⟩ := hA2 a b c hs
  simp [Prefers, selectEU, Fin.sum_univ_two] at h₁ h₂
  linarith

private theorem scaledGap {u : ℝ → ℝ → ℝ} {v s : ℝ → ℝ} {h : ℝ}
    (hA1 : Assumption1 u v) (hs : ∀ x, v (s x) = v x + h)
    (a b x y : ℝ) (hd : 0 < u a b - u b a) :
    (u a b - u b a) * (u (s x) (s y) - u (s y) (s x)) =
      (u x y - u y x) * (u (s a) (s b) - u (s b) (s a)) := by
  have aux (z w : ℝ) (hc : u w z ≤ u z w) :
      (u a b - u b a) * (u (s z) (s w) - u (s w) (s z)) =
      (u z w - u w z) * (u (s a) (s b) - u (s b) (s a)) := by
    apply gapCal (sub_nonneg.mpr hc) hd
    intro p q hp he
    let A : Fin 2 → ℝ := ![z,b]
    let B : Fin 2 → ℝ := ![w,a]
    have eq : selectEU u ![p,q] A B = selectEU u ![p,q] B A := by
      simp [A, B, selectEU, Fin.sum_univ_two]
      linarith only [he]
    have back (L : Fin 2 → ℝ) : IsShift v (-h) (s ∘ L) L :=
      fun i => by simp [hs]
    have he' : selectEU u ![p,q] (s ∘ A) (s ∘ B) = selectEU u ![p,q] (s ∘ B) (s ∘ A) := by
      apply le_antisymm
      · exact le_of_not_gt fun ht => eq.not_gt
          (hA1 2 _ _ _ _ _ (-h) hp (back A) (back B) ht)
      · exact le_of_not_gt fun ht => eq.not_lt
          (hA1 2 _ _ _ _ _ (-h) hp (back B) (back A) ht)
    simp [selectEU, Fin.sum_univ_two, A, B] at he'
    linarith only [he']
  rcases le_total (u y x) (u x y) with hxy|hyx
  · exact aux x y hxy
  · linarith only [aux y x hyx]

private theorem fixedGap {u : ℝ → ℝ → ℝ} {v s : ℝ → ℝ} {h : ℝ}
    (hux : ∀ y, StrictMono (fun x => u x y)) (huy : ∀ x, StrictAnti (fun y => u x y))
    (hv : StrictMono v) (hA1 : Assumption1 u v) (hA2 : Assumption2 u v)
    (hs : ∀ x, v (s x) = v x + h) (x y : ℝ) :
    u (s x) (s y) - u (s y) (s x) = u x y - u y x := by
  by_cases h0 : s 0 = 0
  · have hz : h = 0 := by
      have hh := hs 0
      rw [h0] at hh
      linarith only [hh]
    have sid (t : ℝ) : s t = t := hv.injective (by rw [hs, hz, add_zero])
    rw [sid, sid]
  have step := skewStep hA2 (a := 0) (b := s 0) (c := s (s 0)) (by simp [hs])
  have anchor : ∃ a b, 0 < u a b - u b a ∧ u (s a) (s b) - u (s b) (s a) = u a b - u b a := by
    rcases lt_or_gt_of_ne h0 with hn|hp
    · exact ⟨0, s 0, skewPos hux huy hn, by linarith only [step]⟩
    · exact ⟨s 0, 0, skewPos hux huy hp, step⟩
  obtain ⟨a,b,hd,he⟩ := anchor
  have heq := scaledGap hA1 hs a b x y hd
  rw [he, mul_comm (u x y - u y x)] at heq
  exact mul_left_cancel₀ hd.ne' heq

theorem solution (u : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (hux : ∀ y, StrictMono (fun x => u x y)) (huy : ∀ x, StrictAnti (fun y => u x y))
    (hv : StrictMono v) (hvs : Function.Surjective v)
    (hA1 : Assumption1 u v) (hA2 : Assumption2 u v) :
    ∃ g : ℝ → ℝ, ∀ x y : ℝ, u x y - u y x = g (v x - v y) := by
  let r := Function.invFun v
  have hr (t : ℝ) : v (r t) = t := Function.rightInverse_invFun hvs t
  refine ⟨fun t => u (r (t + v 0)) 0 - u 0 (r (t + v 0)), fun x y => ?_⟩
  let s (t : ℝ) := r (v t - v y + v 0)
  have hs (t : ℝ) : v (s t) = v t + (v 0 - v y) := by unfold s; rw [hr]; ring
  have hy : s y = 0 := hv.injective (by unfold s; rw [hr, sub_self, zero_add])
  have he := fixedGap hux huy hv hA1 hA2 hs x y
  rw [hy] at he
  exact he.symm
