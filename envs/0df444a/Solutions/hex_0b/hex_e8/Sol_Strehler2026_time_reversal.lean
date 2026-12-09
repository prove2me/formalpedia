-- Prove2me | solution 1 for Strehler2026.time_reversal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T09:33:52.792525+00:00
-- url     : https://prove2.me/submissions/709db337-d14b-4ecb-9cae-0b9de07520ca

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

open Strehler2026

namespace Strehler2026TR

open Strehler2026

def Bnd (n : ℕ) (P : Position) : Prop := ∀ A ∈ P, ∀ v ∈ A, 1 ≤ v ∧ v ≤ n

lemma bnd_append {n : ℕ} {X Y : Position} : Bnd n (X ++ Y) ↔ Bnd n X ∧ Bnd n Y := by
  unfold Bnd; simp only [List.mem_append]; constructor
  · intro h; exact ⟨fun A hA => h A (Or.inl hA), fun A hA => h A (Or.inr hA)⟩
  · rintro ⟨h1, h2⟩ A (hA | hA)
    · exact h1 A hA
    · exact h2 A hA

lemma bnd_cons {n : ℕ} {A : Multiset ℕ} {X : Position} : Bnd n (A :: X) ↔ (∀ v ∈ A, 1 ≤ v ∧ v ≤ n) ∧ Bnd n X := by
  unfold Bnd; simp

lemma stdRun_append {js ks : List ℕ} {p q r : Position} (h1 : StdRun js p q) (h2 : StdRun ks q r) :
    StdRun (js ++ ks) p r := by
  induction h1 with
  | nil p => simpa using h2
  | cons hm _ ih => exact StdRun.cons hm (ih h2)

lemma sigma_append (n : ℕ) (X Y : Position) : sigma n (X ++ Y) = sigma n X ++ sigma n Y := by
  simp [sigma]

lemma sigma_cons (n : ℕ) (A : Multiset ℕ) (X : Position) :
    sigma n (A :: X) = A.map (fun v => n + 1 - v) :: sigma n X := by
  simp [sigma]

lemma one_step {n j : ℕ} {p q : Position} (hb : Bnd n p) (hm : IsMonoStdMoveAt j p q) :
    Bnd n q ∧ IsStdMoveAt j (sigma n q) (sigma n p) := by
  obtain ⟨pre, post, l, h, l', h', hlen, hlh, hlh', hlt, hll, hhh, rfl, rfl⟩ := hm
  rw [bnd_append, bnd_cons, bnd_cons] at hb
  obtain ⟨hpre, h1, h2, hpost⟩ := hb
  have hl := h1 l (by simp); have hh := h1 h (by simp)
  have hl' := h2 l' (by simp); have hh' := h2 h' (by simp)
  refine ⟨?_, ?_⟩
  · rw [bnd_append, bnd_cons, bnd_cons]
    refine ⟨hpre, ?_, ?_, hpost⟩
    · intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
    · intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
  · refine ⟨sigma n pre, sigma n post, n + 1 - l, n + 1 - l', n + 1 - h, n + 1 - h',
      by simp [sigma, hlen], by omega, by omega, by omega, ?_, ?_⟩
    · simp only [sigma_append, sigma_cons, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton]
      congr 2
      · exact Multiset.cons_swap _ _ _
      · congr 1; exact Multiset.cons_swap _ _ _
    · simp only [sigma_append, sigma_cons, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton]
      congr 2
      · exact Multiset.cons_swap _ _ _
      · congr 1; exact Multiset.cons_swap _ _ _

end Strehler2026TR

open Strehler2026TR in
theorem solution (n : ℕ) (js : List ℕ) (S T : Strehler2026.Position)
    (hb : ∀ A ∈ S, ∀ v ∈ A, 1 ≤ v ∧ v ≤ n) (h : Strehler2026.MonoStdRun js S T) :
    Strehler2026.StdRun js.reverse (Strehler2026.sigma n T) (Strehler2026.sigma n S) := by
  induction h with
  | nil p => exact StdRun.nil _
  | @cons j js p q r hm _ ih =>
    obtain ⟨hq, hstep⟩ := one_step hb hm
    rw [List.reverse_cons]
    exact stdRun_append (ih hq) (StdRun.cons hstep (StdRun.nil _))
