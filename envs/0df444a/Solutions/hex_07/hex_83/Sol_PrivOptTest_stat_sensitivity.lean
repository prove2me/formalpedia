-- Prove2me | solution 1 for PrivOptTest.stat_sensitivity
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T10:45:28.719985+00:00
-- url     : https://prove2.me/submissions/bac2cb12-8191-4579-93e9-f6c1ec209e08

import Mathlib
import Definitions.hex_d9.hex_98.Def_PrivOptTest_Trie

namespace PrivOptAux

open PrivOptTest

lemma countP_le (p : ℕ → Bool) {l l' : List ℕ} {x y : ℕ} (h : (x :: l').Perm (y :: l)) :
    l'.countP p ≤ l.countP p + 1 := by
  have h1 := h.countP_eq p
  rw [List.countP_cons, List.countP_cons] at h1
  split_ifs at h1 <;> omega

lemma sum_countP (f : ℕ → ℕ) (s : Finset ℕ) (l : List ℕ) :
    ∑ q ∈ s, l.countP (fun x => decide (f x = q)) = l.countP (fun x => decide (f x ∈ s)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, ih]
    congr 1
    by_cases ha : f a ∈ s <;> simp [ha]

lemma sup_le_add {s : Finset ℕ} {g g' : ℕ → ℕ} {c : ℕ} (hg : ∀ p ∈ s, g' p ≤ g p + c) :
    s.sup g' ≤ s.sup g + c :=
  Finset.sup_le fun p hp => (hg p hp).trans (Nat.add_le_add_right (Finset.le_sup (f := g) hp) c)

lemma one_sided {l l' : List ℕ} {x y : ℕ} (h : (x :: l').Perm (y :: l)) (b L H : ℕ) :
    (∀ j, jumpMax b L j l' ≤ jumpMax b L j l + 7) ∧
      cumLeftMax b H l' ≤ cumLeftMax b H l + 7 ∧ cumRightMax b H l' ≤ cumRightMax b H l + 7 := by
  refine ⟨fun j => ?_, ?_, ?_⟩
  · unfold jumpMax
    apply sup_le_add
    intro p _
    have h1 := countP_le (fun x => decide (prefixOf b L x = p)) h
    have h2 := countP_le (fun x => decide (prefixOf b (L + 1) x = 2 * p + j)) h
    unfold nodeCount
    omega
  · unfold cumLeftMax
    apply sup_le_add
    intro p _
    have h1 := countP_le (fun x => decide (prefixOf b H x = p)) h
    have h2 := countP_le (fun x => decide (prefixOf b H x ∈ Finset.range p)) h
    unfold nodeCount
    rw [sum_countP (prefixOf b H), sum_countP (prefixOf b H)]
    omega
  · unfold cumRightMax
    apply sup_le_add
    intro p _
    have h1 := countP_le (fun x => decide (prefixOf b H x = p)) h
    have h2 := countP_le (fun x => decide (prefixOf b H x ∈ Finset.Ioo p (2 ^ H))) h
    unfold nodeCount
    rw [sum_countP (prefixOf b H), sum_countP (prefixOf b H)]
    omega

end PrivOptAux

open PrivOptTest

theorem solution (b L H : ℕ) (l l' : List ℕ) (h : OneReplaced l l') :
    (∀ j < 2, |(jumpMax b L j l : ℤ) - jumpMax b L j l'| ≤ 7) ∧
      |(cumLeftMax b H l : ℤ) - cumLeftMax b H l'| ≤ 7 ∧
      |(cumRightMax b H l : ℤ) - cumRightMax b H l'| ≤ 7 ∧
      |statJump b L l - statJump b L l'| ≤ 14 ∧
      |statCum b H l - statCum b H l'| ≤ 14 := by
  obtain ⟨x, y, hp⟩ := h
  obtain ⟨a1, a2, a3⟩ := PrivOptAux.one_sided hp b L H
  obtain ⟨b1, b2, b3⟩ := PrivOptAux.one_sided hp.symm b L H
  have j0 := a1 0
  have j1 := a1 1
  have k0 := b1 0
  have k1 := b1 1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have c1 := a1 j
    have c2 := b1 j
    rw [abs_le]
    constructor <;> omega
  · rw [abs_le]
    constructor <;> omega
  · rw [abs_le]
    constructor <;> omega
  · unfold statJump
    rw [abs_le]
    constructor <;> omega
  · unfold statCum
    rw [abs_le]
    constructor <;> omega
