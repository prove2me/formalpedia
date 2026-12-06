-- Prove2me | solution 1 for ParityCubes.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:19:23.678698+00:00
-- url     : https://prove2.me/submissions/4fa7f917-4b42-4de1-b768-2aef9ed69837

import Mathlib
import Definitions.hex_85.hex_99.Def_ParityCubes_cubeSum
import Definitions.hex_5e.hex_f4.Def_ParityCubes_selectorFormula

set_option autoImplicit false

namespace ParityCubes

namespace Eq2Proof

theorem odd_two_pow_iff (m : ℕ) : Odd (2 ^ m) ↔ m = 0 := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, iff_false, Nat.not_odd_iff_even]
    exact (Nat.even_pow' (Nat.succ_ne_zero m)).mpr even_two

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

theorem part1 (col : V → Fin r) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Fin r ⊕ V → Bool) :
    cubeSum (selectorFormula col G) (Finset.univ.image (Sum.inl : Fin r → Fin r ⊕ V)) y =
      cliqueIndicator col G (fun v => y (Sum.inr v)) := by
  set S := Finset.univ.image (Sum.inl : Fin r → Fin r ⊕ V) with hS
  have hinr : ∀ v : V, Sum.inr v ∉ S := by simp [hS]
  set Ind : Prop := ∀ u v : V, Incompatible col G u v →
    (!y (Sum.inr u) || !y (Sum.inr v)) = true with hInd
  by_cases hI : Ind
  · -- the selectors are forced on covered colours and free otherwise
    let C : Finset (Fin r) := Finset.univ.filter (fun i => ∃ v, col v = i ∧ y (Sum.inr v) = true)
    let t : Fin r → Finset Bool := fun i => if i ∈ C then {true} else Finset.univ
    have hcard : (Finset.univ.filter (fun x : Fin r ⊕ V → Bool =>
        (∀ k, k ∉ S → x k = y k) ∧ selectorFormula col G x = true)).card =
        (Fintype.piFinset t).card := by
      refine Finset.card_bij' (fun x _ => fun i => x (Sum.inl i))
        (fun a _ => Sum.elim a (fun v => y (Sum.inr v))) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, selectorFormula,
          decide_eq_true_eq] at hx
        rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : i ∈ C
        · simp only [t, if_pos hi, Finset.mem_singleton]
          obtain ⟨v, hv, hyv⟩ := (Finset.mem_filter.mp hi).2
          have h2 := hx.2.2 v
          rw [hx.1 _ (hinr v), hyv, hv] at h2
          simpa using h2
        · simp [t, if_neg hi]
      · intro a ha
        rw [Fintype.mem_piFinset] at ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, selectorFormula,
          decide_eq_true_eq]
        refine ⟨?_, ?_, ?_⟩
        · intro k hk
          cases k with
          | inl i => exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hk
          | inr v => rfl
        · intro u v huv
          exact hI u v huv
        · intro v
          simp only [Sum.elim_inl, Sum.elim_inr]
          cases hyv : y (Sum.inr v)
          · simp
          · have hC : col v ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl, hyv⟩
            have := ha (col v)
            simp only [t, if_pos hC, Finset.mem_singleton] at this
            simp [this]
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        funext k
        cases k with
        | inl i => rfl
        | inr v => exact (hx.1 _ (hinr v)).symm
      · intro a _
        rfl
    have hprod : (Fintype.piFinset t).card =
        2 ^ (Finset.univ.filter (fun i => i ∉ C)).card := by
      rw [Fintype.card_piFinset]
      have : ∀ i, (t i).card = if i ∈ C then 1 else 2 := by
        intro i
        by_cases hi : i ∈ C <;> simp [t, hi]
      simp only [this]
      rw [Finset.prod_ite]
      simp
    unfold cubeSum cliqueIndicator
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, hcard, hprod, odd_two_pow_iff,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [Finset.mem_univ, true_implies, not_not]
    constructor
    · intro h
      refine ⟨hI, fun i => ?_⟩
      have hi := @h i
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    · rintro ⟨-, h⟩ i
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h i
  · have hempty : ∀ x : Fin r ⊕ V → Bool,
        ¬ ((∀ k, k ∉ S → x k = y k) ∧ selectorFormula col G x = true) := by
      rintro x ⟨hxy, hx⟩
      simp only [selectorFormula, decide_eq_true_eq] at hx
      apply hI
      intro u v huv
      have := hx.1 u v huv
      rwa [hxy _ (hinr u), hxy _ (hinr v)] at this
    have hc : cubeSum (selectorFormula col G) S y = false := by
      unfold cubeSum
      rw [decide_eq_false_iff_not]
      intro hodd
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hodd.pos
      exact hempty x (by simpa using hx)
    rw [hc]
    unfold cliqueIndicator
    symm
    rw [decide_eq_false_iff_not]
    exact fun h => hI h.1

theorem part2 (col : V → Fin r) (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → Bool) :
    cliqueIndicator col G y = true ↔
      ∃ s : Fin r → V, (∀ i : Fin r, col (s i) = i) ∧
        (∀ i j : Fin r, i ≠ j → G.Adj (s i) (s j)) ∧ ∀ v : V, y v = true ↔ v ∈ Set.range s := by
  unfold cliqueIndicator
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨hI, hC⟩
    choose s hs hys using hC
    -- at most one selected vertex per colour
    have huniq : ∀ v, y v = true → v = s (col v) := by
      intro v hv
      by_contra hne
      have hinc : Incompatible col G v (s (col v)) := ⟨hne, Or.inl (hs (col v)).symm⟩
      have := hI _ _ hinc
      simp [hv, hys] at this
    refine ⟨s, hs, ?_, ?_⟩
    · intro i j hij
      by_contra hadj
      have hne : s i ≠ s j := fun h => hij (by rw [← hs i, ← hs j, h])
      have hinc : Incompatible col G (s i) (s j) := ⟨hne, Or.inr hadj⟩
      have := hI _ _ hinc
      simp [hys] at this
    · intro v
      constructor
      · intro hv
        exact ⟨col v, (huniq v hv).symm⟩
      · rintro ⟨i, rfl⟩
        exact hys i
  · rintro ⟨s, hs, hadj, hy⟩
    refine ⟨?_, fun i => ⟨s i, hs i, (hy (s i)).mpr ⟨i, rfl⟩⟩⟩
    intro u v ⟨hne, hcase⟩
    by_contra hcon
    simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or,
      Bool.not_eq_false] at hcon
    obtain ⟨i, rfl⟩ := (hy u).mp hcon.1
    obtain ⟨j, rfl⟩ := (hy v).mp hcon.2
    have hij : i ≠ j := fun h => hne (by rw [h])
    rcases hcase with h | h
    · rw [hs, hs] at h
      exact hij h
    · exact h (hadj i j hij)

theorem eq_2 (col : V → Fin r)
    (G : SimpleGraph V) [DecidableRel G.Adj] (_hr : 2 ≤ r) (_hcol : ∀ i : Fin r, ∃ v : V, col v = i) :
    (∀ y : Fin r ⊕ V → Bool,
      cubeSum (selectorFormula col G) (Finset.univ.image (Sum.inl : Fin r → Fin r ⊕ V)) y =
        cliqueIndicator col G (fun v => y (Sum.inr v))) ∧
    (∀ y : V → Bool, cliqueIndicator col G y = true ↔
      ∃ s : Fin r → V, (∀ i : Fin r, col (s i) = i) ∧
        (∀ i j : Fin r, i ≠ j → G.Adj (s i) (s j)) ∧ ∀ v : V, y v = true ↔ v ∈ Set.range s) :=
  ⟨part1 col G, part2 col G⟩

end Eq2Proof

end ParityCubes

open ParityCubes in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (col : V → Fin r)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hr : 2 ≤ r) (hcol : ∀ i : Fin r, ∃ v : V, col v = i) :
    (∀ y : Fin r ⊕ V → Bool,
      cubeSum (selectorFormula col G) (Finset.univ.image (Sum.inl : Fin r → Fin r ⊕ V)) y =
        cliqueIndicator col G (fun v => y (Sum.inr v))) ∧
    (∀ y : V → Bool, cliqueIndicator col G y = true ↔
      ∃ s : Fin r → V, (∀ i : Fin r, col (s i) = i) ∧
        (∀ i j : Fin r, i ≠ j → G.Adj (s i) (s j)) ∧ ∀ v : V, y v = true ↔ v ∈ Set.range s) :=
  Eq2Proof.eq_2 col G hr hcol

