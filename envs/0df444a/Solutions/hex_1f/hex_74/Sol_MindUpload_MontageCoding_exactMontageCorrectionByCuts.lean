-- Prove2me | solution 1 for MindUpload.MontageCoding.exactMontageCorrectionByCuts
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-15T02:09:37.452159+00:00
-- url     : https://prove2.me/submissions/f7986d7a-eee9-41e9-b3fe-13a85cc93b7c

import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic

theorem solution
    {V E : Type} [Fintype E] [DecidableEq E] (s t : E → V) (k : ℕ) :
    let reading : (V → ℤ) → E → ℤ := fun x i => x (s i) - x (t i)
    let errors : (E → ℤ) → (E → ℤ) → Finset E :=
      fun f g => Finset.univ.filter (fun i => f i ≠ g i)
    let crossing : (V → Bool) → Finset E :=
      fun side => Finset.univ.filter (fun i => side (s i) ≠ side (t i))
    (∀ (r : E → ℤ) (x y : V → ℤ),
      (errors (reading x) r).card ≤ k →
      (errors (reading y) r).card ≤ k →
      ∀ a b : V, x a - x b = y a - y b) ↔
    (∀ side : V → Bool, (∃ a b : V, side a ≠ side b) →
      2*k < (crossing side).card) := by

  classical
  dsimp only
  constructor
  · intro h side hnon
    by_contra hnot
    have hcut := Nat.le_of_not_gt hnot
    let f : V → ℤ := fun v => if side v then 1 else 0
    let D : Finset E := Finset.univ.filter (fun i => side (s i) ≠ side (t i))
    obtain ⟨P, hPD, hP⟩ := Finset.exists_subset_card_eq
      (s := D) (n := min k D.card) (min_le_right _ _)
    let r : E → ℤ := fun i => if i ∈ P then f (s i) - f (t i) else 0
    have hmem (i : E) : i ∈ D ↔ f (s i) - f (t i) ≠ 0 := by
      cases hs : side (s i) <;> cases ht : side (t i) <;> simp [D, f, hs, ht]
    have h₁ : (Finset.univ.filter (fun i => (0 : ℤ) ≠ r i)).card ≤ k := by
      apply (Finset.card_le_card (s := Finset.univ.filter _) (t := P) ?_).trans
      · simpa [hP] using min_le_left k D.card
      · intro i hi
        by_contra hn
        simpa [r, hn] using hi
    have h₂ : (Finset.univ.filter (fun i => f (s i) - f (t i) ≠ r i)).card ≤ k := by
      apply (Finset.card_le_card (s := Finset.univ.filter _) (t := D \ P) ?_).trans
      · rw [Finset.card_sdiff_of_subset hPD, hP]
        change D.card ≤ 2 * k at hcut
        omega
      · intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        by_cases hp : i ∈ P
        · simp [r, hp] at hi'
        · exact Finset.mem_sdiff.mpr ⟨(hmem i).mpr (by simpa [r, hp] using hi'), hp⟩
    obtain ⟨a,b,hab⟩ := hnon
    have he := h r (fun _ => 0) f (by simpa using h₁) h₂ a b
    cases ha : side a <;> cases hb : side b <;> simp_all [f]
  · intro h r x y hx hy a b
    by_contra hab
    let side : V → Bool := fun v => decide (x v - y v = x a - y a)
    have hs : side a ≠ side b := by
      have hne : x b - y b ≠ x a - y a := by omega
      simp [side, hne]
    have hle : (Finset.univ.filter (fun i => side (s i) ≠ side (t i))).card ≤ 2*k := by
      let X : Finset E := Finset.univ.filter (fun i => x (s i) - x (t i) ≠ r i)
      let Y : Finset E := Finset.univ.filter (fun i => y (s i) - y (t i) ≠ r i)
      calc
        _ ≤ (X ∪ Y).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_union, X, Y, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_contra hn
          have ⟨hx', hy'⟩ := not_or.mp hn
          have ex := not_ne_iff.mp hx'
          have ey := not_ne_iff.mp hy'
          have he : x (s i) - y (s i) = x (t i) - y (t i) := by omega
          exact hi (by simp [side, he])
        _ ≤ X.card + Y.card := Finset.card_union_le _ _
        _ ≤ 2*k := by
          change X.card ≤ k at hx
          change Y.card ≤ k at hy
          omega
    exact (not_lt_of_ge hle) (h side ⟨a,b,hs⟩)
