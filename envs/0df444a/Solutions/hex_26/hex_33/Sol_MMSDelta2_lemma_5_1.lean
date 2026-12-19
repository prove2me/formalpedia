-- Prove2me | solution 1 for MMSDelta2.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:40:33.584534+00:00
-- url     : https://prove2.me/submissions/7130fe8c-405f-4e4a-83f6-4befeb1abad0

import Mathlib
import Definitions.hex_e5.hex_18.Def_MMSDelta2_KPW

open MMSDelta2 Finset

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

private abbrev Cell := Fin 5 × Fin 5

private def wt (p : Cell) : ℕ := kpwA p.1 p.2

private def cells : List Cell :=
  [(0, 0), (1, 1), (2, 2), (3, 3), (4, 3), (3, 4), (2, 4), (4, 2), (1, 4), (4, 1),
   (4, 4), (0, 4), (4, 0), (3, 2), (2, 3), (2, 1), (1, 2), (1, 0), (0, 1)]

-- Keep the weight of the unused suffix so that impossible branches terminate early.
private def collect : List Cell → ℕ → ℕ → List (Finset Cell)
  | [], _, k => if k = 0 then [∅] else []
  | p :: ps, total, k =>
    if total < k then [] else
      (if wt p ≤ k then
        (collect ps (total - wt p) (k - wt p)).map (insert p)
       else []) ++ collect ps (total - wt p) k

private lemma complete (ps : List Cell) (hd : ps.Nodup) (X : Finset Cell)
    (hx : X ⊆ ps.toFinset) (total k : ℕ)
    (ht : ∑ p ∈ ps.toFinset, wt p = total) (hk : ∑ p ∈ X, wt p = k) :
    X ∈ collect ps total k := by
  induction ps generalizing X total k with
  | nil =>
    simp at hx
    subst X
    simp at hk
    simp [collect, ← hk]
  | cons p ps ih =>
    have hle : k ≤ total := by rw [← ht, ← hk]; exact sum_le_sum_of_subset hx
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp hd
    rw [List.toFinset_cons, sum_insert (by simpa using hp)] at ht
    have ht' : ∑ a ∈ ps.toFinset, wt a = total - wt p := by omega
    rw [collect, if_neg (not_lt.mpr hle), List.mem_append]
    rw [List.toFinset_cons] at hx
    by_cases h : p ∈ X
    · left
      have he := sum_erase_add X wt h
      rw [if_pos (show wt p ≤ k by omega), List.mem_map]
      refine ⟨X.erase p, ih hps _ ?_ _ _ ht' (by omega), insert_erase h⟩
      intro a ha
      exact (mem_insert.mp (hx (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
    · right
      refine ih hps X ?_ _ _ ht' hk
      intro a ha
      exact (mem_insert.mp (hx ha)).resolve_left (by rintro rfl; exact h ha)

private theorem catalogue (X : Finset Cell) (hx : X ⊆ cells.toFinset)
    (k : ℕ) (hk : ∑ p ∈ X, wt p = k) : X ∈ collect cells (5 * kpwAlpha) k :=
  complete cells (by decide +kernel) X hx _ _ (by decide +kernel) hk

private def bundles : List (Finset Cell) :=
  [{(0, 0), (0, 4), (0, 1)},
    {(0, 0), (4, 0), (1, 0)},
    {(1, 1), (1, 4), (1, 2), (1, 0)},
    {(1, 1), (4, 1), (2, 1), (0, 1)},
    {(1, 1), (0, 4), (4, 0), (1, 0), (0, 1)},
    {(2, 2), (2, 4), (2, 3), (2, 1)},
    {(2, 2), (4, 2), (3, 2), (1, 2)},
    {(2, 2), (1, 4), (4, 1), (2, 1), (1, 2), (1, 0), (0, 1)},
    {(3, 3), (4, 3), (2, 3)},
    {(3, 3), (3, 4), (3, 2)},
    {(3, 3), (2, 4), (4, 2), (3, 2), (2, 3), (2, 1), (1, 2)},
    {(4, 3), (3, 4), (3, 2), (2, 3)},
    {(4, 3), (4, 2), (4, 1), (4, 4), (4, 0)},
    {(3, 4), (2, 4), (1, 4), (4, 4), (0, 4)}]

private lemma units : collect cells (5 * kpwAlpha) kpwAlpha = bundles := by
  decide +kernel

private lemma supportM : kpwMplus = cells.toFinset := by decide +kernel

private lemma scale (X : Finset Cell) :
    ((∑ p ∈ X, wt p : ℕ) : ℚ) = (kpwAlpha : ℚ) * kpwMsum X := by
  have eq : ∀ i j, (kpwA i j : ℚ) = (kpwAlpha : ℚ) * kpwM i j := by decide +kernel
  simp only [kpwMsum, wt, Nat.cast_sum, eq, mul_sum]

private lemma unit_of_M (X : Finset Cell) (hx : X ⊆ kpwMplus) (h : kpwMsum X = 1) :
    X ∈ bundles := by
  rw [supportM] at hx
  rw [← units]
  apply catalogue X hx
  have he := scale X
  rw [h, mul_one] at he
  exact_mod_cast he

private lemma checkBundles (P : Finset Cell → Prop) [DecidablePred P]
    (h : bundles.all (fun B => decide (P B)) = true) : ∀ B ∈ bundles, P B := by
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private lemma small (a : ℚ) (Y : Finset Cell)
    (ht : collect cells (5 * kpwAlpha) (⌊(kpwAlpha : ℚ) * a⌋).toNat = [Y])
    (X : Finset Cell) (hx : X ⊆ kpwMplus) (h : kpwMsum X = a) : X = Y := by
  rw [supportM] at hx
  have he := scale X
  rw [h] at he
  rw [← he, Int.floor_natCast, Int.toNat_natCast] at ht
  exact List.mem_singleton.mp (ht ▸ catalogue X hx _ rfl : X ∈ [Y])

private def flags (X : Finset Cell) (i : Fin 5) : Fin 5 → Bool :=
  ![decide ((i, 4) ∈ X),
    decide ((4, i) ∈ X),
    decide ((∀ h : Fin 5, h < i → (h, 4) ∈ X) ∧ (4, 4) ∈ X),
    decide ((∀ h : Fin 5, h < i → (4, h) ∈ X) ∧ (4, 4) ∈ X),
    decide (∃ j k : Fin 5, j < i ∧ k < i ∧ (j, 4) ∈ X ∧ (4, k) ∈ X)]

private lemma one_flag : ∀ X ∈ bundles, ∀ i : Fin 5, i ≠ 4 → (i,i) ∈ X →
    ∃ t, ∀ s, flags X i s = true ↔ s = t := by
  apply checkBundles
  decide +kernel

theorem solution :
    (∀ i j, 0 ≤ kpwM i j ∧ ((kpwS i j ≠ 0 ∨ kpwT i j ≠ 0) → 0 < kpwM i j)) ∧
    (∀ i j, |kpwM i j - kpwS i j| < 1 / 640) ∧
    (∀ i, ∑ j, kpwM i j = 1) ∧ (∀ j, ∑ i, kpwM i j = 1) ∧
    (∀ i : Fin 5, i ≠ 4 → ∀ X ⊆ kpwMplus, (i, i) ∈ X → kpwMsum X = 1 →
      ∃! t : Fin 5, (![(i, 4) ∈ X,
        (4, i) ∈ X,
        (∀ h : Fin 5, h < i → (h, 4) ∈ X) ∧ (4, 4) ∈ X,
        (∀ h : Fin 5, h < i → (4, h) ∈ X) ∧ (4, 4) ∈ X,
        ∃ j k : Fin 5, j < i ∧ k < i ∧ (j, 4) ∈ X ∧ (4, k) ∈ X] : Fin 5 → Prop) t) ∧
    (∀ k : Fin 3, ∀ X ⊆ kpwMplus, kpwMsum X = kpwR k →
      X = (![{(0, 1)}, {(1, 0), (1, 2)}, {(2, 1), (2, 3)}] : Fin 3 → Finset (Fin 5 × Fin 5)) k) ∧
    (∀ k : Fin 3, ∀ X ⊆ kpwMplus, kpwMsum X = kpwC k →
      X = (![{(1, 0)}, {(0, 1), (2, 1)}, {(1, 2), (3, 2)}] : Fin 3 → Finset (Fin 5 × Fin 5)) k) ∧
    (∀ X ⊆ kpwMplus, kpwMsum X = kpwX → X = {(2, 3)}) ∧
    (∀ X ⊆ kpwMplus, kpwMsum X = kpwY → X = {(3, 2)}) := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i hi X hx hd h
    obtain ⟨t, ht⟩ := one_flag X (unit_of_M X hx h) i hi hd
    have eq (s : Fin 5) : (![(i, 4) ∈ X,
        (4, i) ∈ X,
        (∀ h : Fin 5, h < i → (h, 4) ∈ X) ∧ (4, 4) ∈ X,
        (∀ h : Fin 5, h < i → (4, h) ∈ X) ∧ (4, 4) ∈ X,
        ∃ j k : Fin 5, j < i ∧ k < i ∧ (j, 4) ∈ X ∧ (4, k) ∈ X] : Fin 5 → Prop) s ↔ flags X i s = true := by
      fin_cases s <;> simp [flags]
    exact ⟨t, (eq t).mpr ((ht t).mpr rfl), fun s hs => (ht s).mp ((eq s).mp hs)⟩
  · intro k
    fin_cases k <;> apply small <;> decide +kernel
  · intro k
    fin_cases k <;> apply small <;> decide +kernel
  · apply small; decide +kernel
  · apply small; decide +kernel
