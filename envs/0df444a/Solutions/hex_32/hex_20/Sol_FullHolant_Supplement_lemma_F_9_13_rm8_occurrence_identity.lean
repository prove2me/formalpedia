-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_13_rm8_occurrence_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:50:57.761983+00:00
-- url     : https://prove2.me/submissions/cab5948b-8726-4a13-8384-a8e0594019f0

import Mathlib

set_option autoImplicit false

theorem allBool8 (P : (Fin 8 → Bool) → Prop)
    (h : ∀ y0 y1 y2 y3 y4 y5 y6 y7 : Bool, P ![y0, y1, y2, y3, y4, y5, y6, y7]) : ∀ y, P y := by
  intro y
  have : y = ![y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7] := by
    funext i; fin_cases i <;> rfl
  rw [this]; exact h _ _ _ _ _ _ _ _

theorem rm_fast : ∀ x : Fin 8 → Bool,
      (∃ a : Bool, ∃ w : Fin 8, x = fun t : Fin 8 =>
        a ^^ ((w.val.testBit 0 && t.val.testBit 0) ^^
          (w.val.testBit 1 && t.val.testBit 1) ^^ (w.val.testBit 2 && t.val.testBit 2))) ↔
      (x 3 = (x 0 ^^ x 1 ^^ x 2) ∧ x 5 = (x 0 ^^ x 1 ^^ x 4) ∧ x 6 = (x 0 ^^ x 2 ^^ x 4) ∧
        x 7 = (x 1 ^^ x 2 ^^ x 4)) := by
  apply allBool8
  decide +kernel

theorem occ_0 :
    ∀ p q : Fin 8, p < q → ∀ y : Fin 8 → Bool,
      (∑ u : Bool, ∑ v : Bool, ((fun u v => if u = v then 1 else 0) : Bool → Bool → ℤ) u v *
        (if ∃ a : Bool, ∃ w : Fin 8,
            Function.update (Function.update y p u) q v = fun t : Fin 8 =>
              a ^^ ((w.val.testBit 0 && t.val.testBit 0) ^^
                (w.val.testBit 1 && t.val.testBit 1) ^^ (w.val.testBit 2 && t.val.testBit 2))
          then 1 else 0)) =
      ∏ t ∈ Finset.univ.filter (fun t : Fin 8 => t ≠ p ∧ t ≠ q ∧ t < t ^^^ (p ^^^ q)),
        ((fun u v => if u = v then 1 else 0) : Bool → Bool → ℤ) (y t) (y (t ^^^ (p ^^^ q))) := by
  intro p q hpq y
  simp only [rm_fast, Fintype.sum_bool, Finset.prod_filter, Fin.prod_univ_eight]
  revert y
  apply allBool8
  revert hpq; revert q; revert p
  decide +kernel

theorem occ_1 :
    ∀ p q : Fin 8, p < q → ∀ y : Fin 8 → Bool,
      (∑ u : Bool, ∑ v : Bool, ((fun u v => if u = v then 0 else 1) : Bool → Bool → ℤ) u v *
        (if ∃ a : Bool, ∃ w : Fin 8,
            Function.update (Function.update y p u) q v = fun t : Fin 8 =>
              a ^^ ((w.val.testBit 0 && t.val.testBit 0) ^^
                (w.val.testBit 1 && t.val.testBit 1) ^^ (w.val.testBit 2 && t.val.testBit 2))
          then 1 else 0)) =
      ∏ t ∈ Finset.univ.filter (fun t : Fin 8 => t ≠ p ∧ t ≠ q ∧ t < t ^^^ (p ^^^ q)),
        ((fun u v => if u = v then 0 else 1) : Bool → Bool → ℤ) (y t) (y (t ^^^ (p ^^^ q))) := by
  intro p q hpq y
  simp only [rm_fast, Fintype.sum_bool, Finset.prod_filter, Fin.prod_univ_eight]
  revert y
  apply allBool8
  revert hpq; revert q; revert p
  decide +kernel

theorem occ_2 :
    ∀ p q : Fin 8, p < q → ∀ y : Fin 8 → Bool,
      (∑ u : Bool, ∑ v : Bool, ((fun u v => if u = v then 0 else if u then -1 else 1) : Bool → Bool → ℤ) u v *
        (if ∃ a : Bool, ∃ w : Fin 8,
            Function.update (Function.update y p u) q v = fun t : Fin 8 =>
              a ^^ ((w.val.testBit 0 && t.val.testBit 0) ^^
                (w.val.testBit 1 && t.val.testBit 1) ^^ (w.val.testBit 2 && t.val.testBit 2))
          then 1 else 0)) =
      ∏ t ∈ Finset.univ.filter (fun t : Fin 8 => t ≠ p ∧ t ≠ q ∧ t < t ^^^ (p ^^^ q)),
        ((fun u v => if u = v then 0 else if u then -1 else 1) : Bool → Bool → ℤ) (y t) (y (t ^^^ (p ^^^ q))) := by
  intro p q hpq y
  simp only [rm_fast, Fintype.sum_bool, Finset.prod_filter, Fin.prod_univ_eight]
  revert y
  apply allBool8
  revert hpq; revert q; revert p
  decide +kernel

theorem occ_3 :
    ∀ p q : Fin 8, p < q → ∀ y : Fin 8 → Bool,
      (∑ u : Bool, ∑ v : Bool, ((fun u v => if u = v then (if u then -1 else 1) else 0) : Bool → Bool → ℤ) u v *
        (if ∃ a : Bool, ∃ w : Fin 8,
            Function.update (Function.update y p u) q v = fun t : Fin 8 =>
              a ^^ ((w.val.testBit 0 && t.val.testBit 0) ^^
                (w.val.testBit 1 && t.val.testBit 1) ^^ (w.val.testBit 2 && t.val.testBit 2))
          then 1 else 0)) =
      ∏ t ∈ Finset.univ.filter (fun t : Fin 8 => t ≠ p ∧ t ≠ q ∧ t < t ^^^ (p ^^^ q)),
        ((fun u v => if u = v then (if u then -1 else 1) else 0) : Bool → Bool → ℤ) (y t) (y (t ^^^ (p ^^^ q))) := by
  intro p q hpq y
  simp only [rm_fast, Fintype.sum_bool, Finset.prod_filter, Fin.prod_univ_eight]
  revert y
  apply allBool8
  revert hpq; revert q; revert p
  decide +kernel

theorem solution :
    ∀ b : Bool → Bool → ℤ,
      (b = (fun u v => if u = v then 1 else 0) ∨
       b = (fun u v => if u = v then 0 else 1) ∨
       b = (fun u v => if u = v then 0 else if u then -1 else 1) ∨
       b = (fun u v => if u = v then (if u then -1 else 1) else 0)) →
    ∀ p q : Fin 8, p < q → ∀ y : Fin 8 → Bool,
      (∑ u : Bool, ∑ v : Bool, b u v *
        (if ∃ a : Bool, ∃ w : Fin 8,
            Function.update (Function.update y p u) q v = fun t : Fin 8 =>
              a ^^ ((w.val.testBit 0 && t.val.testBit 0) ^^
                (w.val.testBit 1 && t.val.testBit 1) ^^ (w.val.testBit 2 && t.val.testBit 2))
          then 1 else 0)) =
      ∏ t ∈ Finset.univ.filter (fun t : Fin 8 => t ≠ p ∧ t ≠ q ∧ t < t ^^^ (p ^^^ q)),
        b (y t) (y (t ^^^ (p ^^^ q))) := by
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact occ_0
  · exact occ_1
  · exact occ_2
  · exact occ_3
