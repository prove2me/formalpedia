-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_13_rm8_occurrence_all_orientations
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:16:35.849789+00:00
-- url     : https://prove2.me/submissions/1aebe7a6-09bc-44f0-af0c-d9a99904880e

import Theorems.hex_32.hex_20.Thm_FullHolant_Supplement_lemma_F_9_13_rm8_occurrence_identity

set_option autoImplicit false

open FullHolant.Supplement

theorem fin8_xor_comm (p q : Fin 8) : p ^^^ q = q ^^^ p := by
  revert p q; decide

theorem card_pairs : ∀ p q : Fin 8, p ≠ q →
    (Finset.univ.filter (fun t : Fin 8 => t ≠ p ∧ t ≠ q ∧ t < t ^^^ (p ^^^ q))).card = 3 := by
  decide

theorem solution :
    ∀ b : Bool → Bool → ℤ,
      (b = (fun u v => if u = v then 1 else 0) ∨
       b = (fun u v => if u = v then 0 else 1) ∨
       b = (fun u v => if u = v then 0 else if u then -1 else 1) ∨
       b = (fun u v => if u = v then (if u then -1 else 1) else 0)) →
    ∀ p q : Fin 8, p ≠ q → ∀ y : Fin 8 → Bool,
      (∑ u : Bool, ∑ v : Bool, b u v *
        (if ∃ a : Bool, ∃ w : Fin 8,
            Function.update (Function.update y p u) q v = fun t : Fin 8 =>
              a ^^ ((w.val.testBit 0 && t.val.testBit 0) ^^
                (w.val.testBit 1 && t.val.testBit 1) ^^ (w.val.testBit 2 && t.val.testBit 2))
          then 1 else 0)) =
      ∏ t ∈ Finset.univ.filter (fun t : Fin 8 => t ≠ p ∧ t ≠ q ∧ t < t ^^^ (p ^^^ q)),
        (if p < q then b (y t) (y (t ^^^ (p ^^^ q))) else b (y (t ^^^ (p ^^^ q))) (y t)) := by
  intro b hb p q hpq y
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hr := lemma_F_9_13_rm8_occurrence_identity b hb p q hlt y
    rw [hr]
    refine Finset.prod_congr rfl (fun t _ => ?_)
    rw [if_pos hlt]
  · -- reverse orientation: commute the two updates and swap the sums
    have hnlt : ¬ p < q := not_lt.mpr (le_of_lt hgt)
    have hcomm : ∀ u v : Bool, Function.update (Function.update y p u) q v =
        Function.update (Function.update y q v) p u := fun u v =>
      Function.update_comm hpq u v y
    simp only [hcomm]
    rw [Finset.sum_comm]
    have hS : (Finset.univ.filter (fun t : Fin 8 => t ≠ p ∧ t ≠ q ∧ t < t ^^^ (p ^^^ q))) =
        Finset.univ.filter (fun t : Fin 8 => t ≠ q ∧ t ≠ p ∧ t < t ^^^ (q ^^^ p)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fin8_xor_comm p q]
      tauto
    have hcard := card_pairs p q hpq
    -- transpose relation `b u v = ε * c v u` with `c` a listed Bell signature
    have key : ∀ (c : Bool → Bool → ℤ) (ε : ℤ),
        (c = (fun u v => if u = v then 1 else 0) ∨
         c = (fun u v => if u = v then 0 else 1) ∨
         c = (fun u v => if u = v then 0 else if u then -1 else 1) ∨
         c = (fun u v => if u = v then (if u then -1 else 1) else 0)) →
        ε ^ 3 = ε → (∀ u v, b u v = ε * c v u) →
        (∑ v : Bool, ∑ u : Bool, b u v *
          (if ∃ a : Bool, ∃ w : Fin 8,
              Function.update (Function.update y q v) p u = fun t : Fin 8 =>
                a ^^ ((w.val.testBit 0 && t.val.testBit 0) ^^
                  (w.val.testBit 1 && t.val.testBit 1) ^^ (w.val.testBit 2 && t.val.testBit 2))
            then 1 else 0)) =
        ∏ t ∈ Finset.univ.filter (fun t : Fin 8 => t ≠ p ∧ t ≠ q ∧ t < t ^^^ (p ^^^ q)),
          (if p < q then b (y t) (y (t ^^^ (p ^^^ q))) else b (y (t ^^^ (p ^^^ q))) (y t)) := by
      intro c ε hc hε hbc
      have hr := lemma_F_9_13_rm8_occurrence_identity c hc q p hgt y
      simp only [hbc, mul_assoc, ← Finset.mul_sum]
      rw [hr, ← hS]
      simp only [if_neg hnlt]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, hε]
      congr 1
      refine Finset.prod_congr rfl (fun t _ => ?_)
      rw [fin8_xor_comm q p]
    rcases hb with rfl | rfl | rfl | rfl
    · exact key _ 1 (Or.inl rfl) (by norm_num) (fun u v => by cases u <;> cases v <;> rfl)
    · exact key _ 1 (Or.inr (Or.inl rfl)) (by norm_num)
        (fun u v => by cases u <;> cases v <;> rfl)
    · exact key _ (-1) (Or.inr (Or.inr (Or.inl rfl))) (by norm_num)
        (fun u v => by cases u <;> cases v <;> rfl)
    · exact key _ 1 (Or.inr (Or.inr (Or.inr rfl))) (by norm_num)
        (fun u v => by cases u <;> cases v <;> rfl)
