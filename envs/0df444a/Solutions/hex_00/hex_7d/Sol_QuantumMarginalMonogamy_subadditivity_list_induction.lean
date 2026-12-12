-- Prove2me | solution 1 for QuantumMarginalMonogamy.subadditivity_list_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:08:49.271881+00:00
-- url     : https://prove2.me/submissions/01b73872-ca60-4897-bde1-eef63d6f10da

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution {α : Type}
    (S : List α → Int) (h_nil : S [] = 0)
    (h_pair : ∀ (x : α) (xs : List α), S (x :: xs) ≤ S [x] + S xs) :
    ∀ (l : List α), S l ≤ sumList (l.map (fun x => S [x]))
  | [] => by simp [sumList, h_nil]
  | x :: xs => by
    simp only [List.map, sumList]
    have hstep := h_pair x xs
    have ih := solution S h_nil h_pair xs
    omega
