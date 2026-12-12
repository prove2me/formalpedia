-- Prove2me | solution 1 for QuantumMarginalMonogamy.universal_i_concurrence_polygon_all_n_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:09:00.863782+00:00
-- url     : https://prove2.me/submissions/40ffe557-7d74-4bce-aff3-08866df23c52

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H
import Theorems.hex_00.hex_7d.Thm_QuantumMarginalMonogamy_subadditivity_list_induction

open QuantumMarginalMonogamy

theorem solution {α : Type}
    (S : List α → Int) (k : α) (rest : List α)
    (h_nil : S [] = 0)
    (h_pair : ∀ (x : α) (xs : List α), S (x :: xs) ≤ S [x] + S xs)
    (h_pure : S [k] = S rest) :
    2 * S [k] ≤ sumList (rest.map (fun x => 2 * S [x])) := by
  have hind : S rest ≤ sumList (rest.map (fun x => S [x])) :=
    subadditivity_list_induction S h_nil h_pair rest
  have hmap : ∀ (l : List α), sumList (l.map (fun x => 2 * S [x])) = 2 * sumList (l.map (fun x => S [x])) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map, sumList]
      omega
  rw [hmap, h_pure]
  omega
