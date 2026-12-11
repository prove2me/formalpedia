-- Prove2me | solution 1 for QuantumKExtendibility.listSumSq_cons
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:28:16.774818+00:00
-- url     : https://prove2.me/submissions/5ccee3cd-f4a8-42e1-a905-66ad2bde9c46

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (a : Int) (xs : List Int) :
    listSumSq (a :: xs) = a * a + listSumSq xs := by
  have hgen : ∀ (l : List Int) (init : Int),
      l.foldl (fun acc x => acc + x * x) init = init + l.foldl (fun acc x => acc + x * x) 0 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x rest ih =>
      intro init
      simp only [List.foldl]
      rw [ih (init + x * x), ih (0 + x * x)]
      omega
  unfold listSumSq
  simp only [List.foldl]
  rw [hgen xs (0 + a * a)]
  omega
