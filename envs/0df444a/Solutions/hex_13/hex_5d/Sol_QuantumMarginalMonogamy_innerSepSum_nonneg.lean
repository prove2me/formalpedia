-- Prove2me | solution 1 for QuantumMarginalMonogamy.innerSepSum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:10:30.312453+00:00
-- url     : https://prove2.me/submissions/223f3fb7-7702-4441-baf9-574806c60942

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (pk : Int) (k : Nat) (overlapB asymAC : Nat → Nat → Int) (xs : List (Int × Nat))
    (hpk : 0 ≤ pk)
    (hxs : ∀ e ∈ xs, 0 ≤ e.1)
    (hB : ∀ i j, 0 ≤ overlapB i j)
    (hAC : ∀ i j, 0 ≤ asymAC i j) :
    0 ≤ innerSepSum pk k overlapB asymAC xs := by
  induction xs with
  | nil => simp [innerSepSum]
  | cons hd tl ih =>
    simp only [innerSepSum]
    have hpl : 0 ≤ hd.1 := hxs hd (List.mem_cons_self ..)
    have htl : 0 ≤ innerSepSum pk k overlapB asymAC tl :=
      ih (fun e he => hxs e (List.mem_cons_of_mem hd he))
    have h1 : 0 ≤ pk * hd.1 := Int.mul_nonneg hpk hpl
    have h2 : 0 ≤ overlapB k hd.2 * asymAC k hd.2 := Int.mul_nonneg (hB k hd.2) (hAC k hd.2)
    have h3 : pk * hd.1 * overlapB k hd.2 * asymAC k hd.2 = (pk * hd.1) * (overlapB k hd.2 * asymAC k hd.2) := by
      grind
    have hterm : 0 ≤ pk * hd.1 * overlapB k hd.2 * asymAC k hd.2 := by
      rw [h3]; exact Int.mul_nonneg h1 h2
    omega
