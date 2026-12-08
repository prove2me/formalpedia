-- Prove2me | Definitions.hex_f3.hex_d7.Def_Prove2MeLassalleStrictLogConcavity
-- name    : Prove2MeLassalleStrictLogConcavity
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:21:54.878575+00:00
-- url     : https://prove2.me/theorems/f3d770a2-a36e-5a51-a1d5-91f1e1df77d2
-- title:
--   Defant–Engen–Miller strict log-concavity of the Lassalle refinement — definitions
-- statement:
--   West’s stack pops smaller items before a larger incoming item, then empties the stack at the end. Fertility is the number of permutations with the given output under one pass. The row filters by first label and fertility exactly one.
-- source:
--   Defant, Engen and Miller, Stack-Sorting, Set Partitions, and Lassalle’s Sequence, Conjecture 7.1, https://arxiv.org/pdf/1809.01340#page=18

import Mathlib

namespace Prove2MeLassalleStrictLogConcavity

def accept (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([x], [])
  | y :: tail =>
    if y < x then
      let (s, popped) := accept x tail
      (s, y :: popped)
    else (x :: y :: tail, [])

def west (input : List ℕ) : List ℕ :=
  let (stack, output) := input.foldl (fun (s,o) x =>
    let (t,popped) := accept x s
    (t,o++popped)) ([],[])
  output ++ stack

def word {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn (fun i => (p i).val+1)

noncomputable def fertility {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun q : Equiv.Perm (Fin n) => west (word q)=word p)).card

noncomputable def row (k j : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Equiv.Perm (Fin (2*k+1)) =>
    (p ⟨0,by omega⟩).val+1 = j ∧ fertility p = 1)).card

end Prove2MeLassalleStrictLogConcavity


