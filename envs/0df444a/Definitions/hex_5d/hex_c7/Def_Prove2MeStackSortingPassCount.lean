-- Prove2me | Definitions.hex_5d.hex_c7.Def_Prove2MeStackSortingPassCount
-- name    : Prove2MeStackSortingPassCount
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:15:32.419491+00:00
-- url     : https://prove2.me/theorems/5dc7b34f-b3ba-5e72-9cb0-6eaa4cbf28e7
-- title:
--   Claesson–Dukes–Steingrímsson’s exact count of near-maximal stack-sorting passes — definitions
-- statement:
--   A new entry pops smaller entries from the top until it can be pushed. Remaining entries are popped at the end. The map fixes the increasing list, so being sorted after the stated number of passes is equivalent to being sorted by then.
-- source:
--   Claesson, Dukes and Steingrímsson, Permutations sortable by n−4 passes through a stack, Conjecture 2.4, https://arxiv.org/abs/0812.0143v2

import Mathlib

namespace Prove2MeStackSortingPassCount

def accept (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([x], [])
  | y :: remaining =>
      if y < x then
        let (newStack, popped) := accept x remaining
        (newStack, y :: popped)
      else (x :: y :: remaining, [])

def west (input : List ℕ) : List ℕ :=
  let (stack, output) := input.foldl (fun (stack, output) x =>
    let (newStack, popped) := accept x stack
    (newStack, output ++ popped)) ([], [])
  output ++ stack

noncomputable def sortedCount (n passes : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    (west^[passes]) (List.ofFn (fun i => (σ i).val + 1)) = (List.range n).map (· + 1))).card

def countPolynomial (n : ℤ) : ℤ :=
  60*n^5 - 600*n^4 + 506*n^3 + 11241*n^2 - 38369*n + 34236

end Prove2MeStackSortingPassCount


