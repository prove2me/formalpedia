-- Prove2me | Definitions.hex_5b.hex_eb.Def_Prove2MeAlexanderssonFussCatalanSimpleRoots
-- name    : Prove2MeAlexanderssonFussCatalanSimpleRoots
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:56:18.842695+00:00
-- url     : https://prove2.me/theorems/5beb5b0a-9b88-5478-b94b-8061d5db1345
-- title:
--   Exact simple-root count for the refined Fuss–Dyck enumerator — definitions
-- statement:
--   True is a north step and false is an east step. Every prefix stays on or above the diagonal by having at most m times as many east steps as north steps. The polynomial selects words with the given exact NE count and weights them by the number of contiguous NNE patterns.
-- source:
--   Per Alexandersson, refined Fuss–Catalan question and the later exact simple-root count, https://www.symmetricfunctions.com/realRootedOpenProblems.htm

import Mathlib

namespace Prove2MeAlexanderssonFussCatalanSimpleRoots

def IsDyck (m n : ℕ) (w : List Bool) : Prop :=
  w.count true=n ∧ w.count false=m*n ∧
  ∀ j : ℕ, j ≤ w.length → (w.take j).count false ≤ m*(w.take j).count true

def occurrences (pattern w : List Bool) : ℕ :=
  ((List.range (w.length+1-pattern.length)).filter
    (fun i => ((w.drop i).take pattern.length)=pattern)).length

noncomputable def enumerator (m n k : ℕ) : Polynomial ℝ := by
  classical
  exact ∑ a : Fin (n+m*n) → Bool,
    let w := List.ofFn a
    if IsDyck m n w ∧ occurrences [true,false] w=k then
      Polynomial.X^(occurrences [true,true,false] w) else 0

end Prove2MeAlexanderssonFussCatalanSimpleRoots


