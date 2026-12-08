-- Prove2me | Definitions.hex_44.hex_75.Def_Prove2MeSeparableDerangements
-- name    : Prove2MeSeparableDerangements
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:54:17.041384+00:00
-- url     : https://prove2.me/theorems/447577df-7564-5880-92ce-9796e38e09fc
-- title:
--   The vanishing proportion of separable derangements — definitions
-- statement:
--   A separable permutation has neither pattern 2413 nor pattern 3142 in an increasing selection of positions. The proportion divides the cardinality of the separable permutations with no fixed positions by the number of separable permutations.
-- source:
--   Dougherty-Bliss–Galván–Polley–Shuster, Enumerating separable derangements, Conjectures 14 and 15, https://arxiv.org/html/2608.27583v1#S7

import Mathlib

namespace Prove2MeSeparableDerangements

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def Contains {n k : ℕ} (π : Perm n) (pattern : Fin k → ℕ) : Prop :=
  ∃ pos : Fin k ↪o Fin n, ∀ i j, π (pos i) < π (pos j) ↔ pattern i < pattern j


def Separable {n : ℕ} (π : Perm n) : Prop :=
  ¬ Contains π ![2,4,1,3] ∧ ¬ Contains π ![3,1,4,2]

noncomputable def proportion (n : ℕ) : ℝ := by
  classical
  let sep := (Finset.univ : Finset (Perm n)).filter Separable
  exact ((sep.filter (fun π => ∀ i, π i ≠ i)).card : ℝ) / sep.card

end Prove2MeSeparableDerangements


