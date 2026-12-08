-- Prove2me | Definitions.hex_b1.hex_99.Def_Prove2MeFixedPerimeter
-- name    : Prove2MeFixedPerimeter
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:55.089589+00:00
-- url     : https://prove2.me/theorems/b1995885-f11c-58b6-b0b2-c19e5b445e11
-- title:
--   McCrea’s unique crossover for fixed-perimeter partition statistics — definitions
-- statement:
--   Represent partitions of perimeter n by multiplicities of part sizes 1 through n, each at most n. The perimeter is the largest occurring part plus the total multiplicity minus one. FD counts distinct sizes occurring at least k times; FO counts distinct occurring sizes divisible by k.
-- source:
--   Marcus McCrea, Fixed-Perimeter Franklin Statistics and an Eventual Inequality, Conjecture 9.2, https://arxiv.org/abs/2609.12005v2

import Mathlib

namespace Prove2MeFixedPerimeter

abbrev Multiplicities (n : ℕ) := Fin n → Fin (n+1)

def perimeter {n : ℕ} (p : Multiplicities n) : ℕ :=
  let maxima := (Finset.univ : Finset (Fin n)).filter (fun i => 0 < (p i).val)
  maxima.sup (fun i => i.val+1) + (∑ i, (p i).val) - 1

def countD (j k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Multiplicities n)).filter (fun p =>
    (∃ i, 0 < (p i).val) ∧ perimeter p = n ∧
    ((Finset.univ : Finset (Fin n)).filter
      (fun i => 0 < (p i).val ∧ k ≤ (p i).val)).card = j)).card

def countO (j k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Multiplicities n)).filter (fun p =>
    (∃ i, 0 < (p i).val) ∧ perimeter p = n ∧
    ((Finset.univ : Finset (Fin n)).filter
      (fun i => 0 < (p i).val ∧ k ∣ (i.val+1))).card = j)).card

end Prove2MeFixedPerimeter


