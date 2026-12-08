-- Prove2me | Definitions.hex_ab.hex_e9.Def_Prove2MeChernThreeStatisticEquidistribution
-- name    : Prove2MeChernThreeStatisticEquidistribution
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:11:50.541813+00:00
-- url     : https://prove2.me/theorems/abe9caeb-c24e-5824-8ff6-94f8670d7fa8
-- title:
--   Chern–Fu–Lin left minima positions, right maxima and inverse descents — definitions
-- statement:
--   Containment uses increasing positions and relative order. Left-to-right minima retain their actual positions, while right-to-left maxima and inverse descents are counted.
-- source:
--   Chern, Fu and Lin, Conjecture 6.1, https://arxiv.org/html/2209.12137#S6

import Mathlib

namespace Prove2MeChernThreeStatisticEquidistribution

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def Contains {n k : ℕ} (p : Perm n) (pattern : Fin k → ℕ) : Prop :=
  ∃ pos : Fin k ↪o Fin n, ∀ i j, p (pos i) < p (pos j) ↔ pattern i < pattern j

noncomputable def leftMinima {n : ℕ} (p : Perm n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => ∀ j, j < i → p i < p j)

noncomputable def countRightMaxima {n : ℕ} (p : Perm n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => ∀ j, i < j → p j < p i)).card

noncomputable def inverseDescents {n : ℕ} (p : Perm n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun ij : Fin n × Fin n =>
    ij.2.val = ij.1.val+1 ∧ p.symm ij.2 < p.symm ij.1)).card

noncomputable def fibreCount (n : ℕ) (pattern : Fin 4 → ℕ)
    (positions : Finset (Fin n)) (r d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm n =>
    ¬ Contains p pattern ∧ ¬ Contains p ![4,2,1,5,3] ∧ ¬ Contains p ![2,4,1,5,3] ∧
    leftMinima p = positions ∧ countRightMaxima p = r ∧ inverseDescents p = d)).card

end Prove2MeChernThreeStatisticEquidistribution


