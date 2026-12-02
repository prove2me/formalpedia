-- Prove2me | Definitions.hex_ae.hex_4d.Def_Prove2MeJointEulerian
-- name    : Prove2MeJointEulerian
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-02T05:06:16.712699+00:00
-- url     : https://prove2.me/theorems/ae4d13ce-286d-5a19-82ab-3865ea33380f
-- title:
--   Chern–Fu–Lin joint descent and inverse-descent equidistribution — definitions
-- statement:
--   A pattern occurs if an increasing choice of positions preserves every strict value comparison of the pattern. The two class predicates exclude the six listed patterns in their corresponding triples. The statistics count adjacent strictly decreasing or increasing values for a permutation and its inverse.
-- source:
--   Chern–Fu–Lin, arXiv:2209.12137, Conjecture 6.2, https://arxiv.org/html/2209.12137#S6

import Mathlib

namespace Prove2MeJointEulerian

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def Contains {n k : ℕ} (π : Perm n) (pattern : Fin k → ℕ) : Prop :=
  ∃ pos : Fin k ↪o Fin n, ∀ i j, π (pos i) < π (pos j) ↔ pattern i < pattern j

def AvoidsX {n : ℕ} (π : Perm n) : Prop :=
  ¬ Contains π ![2,1,3,4] ∧ ¬ Contains π ![4,2,1,5,3] ∧ ¬ Contains π ![2,4,1,5,3]

def AvoidsY {n : ℕ} (π : Perm n) : Prop :=
  ¬ Contains π ![2,1,4,3] ∧ ¬ Contains π ![4,2,1,3,5] ∧ ¬ Contains π ![2,4,1,3,5]

noncomputable def steps {n : ℕ} (π : Perm n) (rel : Fin n → Fin n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Fin n × Fin n =>
    p.2.val = p.1.val+1 ∧ rel (π p.1) (π p.2))).card

noncomputable def countX (n d e : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Perm n)).filter (fun π =>
    AvoidsX π ∧ steps π (· > ·) = d ∧ steps π.symm (· > ·) = e)).card

noncomputable def countY (n d e : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Perm n)).filter (fun π =>
    AvoidsY π ∧ steps π (· < ·) = d ∧ steps π.symm (· < ·) = e)).card

end Prove2MeJointEulerian


