-- Prove2me | Definitions.hex_50.hex_68.Def_Prove2MeMalek
-- name    : Prove2MeMalek
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:52:14.421545+00:00
-- url     : https://prove2.me/theorems/50682fb9-3778-53da-a00f-e1959e328441
-- title:
--   Malek’s negative-transform inequality for every subpermanent degree — definitions
-- statement:
--   Doubly stochastic matrices are nonnegative and have unit row and column sums. The subpermanent sum takes all pairs of k-element row and column choices. The endpoint transform replaces each entry a by (1−a)/(n−1).
-- source:
--   M. Malek’s endpoint conjecture; Cheon and Wanless, permanents survey, §5, p. 324; Minc Conjecture 3 discussion, https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf

import Mathlib

namespace Prove2MeMalek

def DoublyStochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)

abbrev Index (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

noncomputable def subpermanents {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  ∑ s : Index n k, ∑ t : Index n k, Matrix.permanent (fun (i j : Fin k) =>
    A (s.val.orderIsoOfFin s.property i) (t.val.orderIsoOfFin t.property j))

noncomputable def negativeTransform {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (1 - A i j) / ((n : ℝ)-1)

end Prove2MeMalek


