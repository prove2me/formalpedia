-- Prove2me | Definitions.hex_1b.hex_1e.Def_Prove2MePermanentFace
-- name    : Prove2MePermanentFace
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:53:08.521991+00:00
-- url     : https://prove2.me/theorems/1b1e90ce-b0b2-5ee0-b6f2-89841dfac154
-- title:
--   Pula–Song–Wanless permanent-minimizer threshold and equality — definitions
-- statement:
--   The face consists of doubly stochastic matrices with zero entries at off-diagonal positions of the top-left n-by-n block. The candidate minimizer uses (n−m)/n on that diagonal, 1/n on both rectangular off-diagonal blocks, and zero on the bottom-right m-by-m block.
-- source:
--   Pula–Song–Wanless, Minimum permanents on two faces of the polytope of doubly stochastic matrices, Conjecture 2.1, https://cs.du.edu/~mathfiles/preprints/nsm-math-preprint-1022.pdf

import Mathlib

namespace Prove2MePermanentFace

def DoublyStochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)

def Allowed {k : ℕ} (n : ℕ) (i j : Fin k) : Prop :=
  n ≤ i.val ∨ n ≤ j.val ∨ i = j

def Face (m n : ℕ) (A : Matrix (Fin (n+m)) (Fin (n+m)) ℝ) : Prop :=
  DoublyStochastic A ∧ ∀ i j, ¬ Allowed n i j → A i j = 0

noncomputable def boundaryMinimizer (m n : ℕ) :
    Matrix (Fin (n+m)) (Fin (n+m)) ℝ :=
  fun i j => if i.val < n then
    if j.val < n then (if i = j then ((n : ℝ)-m)/n else 0) else 1/n
  else if j.val < n then 1/n else 0

end Prove2MePermanentFace


