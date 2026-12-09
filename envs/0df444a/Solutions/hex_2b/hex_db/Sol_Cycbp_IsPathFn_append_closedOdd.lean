-- Prove2me | solution 1 for Cycbp.IsPathFn.append_closedOdd
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:37:40.192688+00:00
-- url     : https://prove2.me/submissions/526cbb6b-c059-47f9-83ec-5fca8e46b3a0

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp.IsPathFn
end Cycbp.IsPathFn
open Cycbp
universe u

open Cycbp.IsPathFn in
/-- Appending a new vertex to a path-function. -/
theorem solution {V : Type u} {G : SimpleGraph V} {n : ℕ} {g : ℕ → V} {u v w : V}
    (hg : IsPathFn G n g u v) (hvw : G.Adj v w) (hnew : ∀ i, i < n → g i ≠ w) :
    IsPathFn G (n + 1) (fun i => if i < n then g i else w) u w where
  pos := by omega
  start := by
    show (if 0 < n then g 0 else w) = u
    rw [if_pos hg.pos, hg.start]
  stop := by
    show (if n + 1 - 1 < n then g (n + 1 - 1) else w) = w
    rw [if_neg (by omega)]
  adj i hi := by
    show G.Adj (if i < n then g i else w) (if i + 1 < n then g (i + 1) else w)
    by_cases h : i + 1 < n
    · rw [if_pos (by omega), if_pos h]
      exact hg.adj i h
    · rw [if_pos (by omega), if_neg h]
      have hi' : i = n - 1 := by omega
      rw [hi', hg.stop]
      exact hvw
  inj i j hi hj e := by
    change (if i < n then g i else w) = (if j < n then g j else w) at e
    by_cases h1 : i < n <;> by_cases h2 : j < n
    · rw [if_pos h1, if_pos h2] at e
      exact hg.inj i j h1 h2 e
    · rw [if_pos h1, if_neg h2] at e
      exact absurd e (hnew i h1)
    · rw [if_neg h1, if_pos h2] at e
      exact absurd e.symm (hnew j h2)
    · omega
