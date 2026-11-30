-- Prove2me | solution 1 for Hadamard668.fin_sum_intDot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:10:39.560187+00:00
-- url     : https://prove2.me/submissions/e4ae7235-9731-40c4-a956-67fb9080b7ee

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {xs ys : List ℤ} {n : Nat}
    (hx : xs.length = n) (hy : ys.length = n) :
    (∑ i : Fin n, xs[i.1]! * ys[i.1]!) = intDot xs ys := by
  subst n
  induction xs generalizing ys with
  | nil => simp [intDot]
  | cons x xs ih =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
          simp only [List.length_cons] at hy ⊢
          rw [Fin.sum_univ_succ]
          have hget : ∀ i : Fin xs.length,
              (y :: ys)[i.succ.val]! = ys[i.val]! := by
            intro i
            have hxy : xs.length = ys.length := by omega
            have hleft : i.succ.val < (y :: ys).length := by
              simpa [hxy] using i.succ.isLt
            have hright : i.val < ys.length := by
              simpa [hxy] using i.isLt
            rw [getElem!_pos (y :: ys) i.succ.val hleft]
            rw [getElem!_pos ys i.val hright]
            rfl
          simp only [Fin.val_zero]
          simp only [hget]
          simp only [intDot]
          rw [List.zipWith]
          congr 1
          apply ih
          omega
end Hadamard668
