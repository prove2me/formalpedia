-- Prove2me | Definitions.hex_fb.hex_94.Def_Prove2MeDukesRevstack
-- name    : Prove2MeDukesRevstack
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:24:04.50856+00:00
-- url     : https://prove2.me/theorems/fb9447c1-63c6-516b-97aa-421f2d19329b
-- title:
--   Strict interlacing of the penultimate-pass revstack descent polynomials — definitions
-- statement:
--   Revstack splits a word at its maximum, recursively processes the right then left part, and appends the maximum. The recursion fuel n suffices for a permutation of n distinct values. The polynomial sums X to one plus the number of adjacent descents over the permutations sorted after n−2 passes.
-- source:
--   Mark Dukes, Conjecture 5.6, https://doi.org/10.37236/3583

import Mathlib

namespace Prove2MeDukesRevstack

def revstack : ℕ → List ℕ → List ℕ
  | 0, w => w
  | _k+1, [] => []
  | k+1, x::xs =>
    let w := x::xs
    let maximum := xs.foldl max x
    let left := w.takeWhile (· ≠ maximum)
    let right := (w.dropWhile (· ≠ maximum)).drop 1
    revstack k right ++ revstack k left ++ [maximum]

def descents (w : List ℕ) : ℕ := (w.zip w.tail).countP (fun (x,y) => x>y)

noncomputable def revPoly (n : ℕ) : Polynomial ℝ := by
  classical
  exact ∑ π : Equiv.Perm (Fin n),
    let w := List.ofFn (fun i => (π i).val)
    if ((revstack n)^[n-2]) w=List.range n then Polynomial.X^(1+descents w) else 0

end Prove2MeDukesRevstack


