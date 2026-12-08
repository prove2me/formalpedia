-- Prove2me | Definitions.hex_c0.hex_c7.Def_Prove2MeChowStrictTypeD
-- name    : Prove2MeChowStrictTypeD
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:12:16.608958+00:00
-- url     : https://prove2.me/theorems/c0c7dfe4-b75b-5d76-af2e-70d4a578ed31
-- title:
--   Strict consecutive interlacing of type-D Eulerian polynomials — definitions
-- statement:
--   A sign choice selects the negative entries of a permutation of the absolute values one through n. Sum the descent monomials over exactly the sign choices with even parity. The statistic counts adjacent decreases and the additional test that the first two entries sum to a negative number.
-- source:
--   Chow, §§2 and 5, strict strengthening of the consecutive interlacing question, https://doi.org/10.1016/j.jmaa.2022.126019

import Mathlib

namespace Prove2MeChowStrictTypeD

open Polynomial
open scoped BigOperators

abbrev Signs (n : ℕ) := Fin n → Bool

def value {n : ℕ} (p : Equiv.Perm (Fin n)) (s : Signs n) (i : Fin n) : ℤ :=
  if s i then -((p i).val+1 : ℤ) else ((p i).val+1 : ℤ)

def descentNumber {n : ℕ} (p : Equiv.Perm (Fin n)) (s : Signs n) : ℕ :=
  let first := if hn : 2 ≤ n then
    if value p s ⟨0, by omega⟩ + value p s ⟨1, by omega⟩ < 0 then 1 else 0
    else 0
  first+((Finset.univ : Finset (Fin (n-1))).filter (fun i =>
    value p s ⟨i.val+1, by have hi := i.isLt; omega⟩ <
      value p s ⟨i.val, by have hi := i.isLt; omega⟩)).card

noncomputable def eulerian (n : ℕ) : Polynomial ℝ :=
  ∑ p : Equiv.Perm (Fin n), ∑ s : Signs n,
    if Even ((Finset.univ.filter (fun i => s i)).card) then X^(descentNumber p s) else 0

end Prove2MeChowStrictTypeD


