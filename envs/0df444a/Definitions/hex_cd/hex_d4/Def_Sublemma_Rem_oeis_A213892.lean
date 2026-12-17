-- Prove2me | Definitions.hex_cd.hex_d4.Def_Sublemma_Rem_oeis_A213892
-- name    : Sublemma_Rem_oeis_A213892
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:07.419038+00:00
-- url     : https://prove2.me/theorems/cdd4b4db-576d-52c1-ba61-73ac1558967d
-- title:
--   Helpers for oeis:A213892
-- statement:
--   Lean definitions for OEIS A213892: fixed points of the minimal number of 3's in n*[n,3,...,3,n] = [x,...,x].
--
--   Source: https://oeis.org/A213892
-- source:
--   https://oeis.org/A213892

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Value of the finite simple continued fraction `[x0, x1, ..., xk]`. -/
noncomputable def cfVal : List ℕ → ℚ
  | [] => 0
  | [x] => x
  | x :: y :: l => x + 1 / cfVal (y :: l)

/-- Canonical simple continued fraction expansion of `q` by the floor algorithm, with fuel. -/
noncomputable def cfList : ℕ → ℚ → List ℤ
  | 0, _ => []
  | f + 1, q => if q = ⌊q⌋ then [⌊q⌋] else ⌊q⌋ :: cfList f (1 / (q - ⌊q⌋))

/-- The expansion of `n * [n, 3, ..., 3, n]` with `m` copies of 3. -/
noncomputable def prodCF (n m : ℕ) : List ℤ :=
  let q : ℚ := n * cfVal (n :: List.replicate m 3 ++ [n])
  cfList (q.den + 1) q

/-- `h(n)`: the least `m ≥ 1` such that the expansion has equal first and last entries. -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ (prodCF n m).headD 0 = (prodCF n m).getLastD 0}

/-- The fixed points of `h` (terms of A213892). -/
def IsTerm (n : ℕ) : Prop := 2 ≤ n ∧ h n = n

/-- A213892(k), offset 1. -/
noncomputable def a (k : ℕ) : ℕ := Nat.nth IsTerm (k - 1)

/-- The sequence `f(0) = f1`, `f(1) = f2`, `f(n+2) = 3 f(n+1) + f(n)`. -/
def F (f1 f2 : ℕ) : ℕ → ℕ
  | 0 => f1
  | 1 => f2
  | n + 2 => 3 * F f1 f2 (n + 1) + F f1 f2 n

end Problem


