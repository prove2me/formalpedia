-- Prove2me | Definitions.hex_cd.hex_36.Def_FbddLow_Restricted
-- name    : FbddLow_Restricted
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T00:50:02.31888+00:00
-- url     : https://prove2.me/theorems/cd364ccd-6c44-5199-9487-eb26e114d55c
-- title:
--   Zero-restricted Boolean ANF and degree-residue tables
-- statement:
--   For a read-once Boolean branching program $D$ and a set $Z$ of variables fixed to zero, this module defines the recursively restricted ANF support and a table indexed by monomial degree and exponent-code residue. It also defines the restricted difference of two programs and filters a support to monomials avoiding $Z$. These are mathematical definitions; no machine-running-time claim is made.
-- source:
--   Original P10 low-degree sparse-FBDD formalization using the public SparseBDD model https://prove2.me/definitions/84e421ab-4c17-590e-adbe-adf1cfc4211c .

import Definitions.hex_23.hex_31.Def_FbddLow_Proof

@[expose] public section

namespace FbddLow

/-- The ANF support computed by traversing a DAG after variables in `Z` have
been fixed to zero: tests in `Z` follow their false/left edge. -/
def zeroRestrictedAnfAt {n s : ℕ} (D : SparseBDD.Dag n s)
    (Z : Finset (Fin n)) : ℕ → Fin s → SparseBDD.Support n
  | 0, _ => ∅
  | t + 1, j =>
      match D.op j with
      | .out b => if b then {∅} else ∅
      | .test i l u =>
          if i ∈ Z then zeroRestrictedAnfAt D Z t l else
            symmDiff (zeroRestrictedAnfAt D Z t l)
              ((symmDiff (zeroRestrictedAnfAt D Z t l)
                (zeroRestrictedAnfAt D Z t u)).image (insert i))

/-- Restricted bottom-up `(degree,residue)` recurrence. A zeroed test variable
uses only the left child table; other tests use the usual ANF recurrence. -/
def uSlotsRestricted {n s : ℕ} (D : SparseBDD.Dag n s) (p : ℕ)
    (Z : Finset (Fin n)) : ℕ → Fin s → ℕ → ZMod p → SparseBDD.F
  | 0, _, _, _ => 0
  | t + 1, j, k, r =>
      match D.op j with
      | .out b => if b ∧ k = 0 ∧ r = 0 then 1 else 0
      | .test i l u =>
          if i ∈ Z then uSlotsRestricted D p Z t l k r else
            uSlotsRestricted D p Z t l k r +
              if k = 0 then 0 else
                (uSlotsRestricted D p Z t l (k - 1)
                    (r - (2^i.val : ZMod p)) +
                  uSlotsRestricted D p Z t u (k - 1)
                    (r - (2^i.val : ZMod p)))

/-- Support obtained from an ANF by setting all variables in `Z` to zero. -/
def zeroFilterSupport {n : ℕ} (A : SparseBDD.Support n)
    (Z : Finset (Fin n)) : SparseBDD.Support n :=
  A.filter (fun T => ∀ i ∈ Z, i ∉ T)

























/-- Difference support after a zero restriction is exactly the original
difference support filtered to monomials avoiding the zero-set. -/
def zeroRestrictedDiff {n s m : ℕ} (D : SparseBDD.Dag n s)
    (G : SparseBDD.Dag n m) (Z : Finset (Fin n)) : SparseBDD.Support n :=
  symmDiff (zeroRestrictedAnfAt D Z s D.root)
    (zeroRestrictedAnfAt G Z m G.root)















/-- The exact-degree version of the restricted residue table. -/
def uDiffDegreeSlotsRestricted {n s m : ℕ} (D : SparseBDD.Dag n s)
    (G : SparseBDD.Dag n m) (Z : Finset (Fin n)) (δ p : ℕ)
    (r : ZMod p) : SparseBDD.F :=
  uSlotsRestricted D p Z s D.root δ r +
    uSlotsRestricted G p Z m G.root δ r









end FbddLow


