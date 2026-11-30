-- Prove2me | Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
-- name    : ColomboGeneralK2_ADPf
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:16:05.133139+00:00
-- url     : https://prove2.me/theorems/7075bdb6-ad20-51b0-b083-ee813355af2f
-- title:
--   ADPf
-- statement:
--   Definitions and structural lemmas for ADPf, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ADPf.lean

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
set_option autoImplicit true
namespace ColomboGeneralK2
variable {R : Type*} [CommRing R]
def localPfAux {I : Type*} (A : I → I → R) : Nat → List I → R
  | _, [] => 1
  | 0, _ :: _ => 0
  | n + 1, i :: is =>
      ∑ k : Fin is.length,
        (-1 : R) ^ (k : Nat) * A i (is.get k) * localPfAux A n (is.eraseIdx k)
def localPf {I : Type*} (A : I → I → R) (is : List I) : R :=
  localPfAux A is.length is
def pfFour (A : Fin 4 → Fin 4 → R) : R :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2
def pfCross (A B : Fin 4 → Fin 4 → R) : R :=
  A 0 1 * B 2 3 + B 0 1 * A 2 3
    - A 0 2 * B 1 3 - B 0 2 * A 1 3
    + A 0 3 * B 1 2 + B 0 3 * A 1 2
section AntiDiagonal
variable {I : Type*}
def wedgeEntry (Z : I → Fin 4 → Fin 2 → R) (t : I) (i j : Fin 4) : R :=
  Z t i 0 * Z t j 1 - Z t i 1 * Z t j 0
def weightedPairMatrix (Z : I → Fin 4 → Fin 2 → R) (w : I → R) (t : I) :
    Fin 4 → Fin 4 → R :=
  fun i j ↦ w t * wedgeEntry Z t i j
def pullbackList (Z : I → Fin 4 → Fin 2 → R) (w : I → R) :
    List I → (Fin 4 → Fin 4 → R)
  | [] => 0
  | t :: ts => fun i j ↦ weightedPairMatrix Z w t i j + pullbackList Z w ts i j
def pairMinor (Z : I → Fin 4 → Fin 2 → R) (t u : I) : R :=
  wedgeEntry Z t 0 1 * wedgeEntry Z u 2 3
    + wedgeEntry Z u 0 1 * wedgeEntry Z t 2 3
    - wedgeEntry Z t 0 2 * wedgeEntry Z u 1 3
    - wedgeEntry Z u 0 2 * wedgeEntry Z t 1 3
    + wedgeEntry Z t 0 3 * wedgeEntry Z u 1 2
    + wedgeEntry Z u 0 3 * wedgeEntry Z t 1 2
def pairMinorSum (Z : I → Fin 4 → Fin 2 → R) (w : I → R) : List I → R
  | [] => 0
  | t :: ts =>
      (ts.map fun u ↦ w t * w u * pairMinor Z t u).sum + pairMinorSum Z w ts
def pairMatrix (Z : I → Fin 4 → Fin 2 → R) (t u : I) : Matrix (Fin 4) (Fin 4) R :=
  ![![Z t 0 0, Z t 0 1, Z u 0 0, Z u 0 1],
    ![Z t 1 0, Z t 1 1, Z u 1 0, Z u 1 1],
    ![Z t 2 0, Z t 2 1, Z u 2 0, Z u 2 1],
    ![Z t 3 0, Z t 3 1, Z u 3 0, Z u 3 1]]
def pairDetSum (Z : I → Fin 4 → Fin 2 → R) (w : I → R) : List I → R
  | [] => 0
  | t :: ts =>
      (ts.map fun u ↦ w t * w u * (pairMatrix Z t u).det).sum + pairDetSum Z w ts
end AntiDiagonal
end ColomboGeneralK2


