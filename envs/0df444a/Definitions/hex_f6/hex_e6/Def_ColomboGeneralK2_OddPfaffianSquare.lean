-- Prove2me | Definitions.hex_f6.hex_e6.Def_ColomboGeneralK2_OddPfaffianSquare
-- name    : ColomboGeneralK2_OddPfaffianSquare
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:31:08.16511+00:00
-- url     : https://prove2.me/theorems/f6e6badd-04ae-5b9e-8f6c-b28c1d73281b
-- title:
--   Odd Pfaffian Square
-- statement:
--   Definitions and structural lemmas for Odd Pfaffian Square, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPfaffianSquare.lean

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Block
set_option autoImplicit true
namespace ColomboGeneralK2
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000
def pfRowTransform {n : Nat} {I : Type*}
    (P : Matrix (Fin n) (Fin n) Real)
    (Z : I → Fin n → Fin 2 → Real) : I → Fin n → Fin 2 → Real :=
  fun t i side ↦ ∑ k, P i k * Z t k side
def coordinatePair (n : Nat) : Fin (n * n) → Fin n → Fin 2 → Real :=
  fun t i side ↦
    let q := (finProdFinEquiv (m := n) (n := n)).symm t
    if side = 0 then (if i = q.1 then 1 else 0)
    else (if i = q.2 then 1 else 0)
def coordinateWeight {n : Nat} (A : Matrix (Fin n) (Fin n) Real) :
    Fin (n * n) → Real :=
  fun t ↦
    let q := (finProdFinEquiv (m := n) (n := n)).symm t
    A q.1 q.2 / 2
def pfTailIndex (n : Nat) : Fin (2 * n) → Fin (2 * (n + 1)) :=
  fun i ↦ ⟨(i : Nat) + 2, by omega⟩
def pfPivotShear {n : Nat}
    (A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) Real) :
    Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) Real :=
  fun i j ↦
    if i = 0 then if j = 0 then 1 else 0
    else if i = 1 then if j = 1 then 1 else 0
    else if j = 0 then A 1 i / A 0 1
    else if j = 1 then -A 0 i / A 0 1
    else if i = j then 1 else 0
def pfPivotPerturb {n : Nat}
    (A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) Real) (t : Real) :
    Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) Real :=
  fun i j ↦
    if i = 0 ∧ j = 1 then A i j + t
    else if i = 1 ∧ j = 0 then A i j - t
    else A i j
end
end ColomboGeneralK2


