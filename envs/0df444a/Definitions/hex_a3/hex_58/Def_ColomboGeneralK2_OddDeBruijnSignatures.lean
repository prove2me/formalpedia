-- Prove2me | Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
-- name    : ColomboGeneralK2_OddDeBruijnSignatures
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:20:16.353674+00:00
-- url     : https://prove2.me/theorems/a358776e-aca5-560c-9a2d-bf81c80f81f8
-- title:
--   Odd De Bruijn Signatures
-- statement:
--   Definitions and structural lemmas for Odd De Bruijn Signatures, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnSignatures.lean

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
set_option autoImplicit true
namespace ColomboGeneralK2.Odd
open scoped BigOperators
noncomputable section
def truncPow (p : Nat) (y : Real) : Real :=
  if 0 < y then y ^ p else 0
def leftKernel {m : Nat} (r : Nat) (x : Fin (2 * m) → Real)
    (t : Real) (i : Fin (2 * m)) : Real :=
  truncPow r (t - x i)
def rightKernel {m : Nat} (r : Nat) (x : Fin (2 * m) → Real)
    (t : Real) (i : Fin (2 * m)) : Real :=
  truncPow r (x i - t)
def betaColumns {m : Nat} (r : Nat) (x : Fin (2 * m) → Real) :
    Real → Fin (2 * m) → Fin 2 → Real :=
  fun t i side ↦ if side = 0 then leftKernel r x t i else rightKernel r x t i
def betaSkewKernel {m : Nat} (r : Nat) (x : Fin (2 * m) → Real)
    (t : Real) (i j : Fin (2 * m)) : Real :=
  leftKernel r x t i * rightKernel r x t j -
    rightKernel r x t i * leftKernel r x t j
def betaConstant (r : Nat) : Real :=
  (Nat.factorial (2 * r + 1) : Real) / (Nat.factorial r : Real) ^ 2
def fullDomainCoefficient (m : Nat) : Real :=
  (Nat.factorial m : Real)⁻¹
def groupingSign (m : Nat) : Real :=
  (-1 : Real) ^ m.choose 2
abbrev LabelledDomain (m : Nat) := Fin m → Real
def orderedChamber (m : Nat) : Set (LabelledDomain m) :=
  {t | StrictMono t}
def groupedColumnEquiv (m : Nat) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (by omega))
def groupedPairMatrix {I R : Type*} {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (t : Fin m → I) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  fun i col ↦
    match (groupedColumnEquiv m).symm col with
    | Sum.inl q => Z (t q) i 0
    | Sum.inr q => Z (t q) i 1
def groupedSplitMatrix {m : Nat} (r : Nat) (x : Fin (2 * m) → Real)
    (t : LabelledDomain m) : Matrix (Fin (2 * m)) (Fin (2 * m)) Real :=
  groupedPairMatrix (betaColumns r x) t
def pairedSplitMatrix {m : Nat} (r : Nat) (x : Fin (2 * m) → Real)
    (t : LabelledDomain m) : Matrix (Fin (2 * m)) (Fin (2 * m)) Real :=
  selectedPairMatrix (betaColumns r x) (List.Vector.ofFn t)
def powerDifference {m : Nat} (x : Fin (2 * m) → Real) (D : Nat) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) Real :=
  fun i j ↦ (x j - x i) ^ D
end
end ColomboGeneralK2.Odd


