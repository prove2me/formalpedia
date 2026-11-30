-- Prove2me | Definitions.hex_44.hex_9a.Def_ColomboGeneralK2_OddDegreeZeroBoundary
-- name    : ColomboGeneralK2_OddDegreeZeroBoundary
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:47:00.721622+00:00
-- url     : https://prove2.me/theorems/449a4b0a-0c18-5aeb-903b-d812b926fb42
-- title:
--   Odd Degree Zero Boundary
-- statement:
--   Definitions and structural lemmas for Odd Degree Zero Boundary, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDegreeZeroBoundary.lean

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
set_option autoImplicit true
namespace ColomboGeneralK2.Odd
noncomputable section
def degreeZeroStepMatrix (a b c d : Fin 4 → Bool) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j ↦
    match (groupedColumnEquiv 2).symm j with
    | Sum.inl q => if q = 0 then (if a i then 1 else 0) else (if b i then 1 else 0)
    | Sum.inr q => if q = 0 then (if c i then 1 else 0) else (if d i then 1 else 0)
def DegreeZeroAdmissible (a b c d : Fin 4 → Bool) : Prop :=
  (∀ i j, i < j → a j = true → a i = true) ∧
  (∀ i j, i < j → b j = true → b i = true) ∧
  (∀ i j, i < j → c i = true → c j = true) ∧
  (∀ i j, i < j → d i = true → d j = true) ∧
  (∀ i, a i = true → b i = true) ∧
  (∀ i, d i = true → c i = true) ∧
  (∀ i, a i = true → c i = false) ∧
  (∀ i, b i = true → d i = false)
def initialStep (k : Fin 5) (i : Fin 4) : Bool :=
  decide ((i : Nat) < (k : Nat))
def terminalStep (k : Fin 5) (i : Fin 4) : Bool :=
  decide ((k : Nat) ≤ (i : Nat))
end
end ColomboGeneralK2.Odd


