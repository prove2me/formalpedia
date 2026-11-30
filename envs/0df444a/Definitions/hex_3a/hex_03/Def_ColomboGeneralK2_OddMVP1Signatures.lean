-- Prove2me | Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
-- name    : ColomboGeneralK2_OddMVP1Signatures
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:24:58.801868+00:00
-- url     : https://prove2.me/theorems/3a03c756-769b-5952-981d-6617f963c5d1
-- title:
--   Odd MVP1 Signatures
-- statement:
--   Definitions and structural lemmas for Odd MVP1 Signatures, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMVP1Signatures.lean

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
namespace ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
def Paired {m : Nat} (s u : Fin m → Real) : Prop :=
  ∀ q, s q < u q
def splitMatrix {m : Nat} (r : Nat) (x : Fin (2 * m) → Real)
    (s u : Fin m → Real) : Matrix (Fin (2 * m)) (Fin (2 * m)) Real :=
  fun i col ↦
    match (groupedColumnEquiv m).symm col with
    | Sum.inl q => leftKernel r x (s q) i
    | Sum.inr q => rightKernel r x (u q) i
def splitDet {m : Nat} (r : Nat) (x : Fin (2 * m) → Real)
    (s u : Fin m → Real) : Real :=
  (splitMatrix r x s u).det
def PairedSplitNonnegative {m : Nat} (r : Nat)
    (x : Fin (2 * m) → Real) : Prop :=
  ∀ s u : Fin m → Real,
    StrictMono s → StrictMono u → Paired s u → 0 ≤ splitDet r x s u
def centralSimplex {m : Nat} (x : Fin (2 * m) → Real) :
    Set (Fin m → Real) :=
  {t | StrictMono t ∧
    ∀ i q : Fin m,
      x (groupedColumnEquiv m (Sum.inl i)) < t q ∧
        t q < x (groupedColumnEquiv m (Sum.inr i))}
def OrderedSplitIntegralNonnegativeTarget {m : Nat} (r : Nat)
    (x : Fin (2 * m) → Real) : Prop :=
  PairedSplitNonnegative r x →
    0 ≤ ∫ t in orderedChamber m,
      (groupedSplitMatrix r x t).det
      ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure Real))
def CentralSplitStrictTarget {m : Nat} (r : Nat)
    (x : Fin (2 * m) → Real) : Prop :=
  ∀ t ∈ centralSimplex x, 0 < (groupedSplitMatrix r x t).det
def OddPfaffianSignTarget {m : Nat} (r : Nat)
    (x : Fin (2 * m) → Real) : Prop :=
  0 < m → m - 1 ≤ r → StrictMono x → PairedSplitNonnegative r x →
    0 < groupingSign m *
      recursivePf m (powerDifference x (2 * r + 1))
def OddDeterminantPositiveTarget {m : Nat} (r : Nat)
    (x : Fin (2 * m) → Real) : Prop :=
  0 < m → m - 1 ≤ r → StrictMono x → PairedSplitNonnegative r x →
    0 < (powerDifference x (2 * r + 1)).det
end
end ColomboGeneralK2.Odd


