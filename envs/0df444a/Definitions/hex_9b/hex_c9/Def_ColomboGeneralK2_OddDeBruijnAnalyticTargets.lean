-- Prove2me | Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
-- name    : ColomboGeneralK2_OddDeBruijnAnalyticTargets
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:23:27.092359+00:00
-- url     : https://prove2.me/theorems/9bc926e1-6ecf-4b72-abd1-d514fef142ea
-- title:
--   Odd De Bruijn Analytic Targets
-- statement:
--   Definitions and structural lemmas for Odd De Bruijn Analytic Targets, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnAnalyticTargets.lean

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.MeasureTheory.Integral.Pi
set_option autoImplicit true
namespace ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
def PairIntegrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {m : Nat} (Z : X → Fin (2 * m) → Fin 2 → Real) : Prop :=
  ∀ i j : Fin (2 * m), Integrable (fun t ↦ Z t i 0 * Z t j 1) μ
def FullDomainDeBruijnTarget {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (m : Nat)
    (Z : X → Fin (2 * m) → Fin 2 → Real) : Prop :=
  PairIntegrable μ Z →
    recursivePf m (fun i j ↦ ∫ t, pairWedge Z t i j ∂μ) =
      fullDomainCoefficient m *
        ∫ t : Fin m → X,
          (selectedPairMatrix Z (List.Vector.ofFn t)).det
          ∂(Measure.pi fun _ : Fin m ↦ μ)
def OrderedChamberDeBruijnTarget (m : Nat)
    (Z : Real → Fin (2 * m) → Fin 2 → Real) : Prop :=
  PairIntegrable volume Z →
    groupingSign m *
        recursivePf m (fun i j ↦ ∫ t, pairWedge Z t i j) =
      ∫ t in orderedChamber m,
        (groupedPairMatrix Z t).det
        ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure Real))
def BetaEntryIdentityTarget {m : Nat} (r : Nat)
    (x : Fin (2 * m) → Real) : Prop :=
  ∀ i j : Fin (2 * m),
    powerDifference x (2 * r + 1) i j =
      betaConstant r * ∫ t, betaSkewKernel r x t i j
def ColomboOrderedBetaDeBruijnTarget {m : Nat} (r : Nat)
    (x : Fin (2 * m) → Real) : Prop :=
  PairIntegrable volume (betaColumns r x) →
    groupingSign m * recursivePf m (powerDifference x (2 * r + 1)) =
      betaConstant r ^ m *
        ∫ t in orderedChamber m,
          (groupedSplitMatrix r x t).det
          ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure Real))
end
end ColomboGeneralK2.Odd


