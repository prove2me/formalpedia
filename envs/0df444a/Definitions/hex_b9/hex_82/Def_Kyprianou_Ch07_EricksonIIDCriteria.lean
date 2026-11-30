-- Prove2me | Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
-- name    : Kyprianou_Ch07_EricksonIIDCriteria
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-30T05:17:32.183076+00:00
-- url     : https://prove2.me/theorems/b982b97e-f55f-50f4-a2d0-cdb923c3f2fb
-- title:
--   Discrete Erickson ratio criteria for IID signed marks
-- statement:
--   Define the two mark-ratio tests, undefined mean, signed normalised partial sums and the one-sided discrete implications needed for Lévy–Itô transfer.
-- source:
--   Erickson (1973), The strong law of large numbers when the mean is undefined, Theorem 2 and Corollary 1.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

namespace Kyprianou.Ch07

/-- Truncated mean of the negative part of a signed increment. -/
noncomputable def iidNegativeTruncatedMean (F : Measure Real) (x : Real) : ENNReal :=
  ∫⁻ z, ENNReal.ofReal (min (max 0 (-z)) x) ∂F

/-- Erickson positive-jump ratio test. -/
noncomputable def iidPositiveRatioTest (F : Measure Real) : ENNReal :=
  ∫⁻ x in Ioi (0:Real), ENNReal.ofReal x / iidNegativeTruncatedMean F x ∂F

/-- Erickson negative-jump ratio test, obtained by reflection. -/
noncomputable def iidNegativeRatioTest (F : Measure Real) : ENNReal :=
  iidPositiveRatioTest (F.map (fun x : Real => -x))

/-- Both signed first-moment parts are infinite. -/
def HasUndefinedIIDMarkMean (F : Measure Real) : Prop :=
  (∫⁻ z,ENNReal.ofReal z ∂F)=⊤ ∧ (∫⁻ z,ENNReal.ofReal (-z) ∂F)=⊤

/-- The signed random-walk average, with zero inverse convention at index zero. -/
noncomputable def iidMarkAverage {Omega : Type}
    (X : Nat → Omega → Real) (n : Nat) (w : Omega) : Real :=
  (n:Real)⁻¹ * ∑ i ∈ Finset.range n,X i w

/-- The one-sided forward part of Erickson's criterion. -/
def IIDMarkEricksonUpperCriterion : Prop :=
  ∀ {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Nat → Omega → Real), (∀ n,Measurable (X n)) → iIndepFun X P →
    (∀ n,P.map (X n)=P.map (X 0)) → HasUndefinedIIDMarkMean (P.map (X 0)) →
    iidPositiveRatioTest (P.map (X 0))=⊤ →
    ∀ᵐ w ∂P,∀ B : Real,∀ N : Nat,∃ n≥N,B < iidMarkAverage X n w

/-- The one-sided finite-test implication for negative normalised drift. -/
def IIDMarkEricksonDownCriterion : Prop :=
  ∀ {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Nat → Omega → Real), (∀ n,Measurable (X n)) → iIndepFun X P →
    (∀ n,P.map (X n)=P.map (X 0)) → HasUndefinedIIDMarkMean (P.map (X 0)) →
    iidPositiveRatioTest (P.map (X 0)) < ⊤ →
    ∀ᵐ w ∂P,Tendsto (fun n => iidMarkAverage X n w) atTop atBot

end Kyprianou.Ch07


