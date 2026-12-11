-- Prove2me | Definitions.hex_8d.hex_2b.Def_Kyprianou_Ch10_Round59
-- name    : Kyprianou_Ch10_Round59
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-11T13:19:57.101902+00:00
-- url     : https://prove2.me/theorems/8d2b7c91-caf6-5769-a4f6-de7413933cbe
-- title:
--   The classical tail-regularity package and the eleventh revision of the chapter main theorem
-- statement:
--   The classical tail-regularity package of the round fifty-nine and the eleventh revision of the repaired Chapter 10 main theorem.
--
--   Four copy-in interfaces, one per Proved AvramDividend.Classical donor card, each the verbatim statement of the card it names: the atomless positive-tail measure of an antitone continuous tail, the localised atomless Stieltjes measure above a cutoff, the C1 regularity of the Esscher tilt of an atomless excursion measure, and the pointwise drawdown strict exit strip of the supremum bounds. The package is the conjunction of the four, and the eleventh revision of the chapter main theorem is the conjunction of the tenth revision with the package. Nothing is dropped against the tenth revision: the sixteen obligations are carried unchanged, including the two refutation conjuncts of slots 7 and 8, and the four classical donor obligations are added as a second conjunct.
-- source:
--   Kyprianou (2006), Chapter 10; round fifty-nine re-file of the goal card: the honest census plus the classical tail-regularity package

import Definitions.hex_d9.hex_98.Def_Kyprianou_Ch10_Round32
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.ENNReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Monotone.Defs
import Mathlib.Topology.Basic
import Mathlib.Topology.ContinuousOn

set_option autoImplicit false
set_option linter.unusedVariables false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

namespace Kyprianou.Ch10.Round59
/-- Copy-in interface for the card
AvramDividend.Classical.atomless_positive_tail_measure_of_antitone_continuous
(the card c2cc29c2-8fa2-449c-98bc-596566a2bffb, Proved, public).

The body below is the published card statement, copied in verbatim: the
imported card and the interface are the same term. -/
def certAtomlessPositiveTailMeasureOfAntitoneContinuous : Prop :=
  ∀ (g : ℝ → ℝ)
    (hcont : ContinuousOn g (Ioi (0 : ℝ)))
    (hanti : AntitoneOn g (Ioi (0 : ℝ)))
    (hnonneg : ∀ x : ℝ, 0 < x → 0 ≤ g x)
    (hlim : Tendsto g atTop (𝓝 (0 : ℝ))),
    ∃ μ : Measure ℝ,
      NullSingletonClass μ ∧
      (∀ x : ℝ, 0 < x → μ (Ici x) ≠ ⊤) ∧
      (∀ x : ℝ, 0 < x → μ.real (Ici x) = g x)
/-- Copy-in interface for the card
AvramDividend.Classical.atomless_stieltjes_measure_above_cutoff
(the card ed566b72-d802-4682-85c1-4013a423361e, Proved, public).

The body below is the published card statement, copied in verbatim: the
imported card and the interface are the same term. -/
def certAtomlessStieltjesMeasureAboveCutoff : Prop :=
  ∀ (g : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hcont : ContinuousOn g (Ioi (0 : ℝ)))
    (hanti : AntitoneOn g (Ioi (0 : ℝ)))
    (hnonneg : ∀ x : ℝ, 0 < x → 0 ≤ g x)
    (hlim : Tendsto g atTop (𝓝 (0 : ℝ))),
    ∃ μ : Measure ℝ,
      NullSingletonClass μ ∧
      (∀ x : ℝ, μ (Ici x) ≠ ⊤) ∧
      (∀ x : ℝ, a ≤ x → μ.real (Ici x) = g x)
/-- Copy-in interface for the card
AvramDividend.Classical.esscher_tilt_C1_of_atomless_excursion_integrated_tail
(the card fc875ce7-f8c6-47c4-a1d4-a7e9442ab904, Proved, public).

The body below is the published card statement, copied in verbatim: the
imported card and the interface are the same term. -/
def certEsscherTiltC1OfAtomlessExcursionIntegratedTail : Prop :=
  ∀ (μ : Measure ℝ) [NullSingletonClass μ] (W V : ℝ → ℝ)
    (a c φ : ℝ) (ha : 0 < a)
    (hfin : ∀ x : ℝ, 0 < x → μ (Ici x) ≠ ⊤)
    (hW : ∀ x : ℝ, 0 < x →
      W x = c * Real.exp (∫ t in a..x, μ.real (Ici t)))
    (hV : ∀ x : ℝ, 0 < x →
      V x = Real.exp (-(φ * x)) * W x),
    ContDiffOn ℝ 1 V (Ioi (0 : ℝ))
/-- Copy-in interface for the card
AvramDividend.Classical.drawdown_strict_exit_strip_of_sup_bounds
(the card 45e397da-f6fa-4eb0-a294-6c3ab2c5f2c5, Proved, public).

The body below is the published card statement, copied in verbatim: the
imported card and the interface are the same term. -/
def certDrawdownStrictExitStripOfSupBounds : Prop :=
  ∀ (a h S X : ℝ) (hS0 : 0 ≤ S) (hSh : S ≤ h),
    (X < -a → a < S - X) ∧
    (a < S - X → X < h - a) ∧
    (h - a ≤ X → S - X ≤ a) ∧
    (S - X ≤ a → -a ≤ X)
/-- The classical tail-regularity package of the round fifty-nine.


One copy-in interface per card, each the verbatim statement of the card
it names, so the package is discharged by importing those cards.  The cards are the Proved AvramDividend.Classical donors the Chapter 8 tail-regularity repair uses.
-/

def classicalTailRegularityPackage : Prop :=
  certAtomlessPositiveTailMeasureOfAntitoneContinuous ∧
  certAtomlessStieltjesMeasureAboveCutoff ∧
  certEsscherTiltC1OfAtomlessExcursionIntegratedTail ∧
  certDrawdownStrictExitStripOfSupBounds

/-- The eleventh revision of the repaired Chapter 10 main theorem: the
honest census of the round thirty-two, plus the classical
tail-regularity package of the round fifty-nine.

Nothing is dropped against the tenth revision: the sixteen obligations
are carried unchanged, including the two refutation conjuncts of slots
7 and 8, and the classical package is added as a second conjunct. -/
def chapterTenMainResultsRepairedV11 : Prop :=
  Kyprianou.Ch10.Round32.chapterTenMainResultsRepairedV10 ∧
  classicalTailRegularityPackage

end Kyprianou.Ch10.Round59


