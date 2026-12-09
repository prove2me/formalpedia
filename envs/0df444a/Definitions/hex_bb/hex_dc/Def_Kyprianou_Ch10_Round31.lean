-- Prove2me | Definitions.hex_bb.hex_dc.Def_Kyprianou_Ch10_Round31
-- name    : Kyprianou_Ch10_Round31
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-09T12:52:41.133766+00:00
-- url     : https://prove2.me/theorems/bbdc5a14-e2b3-5b8c-8fbc-391f36838fec
-- title:
--   The guarded Lemma 10.14, with the pinned filtrations and the almost-sure right-continuity under the tilted law
-- statement:
--   The faithful reading of Lemma 10.14 of Kyprianou (2006), Chapter 10, with two documented guards.
--
--   The hypothesis block and the conclusion are copied VERBATIM from the source type StageDConditioning.lemma10_14_source_type of the certificate certLemma10_14, with the sample spaces quantified over Type, which is the quantifier of the certificate itself. Two clauses are inserted between them, and each is a guard that the source type does not carry, so this card is the GUARDED reading of the obligation and not the printed lemma.
--
--   FIRST GUARD, the pinned filtrations. The source type states the tilt identity on the sets measurable in the candidate law own filtration, which leaves the filtration free. The repaired card Kyprianou.Ch10.Round21.result_10_14_v3 states it on the natural past instead, without recording the difference. The pinning, one equation per law per time, is the bridge between the two readings, and it is what the h-transform law of the book has by construction: the conditioned law of a positive-mass CSBP is filtered by the natural past.
--
--   SECOND GUARD, the almost-sure right-continuity of the population under the tilted law. It cannot be discharged from HasCadlagPaths Y, which gives right-continuity almost surely under the ORIGINAL law, because the conditioned law is not known to be absolutely continuous with respect to it.
--
--   The two path-measure equalities are then the Proved donor Kyprianou.Ch10.Round21.result_10_14_v3, applied after the pinning translates the tilt identity from the candidate law own filtration to the natural past. No new mathematics: the content of the closure is the interface of the donor plus one equation per law per time.
--
--   The published parent Kyprianou.Ch10.Draft.result_10_14 (8076d112-3818-4620-9b51-943b4a9ac963) is NEITHER discharged NOR retired: it carries neither guard, and it remains the record of the unguarded obligation. The deviation is recorded in this statement and in the round thirty-one mission comment.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty-one guarded Lemma 10.14 with the pinned filtrations and the almost-sure right-continuity under the tilted law

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false
open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyDensity populationDensity)
open scoped ENNReal NNReal Topology

namespace Kyprianou.Ch10.Round31

abbrev Time := Kyprianou.Ch10.Time
abbrev Mass := Kyprianou.Ch10.Mass

/-- Lemma 10.14 of Kyprianou (2006), Chapter 10, in the faithful reading of
the source type with the two documented guards.

The hypothesis block and the conclusion are copied VERBATIM from
`Kyprianou.Ch10.StageDConditioning.lemma10_14_source_type` (the source type
of `certLemma10_14`), with the sample spaces quantified over `Type` rather
than `Type*`, which is the quantifier of the certificate `certLemma10_14`
itself.  Two clauses are inserted between them.

First, the two candidate laws have their filtrations PINNED to the natural
pasts.  The source type states the tilt identity on the sets measurable in
the candidate law own filtration, which leaves the filtration free; the
repaired card `Kyprianou.Ch10.Round21.result_10_14_v3` states it on the
natural past instead.  The pinning is the bridge between the two, and it is
cheap: one equation per law per time, and it is what the h-transform law of
the book has by construction.

Second, the population path is right-continuous at every time, almost surely
under the tilted law.  That hypothesis cannot be discharged from
`HasCadlagPaths Y`, which gives right-continuity almost surely under the
ORIGINAL law, because the conditioned law is not known to be absolutely
continuous with respect to it.

The published parent `certLemma10_14` is neither discharged nor retired: it
carries neither guard, and the deviation is recorded in the natural-language
statement of the card and in the round thirty-one mission comment. -/
def certLemma10_14_pinned {ΩX ΩY : Type}
    [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    (X : Levy.PositiveJumpPaths ΩX) (Y : CSBPRaw ΩY)
    (T : Mechanism.Parameters)
    (XC : Time → Conditioning.CandidateLaw ΩX)
    (YC : Time → Conditioning.CandidateLaw ΩY) : Prop :=
  Levy.HasLevyLaw X →
  HasKilledLaplaceExponent X (fun _ : ΩX => (⊤ : Mass)) T →
  HasBranching Y → HasPathMarkov Y →
  HasCadlagPaths Y → HasIdentifiedMechanism Y T →
  CriticalMechanism (Mechanism.psi T) → T.killing = 0 →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
  (∀ x : Time, 0 < x →
    (XC x).original = X.law (x : ℝ) ∧
    (YC x).original = Y.law x ∧
    Conditioning.HasConditionedProbability (XC x) ∧
    Conditioning.HasConditionedProbability (YC x) ∧
    (∀ (t : Time) (A : Set ΩX), 0 < t →
      @MeasurableSet ΩX ((XC x).filtration t) A →
      (XC x).tilted A =
        ∫⁻ ω in A, levyDensity X x t ω ∂ X.law (x : ℝ)) ∧
    (∀ (t : Time) (A : Set ΩY), 0 < t →
      @MeasurableSet ΩY ((YC x).filtration t) A →
      (YC x).tilted A =
        ∫⁻ ω in A, populationDensity Y 0 x t ω ∂ Y.law x)) →
  (∀ (x : Time) (t : Time),
    (XC x).filtration t = Kyprianou.Ch10.StageDConditioning.levyNaturalPast X t ∧
    (YC x).filtration t = naturalPast Y t) →
  (∀ x : Time, 0 < x →
    ∀ᵐ w ∂(YC x).tilted, ∀ t : Time,
      ContinuousWithinAt (fun s => Y.process s w) (Ici t) t) →
  (∀ x : Time, 0 < x →
    (XC x).tilted.map
      (fun ω : ΩX => fun t : Time =>
        ENNReal.ofReal
          (X.path (Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)).toNNReal ω)) =
    (YC x).tilted.map (fun ω : ΩY => fun t : Time => Y.process t ω)) ∧
  (∀ x : Time, 0 < x →
    (YC x).tilted.map
      (fun ω : ΩY => fun t : Time =>
        encodeKilled (lampertiReverse Y ω t)) =
    (XC x).tilted.map
      (fun ω : ΩX => fun t : Time =>
        encodeKilled (Killing.atLifetime X.path
          (Levy.firstStrictNegative X.path) t ω)))


end Kyprianou.Ch10.Round31


