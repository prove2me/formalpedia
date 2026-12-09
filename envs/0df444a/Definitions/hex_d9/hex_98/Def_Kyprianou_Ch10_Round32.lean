-- Prove2me | Definitions.hex_d9.hex_98.Def_Kyprianou_Ch10_Round32
-- name    : Kyprianou_Ch10_Round32
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-09T16:35:01.779942+00:00
-- url     : https://prove2.me/theorems/d9988038-66da-5794-aab6-dfcba7158fc8
-- title:
--   The census of the sixteen obligations of Chapter 10 and the tenth revision of the chapter main theorem
-- statement:
--   The sixteen obligations of the chapter main theorem, tenth revision: the honest census.
--
--   Three slots change against the ninth revision, which is the live parent card until this one is
--   published. Slots 7 and 8 (Corollary 10.8 and Corollary 10.9) now carry the repaired statement AND
--   the refutation of the FAITHFUL statement, so the goal records that the printed corollaries are
--   FALSE in this formalisation and not merely that a repaired version holds; the two pairs are
--   consistent, because the printed corollaries speak of the whole-path supremum and the finite-stop
--   total progeny, while the repaired ones speak of extinction and of the positive-time transform.
--   The refutations are the Proved cards Draft.result_10_8_refuted (fcf389c0) and
--   Draft.result_10_9_refuted (582792ea), which are the Proved Bridges counterexamples applied to the
--   faithful certificates. Slot 13 (Lemma 10.14) now carries the guarded twin of the round
--   thirty-one, Draft.result_10_14_v4 (0722d7b9), which keeps the source block verbatim and adds the
--   two named guards, the pinned filtrations and the almost-sure right-continuity under the tilted law,
--   instead of the round-twenty-four reading that REPLACES the filtrations by the natural past. Slots 9
--   and 10 now name the local certificate interfaces Round6.certTheorem10_10_v2 and
--   Round6.certLemma10_11_v2 instead of the card names; the two are the same term, and the change makes
--   the definition module compile on its own. The other eleven obligations are unchanged and are
--   discharged by the same published cards. No faithful parent card is retired and no guard is dropped
--   by this revision; the deviations are recorded in the round thirty-two mission comment, published
--   BEFORE this revision.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty-two census of the sixteen obligations and the tenth revision of the chapter main theorem

import Definitions.hex_e6.hex_6d.Def_Kyprianou_Ch10_Round30
import Definitions.hex_bb.hex_dc.Def_Kyprianou_Ch10_Round31

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

namespace Kyprianou.Ch10.Round32

/-- Copy-in interface for the guarded Lemma 10.14 of the round thirty-one, the
card `Kyprianou.Ch10.Draft.result_10_14_v4` (`0722d7b9`, Proved).  The body
below is the published card statement, copied in verbatim: the imported card
and the interface are the same term. -/
def certLemma10_14_pinned_v4 : Prop :=
  ∀ (ΩX ΩY : Type) [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    (X : Levy.PositiveJumpPaths ΩX) (Y : CSBPRaw ΩY) (T : Mechanism.Parameters)
    (XC : Time → Conditioning.CandidateLaw ΩX) (YC : Time → Conditioning.CandidateLaw ΩY),
    Kyprianou.Ch10.Round31.certLemma10_14_pinned X Y T XC YC

/-- The sixteen obligations of the repaired chapter main theorem, tenth
revision: the honest census.

Three slots change against the ninth revision.  Slot 7 (Corollary 10.8) and
slot 8 (Corollary 10.9) now carry BOTH the repaired statement AND the
refutation of the FAITHFUL statement, so the goal records that the printed
corollaries are FALSE in this formalisation, and not merely that a repaired
version holds.  The two repaired statements and the two refutations are
statements about different objects, so the pairs are consistent: the printed
corollary speaks of the whole-path supremum and the finite-stop total
progeny, the repaired ones speak of extinction and of the positive-time
transform.

Slot 13 (Lemma 10.14) now carries the guarded twin of the round thirty-one,
which keeps the source block verbatim and adds the two named guards, the
pinned filtrations and the almost-sure right-continuity under the tilted
law, instead of the round-twenty-four reading that REPLACES the filtrations
by the natural past.

Slots 9 and 10 now name the local certificate interfaces
`Round6.certTheorem10_10_v2` and `Round6.certLemma10_11_v2` instead of the
card names `Kyprianou.Ch10.result_10_10_v2` and
`Kyprianou.Ch10.result_10_11_v2`.  The two are the same term; the change
makes this module compile on its own, and the cards still discharge the
slots in the proof.  The other eleven slots are unchanged from the ninth
revision. -/
def chapterTenMainResultsRepairedV10 : Prop :=
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_1 ∧
  Kyprianou.Ch10.Round24.certTheorem10_2_v2 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_3 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_5 ∧
  Kyprianou.Ch10.Round6.certCorollary10_6_v2 ∧
  Kyprianou.Ch10.Round8.certTheorem10_7_v3 ∧
  (Kyprianou.Ch10.Round19.certCorollary10_8_v3 ∧
    ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_8) ∧
  (Kyprianou.Ch10.Round8.certCorollary10_9_v2 ∧
    ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_9) ∧
  Kyprianou.Ch10.Round6.certTheorem10_10_v2 ∧
  Kyprianou.Ch10.Round6.certLemma10_11_v2 ∧
  Kyprianou.Ch10.Round24.certTheorem10_12_v3 ∧
  Kyprianou.Ch10.Round24.certLemma10_13_v3 ∧
  certLemma10_14_pinned_v4 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_1 ∧
  Kyprianou.Ch10.Round18.certExercise10_2_repaired_v2 ∧
  Kyprianou.Ch10.Round30.certExercise10_3_v2

end Kyprianou.Ch10.Round32


