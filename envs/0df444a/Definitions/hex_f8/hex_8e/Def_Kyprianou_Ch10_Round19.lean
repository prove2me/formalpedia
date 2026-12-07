-- Prove2me | Definitions.hex_f8.hex_8e.Def_Kyprianou_Ch10_Round19
-- name    : Kyprianou_Ch10_Round19
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-07T13:34:55.643914+00:00
-- url     : https://prove2.me/theorems/f88e589a-c65f-509f-81b9-731a338f3ca4
-- title:
--   Round nineteen alignment of the repaired goal
-- statement:
--   Round nineteen alignment: the third revision of the Corollary 10.8 obligation and the second revision of the reverse coupled construction, copied in verbatim.
-- source:
--   Kyprianou (2006), Chapter 10; round nineteen alignment of the repaired goal

import Definitions.hex_77.hex_f6.Def_Kyprianou_Ch10_Round18Align
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction extinctionProbability MechanismGrows GreyAtInfinity)

-- Round nineteen alignment module: the third revision of the Corollary 10.8 obligation
-- is the published Proved content of the extinction probability formula and of the
-- supercriticality dichotomy, because the bounded supremum scale ratio of the second
-- revision is refuted by Kyprianou.Ch10.Bridges.originalBoundedSupremumScaleCounterexample
-- (638c15b7, Proved). The second revision of the reverse coupled construction is the
-- canonical driver step of
-- Kyprianou.Ch10.LampertiRepair.reverse_lamperti_from_matching_canonical_driver
-- (e7d17064, Proved), with the existence of the driver data taken as a hypothesis.

namespace Kyprianou.Ch10.Round19

/-- Copy-in interface for the third revision of the Corollary 10.8 obligation, the card
    `Kyprianou.Ch10.Draft.result_10_8_v3`. The body below is the published card statement,
    copied in verbatim: the imported card and the interface are the same term. -/
def certCorollary10_8_v3 : Prop :=

    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasPathMarkov Y → HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      T.killing = 0 → MechanismGrows T → GreyAtInfinity T →
      (∀ x : Time, 0 < x →
        Y.law x {ω | extinction Y ω < ⊤} =
          Immigration.expNegExtended ((Progeny.rightmostRoot (Mechanism.psi T)) * (x : Mass))) ∧
      ((∃ x : Time, 0 < x ∧ Y.law x {ω | extinction Y ω < ⊤} < 1) ↔
        SupercriticalMechanism (Mechanism.psi T)) ∧
      (SupercriticalMechanism (Mechanism.psi T) →
        ∀ x : Time, 0 < x → Y.law x {ω | extinction Y ω < ⊤} < 1)

/-- Copy-in interface for the second revision of the reverse coupled construction, the card
    `Kyprianou.Ch10.Lamperti.reverse_coupled_construction_v2`. The body below is the published
    card statement, copied in verbatim. -/
def certReverseCoupledConstructionV2 : Prop :=

    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (D : Type)
      [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D],
      HasBranching Y → HasPathMarkov Y → Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag Y →
      HasIdentifiedMechanism Y T →
      (∃ (X : Levy.PositiveJumpPaths D) (ζ : D → Mass) (V : CSBPRaw D),
        Measurable ζ ∧ Levy.HasLevyLaw X ∧ IndependentKilling X ζ ∧
        HasKilledLaplaceExponent X ζ T ∧
        (∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ T.killing) ∧
        (∀ x : Time, 0 < x → V.law x = X.law (x : ℝ)) ∧
        Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag V ∧
        (∀ x : Time, 0 < x →
          (Y.law x).map (fun w (q : ℚ) => Y.process (Real.toNNReal (q : ℝ)) w) =
            (V.law x).map (fun w (q : ℚ) => V.process (Real.toNNReal (q : ℝ)) w)) ∧
        (∀ x : Time, 0 < x → ∀ᵐ d ∂ X.law (x : ℝ), ∀ t : Time,
          Killing.atLifetime X.path
            (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t d =
            lampertiReverse V d t))
      →
      ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
        letI : MeasurableSpace Ω' := m'
        ∃ (lift : Ω' → Ω) (Z : Levy.PositiveJumpPaths Ω') (kill : Ω' → Mass),
          Measurable lift ∧ Levy.HasLevyLaw Z ∧ IndependentKilling Z kill ∧
          HasKilledLaplaceExponent Z kill T ∧
          (∀ x : Time, 0 < x → Killing.HasExponentialKilling (Z.law (x : ℝ)) kill T.killing) ∧
          (∀ x : Time, 0 < x → (Z.law (x : ℝ)).map lift = Y.law x) ∧
          (∀ x : Time, 0 < x → ∀ᵐ w ∂ Z.law (x : ℝ), ∀ t : Time,
            Killing.atLifetime Z.path
              (Killing.firstLifetime (Levy.firstStrictNegative Z.path) kill) t w =
              lampertiReverse Y (lift w) t)

/-- The sixteen obligations of the repaired chapter main theorem, sixth revision. The fifth
    revision carried the Corollary 10.8 obligation as the second revision, whose bounded
    supremum scale ratio the platform refutes with a Proved counterexample; this revision
    carries the third revision, the Proved content. The other fifteen obligations are
    unchanged. -/
def chapterTenMainResultsRepairedV6 : Prop :=
    Kyprianou.Ch10.certTheorem10_1_conservative ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_2 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_3 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_5 ∧
  Kyprianou.Ch10.Round6.certCorollary10_6_v2 ∧
  Kyprianou.Ch10.Round8.certTheorem10_7_v3 ∧
  Kyprianou.Ch10.Round19.certCorollary10_8_v3 ∧
  Kyprianou.Ch10.Round8.certCorollary10_9_v2 ∧
  Kyprianou.Ch10.Round6.certTheorem10_10_v2 ∧
  Kyprianou.Ch10.Round6.certLemma10_11_v2 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_12 ∧
  Kyprianou.Ch10.StageD1Certificates.certLemma10_13 ∧
  Kyprianou.Ch10.StageD1Certificates.certLemma10_14 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_1 ∧
  Kyprianou.Ch10.Round18.certExercise10_2_repaired_v2 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_3

end Kyprianou.Ch10.Round19


