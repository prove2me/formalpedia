-- Prove2me | Definitions.hex_5e.hex_95.Def_Kyprianou_Ch10_Round24
-- name    : Kyprianou_Ch10_Round24
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-08T04:50:03.490153+00:00
-- url     : https://prove2.me/theorems/5e95892c-2d5d-5804-a833-9146aa59e792
-- title:
--   Round twenty-four alignment of the repaired goal
-- statement:
--   Round twenty-four alignment: the four repaired obligations of the chapter main theorem, copied in verbatim from their published cards.
-- source:
--   Kyprianou (2006), Chapter 10; round twenty-four alignment of the repaired goal

import Definitions.hex_f8.hex_8e.Def_Kyprianou_Ch10_Round19
import Definitions.hex_77.hex_f6.Def_Kyprianou_Ch10_Round18Align
import Definitions.hex_30.hex_66.Def_Kyprianou_Ch10_Round15Align
import Definitions.hex_10.hex_08.Def_Kyprianou_Ch10_Round6Layer
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Definitions.hex_73.hex_40.Def_Kyprianou_Ch10_Round21Conditioning

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration levyDensity conditional extinction)

namespace Kyprianou.Ch10.Round24

/-- Copy-in interface for the repaired Theorem 10.12, the card Kyprianou.Ch10.result_10_12_v3, the conditioned law indexed by time. The body below is the published card
statement, copied in verbatim: the imported card and the interface are the same term. -/
def certTheorem10_12_v3 : Prop :=

    ∀ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
          HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
          HasIdentifiedMechanism Y T → T.killing = 0 →
          HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
          MechanismGrows T → GreyAtInfinity T →
          ∀ x : Time, 0 < x →
            ∃ (C : Kyprianou.Ch10.Round21.ConditionedLawFamily Ω)
              (F : Filtration Time m),
              Kyprianou.Ch10.Round21.IsPopulationConditioningFamily Y ρ x C ∧
              (∀ (t : Time) (A : Set Ω),
                @MeasurableSet Ω (naturalPast Y t) A →
                C.tilted t A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) ∧
              (∀ t : Time, C.tilted t Set.univ = 1) ∧
              (∀ (t : Time) (A : Set Ω),
                @MeasurableSet Ω (naturalPast Y t) A →
                Tendsto (fun s : Time => conditional (Y.law x) A
                  {ω | (t : Mass) + (s : Mass) < extinction Y ω}) atTop
                  (nhds (C.tilted t A))) ∧
              (∀ t : Time, C.tilted t {ω | Y.process t ω = 0} = 0) ∧
              (∀ t : Time, F t = naturalPast Y t) ∧
              OriginalLawMartingaleClause Y F ρ x

/-- Copy-in interface for the certificate of Theorem 10.2, the card Kyprianou.Ch10.Round21.result_10_2_v2, the forward and the reverse Lamperti construction with killing. The body below is the published card
statement, copied in verbatim: the imported card and the interface are the same term. -/
def certTheorem10_2_v2 : Prop :=

    ∀ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∀ (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass) (T : Mechanism.Parameters),
          Measurable kill →
          Kyprianou.Ch10.StageDPathwise.theorem10_2_complete_extended X kill T

/-- Copy-in interface for the repaired Lemma 10.13, the card Kyprianou.Ch10.Round21.result_10_13_v3, the CBI law in its native habitat. The body below is the published card
statement, copied in verbatim: the imported card and the interface are the same term. -/
def certLemma10_13_v3 : Prop :=

    ∀ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
          HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
          HasIdentifiedMechanism Y T → T.killing = 0 →
          HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
          ∀ x : Time, 0 < x →
            ∃ (C : Kyprianou.Ch10.Round21.ConditionedLawFamily Ω)
              (I : Immigration.Parameters)
              (B : Immigration.CBIRaw (Time → Mass))
              (u : Time → Time → Time),
              Kyprianou.Ch10.Round21.IsPopulationConditioningFamily Y ρ x C ∧
              (∀ t : Time, C.tilted t Set.univ = 1) ∧
              B.state = (fun t p => p t) ∧
              (∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ) ∧
              (∀ θ : Time, 0 < θ →
                Immigration.phi I θ =
                  ENNReal.ofReal
                    (deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r))
                      (θ : ℝ) - ρ)) ∧
              Immigration.HasCBILaplace B I u ∧
              (∀ y t : Time, 0 < y →
                (B.original y).map (fun p => fun s : Iic t => p s) =
                  ((Y.law y).withDensity (populationDensity Y ρ y t)).map
                    (fun w => fun s : Iic t => Y.process s.1 w))

/-- Copy-in interface for the repaired Lemma 10.14, the card Kyprianou.Ch10.Round21.result_10_14_v3, on the interface of the source type. The body below is the published card
statement, copied in verbatim: the imported card and the interface are the same term. -/
def certLemma10_14_v3 : Prop :=

    ∀ (ΩX ΩY : Type) (mX : MeasurableSpace ΩX) (mY : MeasurableSpace ΩY),
          letI : MeasurableSpace ΩX := mX
          letI : MeasurableSpace ΩY := mY
          ∀ (X : Levy.PositiveJumpPaths ΩX) (Y : CSBPRaw ΩY)
            (T : Mechanism.Parameters) (XC : Time → Conditioning.CandidateLaw ΩX)
            (YC : Time → Conditioning.CandidateLaw ΩY),
          Levy.HasLevyLaw X →
      HasKilledLaplaceExponent X (fun _ : ΩX => (⊤ : Mass)) T →
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → CriticalMechanism (Mechanism.psi T) → T.killing = 0 →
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
          @MeasurableSet ΩX (Kyprianou.Ch10.StageDConditioning.levyNaturalPast X t) A →
          (XC x).tilted A =
            ∫⁻ ω in A, levyDensity X x t ω ∂ X.law (x : ℝ)) ∧
        (∀ (t : Time) (A : Set ΩY), 0 < t →
          @MeasurableSet ΩY (naturalPast Y t) A →
          (YC x).tilted A =
            ∫⁻ ω in A, populationDensity Y 0 x t ω ∂ Y.law x)) →
      (∀ x : Time, 0 < x → ∀ᵐ w ∂(YC x).tilted, ∀ t : Time,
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

/-- The sixteen obligations of the repaired chapter main theorem, seventh revision.

Four obligations are taken from their repaired revisions, which are the cards of the round
twenty-four: the conditioned law indexed by time for Theorem 10.12, the certificate of
Theorem 10.2 with the forward and the reverse Lamperti construction, Lemma 10.13 with the CBI
law in its native habitat, and Lemma 10.14 on the interface of the source type. The other
twelve obligations are unchanged. -/
def chapterTenMainResultsRepairedV7 : Prop :=
    Kyprianou.Ch10.certTheorem10_1_conservative ∧
  Kyprianou.Ch10.Round24.certTheorem10_2_v2 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_3 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_5 ∧
  Kyprianou.Ch10.Round6.certCorollary10_6_v2 ∧
  Kyprianou.Ch10.Round8.certTheorem10_7_v3 ∧
  Kyprianou.Ch10.Round19.certCorollary10_8_v3 ∧
  Kyprianou.Ch10.Round8.certCorollary10_9_v2 ∧
  Kyprianou.Ch10.Round6.certTheorem10_10_v2 ∧
  Kyprianou.Ch10.Round6.certLemma10_11_v2 ∧
  Kyprianou.Ch10.Round24.certTheorem10_12_v3 ∧
  Kyprianou.Ch10.Round24.certLemma10_13_v3 ∧
  Kyprianou.Ch10.Round24.certLemma10_14_v3 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_1 ∧
  Kyprianou.Ch10.Round18.certExercise10_2_repaired_v2 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_3

end Kyprianou.Ch10.Round24


