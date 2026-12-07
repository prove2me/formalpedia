-- Prove2me | Definitions.hex_10.hex_08.Def_Kyprianou_Ch10_Round6Layer
-- name    : Kyprianou_Ch10_Round6Layer
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-06T11:24:21.954477+00:00
-- url     : https://prove2.me/theorems/10089938-4784-5867-9c77-4a71962062ca
-- title:
--   Round six consolidation layer for Chapter 10
-- statement:
--   One environment for the Chapter 10 obligations: the original mechanism chain plus the two V2 repair modules, with the guarded root declarations copied in.
-- source:
--   Kyprianou (2006), Chapter 10; round six repaired main theorem

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_45.hex_b5.Def_Kyprianou_Ch10_ProgenyExitRepairV2
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Classical
-- Round six consolidation layer: the original Chapter 10 chain plus the two V2 repair modules,
-- with the guarded root declarations copied in rather than imported, because the guarded
-- `_rep` chain shares 101 declaration names with the original chain and cannot coexist with it.
-- The opens below are the ones the V2 card preambles carried; without them the copied
-- interfaces lose the StageD names they mention.
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD

namespace Kyprianou.Ch10.Progeny

/-- Guarded rightmost root of a branching mechanism: the largest nonnegative
root of `psi`, with an explicit `top` fallback when the root set is empty.
The published `rightmostRoot` is a supremum, and on `Mass = ℝ≥0∞` the
supremum of the empty set is the bottom element zero, so an empty root set
silently collapses to "the rightmost root is time zero". -/
noncomputable def rightmostRootGuarded (psi : Time → ℝ) : Mass :=
  if h : Set.Nonempty {q : Time | psi q = 0} then
    sSup ((fun q : Time => (q : Mass)) '' {q : Time | psi q = 0})
  else ⊤

end Kyprianou.Ch10.Progeny

namespace Kyprianou.Ch10.StageD

/-- Guarded sibling of Theorem 10.5: identical to `theorem10_5_source_type`
except that the extinction probability is expressed through the guarded
rightmost root, which is top when the mechanism has no nonnegative root.
The one token difference `rightmostRoot` versus `rightmostRootGuarded`
names the defect class exactly. -/
def theorem10_5_source_type_guarded {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) : Prop :=
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  HasIdentifiedMechanism Y T → T.killing = 0 →
  ((EventuallyNegative T →
      ∀ x : Time, 0 < x → extinctionProbability Y x = 0) ∧
   (MechanismGrows T →
     ((∃ x : Time, 0 < x ∧ 0 < extinctionProbability Y x) ↔ GreyAtInfinity T) ∧
     (GreyAtInfinity T →
       (∀ x : Time, 0 < x → 0 < extinctionProbability Y x) ∧
       (∀ x : Time, 0 < x →
         extinctionProbability Y x =
           Immigration.expNegExtended
             ((Progeny.rightmostRootGuarded (Mechanism.psi T)) * (x : Mass))))))

end Kyprianou.Ch10.StageD

namespace Kyprianou.Ch10

/-- Guarded sibling of Theorem 10.1: the conclusion is unchanged, but the
axiom set is extended with conservativity. The published conclusion forces
a strictly positive Laplace transform at every finite time, and is therefore
incompatible with a finite time explosion of the population. -/
def theorem10_1_source_type_conservative {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) : Prop :=
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  ConservativePopulation Y →
  ∃ (u : ℝ → Time → ℝ) (T : Mechanism.Parameters),
    Mechanism.HasCumulantODE u T ∧
      ∀ (x t theta : Time),
        laplace Y x t theta =
          expNegMass (Real.toNNReal (u (t : ℝ) theta)) (x : Mass)

/-- Certificate for the guarded Theorem 10.1 obligation. -/
def certTheorem10_1_conservative : Prop :=
  ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω),
      theorem10_1_source_type_conservative Y

end Kyprianou.Ch10

namespace Kyprianou.Ch10.StageD1Certificates

/-- Certificate for the guarded Theorem 10.5 obligation. -/
def certTheorem10_5_guarded : Prop :=
  ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      StageD.theorem10_5_source_type_guarded Y T

end Kyprianou.Ch10.StageD1Certificates

namespace Kyprianou.Ch10.Round6

/-- Certificate interface for the `certCorollary10_6_v2` obligation (card `result_10_6_v2`). -/
def certCorollary10_6_v2 : Prop :=
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasPathMarkov Y → HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      T.killing = 0 → MechanismGrows T → GreyAtInfinity T →
      ((∃ x : Time, 0 < x ∧ extinctionProbability Y x < 1) ↔
        SupercriticalMechanism (Mechanism.psi T)) ∧
      (SupercriticalMechanism (Mechanism.psi T) →
        ∀ x : Time, 0 < x → extinctionProbability Y x < 1) 

/-- Certificate interface for the `certTheorem10_7_v2` obligation (card `result_10_7_v2`). -/
def certTheorem10_7_v2 : Prop :=
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Bridges.progenyExitIdentitiesV2 Y T 

/-- Certificate interface for the `certTheorem10_10_v2` obligation (card `result_10_10_v2`). -/
def certTheorem10_10_v2 : Prop :=
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
      (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.StageDConditioning.theorem10_10_source_typeV2 X T 

/-- Certificate interface for the `certLemma10_11_v2` obligation (card `result_10_11_v2`). -/
def certLemma10_11_v2 : Prop :=
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
      (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.StageDConditioning.lemma10_11_source_typeV2 X T 

/-- The sixteen obligations of the repaired chapter main theorem. -/
def chapterTenMainResultsRepaired : Prop :=
  Kyprianou.Ch10.certTheorem10_1_conservative ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_2 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_3 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_5 ∧
  Kyprianou.Ch10.Round6.certCorollary10_6_v2 ∧
  Kyprianou.Ch10.Round6.certTheorem10_7_v2 ∧
  Kyprianou.Ch10.StageD1Certificates.certCorollary10_8 ∧
  Kyprianou.Ch10.StageD1Certificates.certCorollary10_9 ∧
  Kyprianou.Ch10.Round6.certTheorem10_10_v2 ∧
  Kyprianou.Ch10.Round6.certLemma10_11_v2 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_12 ∧
  Kyprianou.Ch10.StageD1Certificates.certLemma10_13 ∧
  Kyprianou.Ch10.StageD1Certificates.certLemma10_14 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_1 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_2 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_3

end Kyprianou.Ch10.Round6


