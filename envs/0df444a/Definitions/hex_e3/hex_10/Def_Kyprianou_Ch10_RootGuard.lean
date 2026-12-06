-- Prove2me | Definitions.hex_e3.hex_10.Def_Kyprianou_Ch10_RootGuard
-- name    : Kyprianou_Ch10_RootGuard
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-06T03:48:22.30497+00:00
-- url     : https://prove2.me/theorems/e3105e9c-5a3c-504a-a357-0e778fa2cc87
-- title:
--   Kyprianou_Ch10_RootGuard (guarded rightmost root)
-- statement:
--   Guarded Chapter 10 definition layer. The rightmost root of a branching mechanism is top when the mechanism has no nonnegative root, instead of collapsing to zero.
-- source:
--   Kyprianou (2006), Chapter 10; guarded rightmost root repair of Kyprianou_Ch10_Core02_rep

import Definitions.hex_2b.hex_ea.Def_Kyprianou_Ch10_DraftSourceBundle_rep
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Classical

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


