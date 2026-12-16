-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3638_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T17:00:43.042471+00:00
-- url     : https://prove2.me/submissions/4c86737a-5a22-42fa-809a-b5080f9bbb12

import Lean
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Definitions.hex_3f.hex_54.Def_OAIQ846ER042

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Zones
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More estimates on tangent zones

In particular:
* Momenta within zones satisfy the fraction tolerance.
* Even the weaker pin error bound ensures a summand is in its wider strip.
* At contact points in the target, the precision margin covers the boost.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

private theorem ec64359_4088_1_26 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec64359_4088_1_59 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (ec64359_4088_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec64359_4088_1_45 q p)

private theorem ec64359_4088_1_162 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec64359_4088_1_276 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec64359_4088_1_282 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec64359_4088_1_323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_4088_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (ec64359_4088_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_59 q p ec64359_4088_1_78 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_4088_1_492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec64359_4088_1_384 ec64359_4088_1_87) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec64359_4088_1_87) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec64359_4088_1_87) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec64359_4088_1_384 ec64359_4088_1_87 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec64359_4088_1_616 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec64359_4088_1_391 (ec64359_4088_1_395 q p)) (ec64359_4088_1_395 q p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec64359_4088_1_391 (ec64359_4088_1_395 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec64359_4088_1_828 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729

private theorem ec64359_4088_1_833 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729

private theorem ec64359_4088_1_843 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 ec64359_4088_1_66 ec64359_4088_1_729 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729

private theorem ec64359_4088_1_1512 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 ec64359_4088_1_16 ec64359_4088_1_261 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 ec64359_4088_1_16 ec64359_4088_1_549 ec64359_4088_1_261 ec64359_4088_1_843

private theorem ec64359_4088_1_1965 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_549 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 (Nat.add ec64359_4088_1_279 ec64359_4088_1_385) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_549 (nat_lit 0) (ec64359_4088_1_95 ec64359_4088_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec64359_4088_1_824) (ec64359_4088_1_828 ec64359_4088_1_16 ec64359_4088_1_549 ec64359_4088_1_261 ec64359_4088_1_843) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_4088_1_824 ec64359_4088_1_279 ec64359_4088_1_385 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_4088_1_824 ec64359_4088_1_203 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec64359_4088_1_824 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 (nat_lit 0) ec64359_4088_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec64359_4088_1_824) (ec64359_4088_1_833 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_4088_1_1512) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec64359_4088_1_824 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec64359_4088_1_109) ec64359_4088_1_549 ec64359_4088_1_186 ec64359_4088_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_4088_1_824 ec64359_4088_1_109 ec64359_4088_1_116 (nat_lit 10000) (ec64359_4088_1_828 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_4088_1_1512)) (ec64359_4088_1_833 ec64359_4088_1_16 ec64359_4088_1_549 ec64359_4088_1_261 ec64359_4088_1_843) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_4088_1_549 ec64359_4088_1_109 Bool.false (nat_lit 10000) (nat_lit 0) ec64359_4088_1_492)))

private theorem ec64359_4088_1_1971 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec64359_4088_1_549) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec64359_4088_1_549 (ec64359_4088_1_45 q p) (ec64359_4088_1_26 q p) ec64359_4088_1_1965

private theorem ec64359_4088_1_1972 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_45 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_549 (ec64359_4088_1_45 q p) ec64359_4088_1_1965 (ec64359_4088_1_26 q p)

private theorem ec64359_4088_1_1974 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_323 q p).1 (ec64359_4088_1_1972 q p)

private theorem ec64359_4088_1_1992 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)

private theorem ec64359_4088_1_1993 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)

private theorem ec64359_4088_1_1994 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_626 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)

private theorem ec64359_4088_1_2000 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)

private theorem ec64359_4088_1_2003 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_4088_1_1996 q p P)

private theorem ec64359_4088_1_2005 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_1996 q p P)

private theorem ec64359_4088_1_2007 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_4088_1_1996 q p P)

private theorem ec64359_4088_1_2009 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_1996 q p P)

private theorem ec64359_4088_1_2011 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_1996 q p P)

private theorem ec64359_4088_1_2014 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_1996 q p P)

private theorem ec64359_4088_1_2015 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_1996 q p P)

private theorem ec64359_4088_1_2017 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_1996 q p P)

private theorem ec64359_4088_1_2019 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_628 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_395 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec64359_4088_1_628 q p) (ec64359_4088_1_395 q p) Bool.false (nat_lit 2) (nat_lit 1) (ec64359_4088_1_616 q p) (@Eq.refl Bool Bool.true)).1 (ec64359_4088_1_1974 q p)

private theorem ec64359_4088_1_2134 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_607 (ec64359_4088_1_1975 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_607 ec64359_4088_1_57 (ec64359_4088_1_1975 q p P) (ec64359_4088_1_2000 q p P)

private theorem ec64359_4088_1_2143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_583 (ec64359_4088_1_1963 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_583 (ec64359_4088_1_416 q p) (ec64359_4088_1_1963 q p P) (ec64359_4088_1_2134 q p P)

private theorem ec64359_4088_1_2176 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) ec64359_4088_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 ec64359_4088_1_569) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1993 q p P ec64359_4088_1_569 ec64359_4088_1_50 (ec64359_4088_1_1952 q p P) (ec64359_4088_1_2143 q p P)

private theorem ec64359_4088_1_2178 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_626 ec64359_4088_1_569) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1994 q p P ec64359_4088_1_569 ec64359_4088_1_50 (ec64359_4088_1_1952 q p P) (ec64359_4088_1_2143 q p P)

private theorem ec64359_4088_1_2181 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_569 (ec64359_4088_1_1952 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_569 ec64359_4088_1_50 (ec64359_4088_1_1952 q p P) (ec64359_4088_1_2143 q p P)

private theorem ec64359_4088_1_2223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) ec64359_4088_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 ec64359_4088_1_554) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1993 q p P ec64359_4088_1_554 ec64359_4088_1_56 (ec64359_4088_1_1942 q p P) (ec64359_4088_1_2181 q p P)

private theorem ec64359_4088_1_2224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_554 (ec64359_4088_1_1942 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_554 ec64359_4088_1_56 (ec64359_4088_1_1942 q p P) (ec64359_4088_1_2181 q p P)

private theorem ec64359_4088_1_2266 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_542 (ec64359_4088_1_1941 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_542 (ec64359_4088_1_450 q p) (ec64359_4088_1_1941 q p P) (ec64359_4088_1_2224 q p P)

private theorem ec64359_4088_1_2306 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec64359_4088_1_50 ec64359_4088_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1176 ec64359_4088_1_1125) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2007 q p P ec64359_4088_1_96 ec64359_4088_1_50 ec64359_4088_1_1176 ec64359_4088_1_1125 (ec64359_4088_1_2005 q p P ec64359_4088_1_57 ec64359_4088_1_1151 (nat_lit 4) (ec64359_4088_1_1994 q p P ec64359_4088_1_607 ec64359_4088_1_57 (ec64359_4088_1_1975 q p P) (ec64359_4088_1_2000 q p P))) (ec64359_4088_1_2176 q p P)

private theorem ec64359_4088_1_2309 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1176 ec64359_4088_1_1125) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2306 q p P ec64359_4088_1_162

private theorem ec64359_4088_1_2319 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_531 (ec64359_4088_1_1938 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_531 (ec64359_4088_1_613 P) (ec64359_4088_1_1938 q p P) (ec64359_4088_1_2266 q p P)

private theorem ec64359_4088_1_2344 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.mul (Nat.succ (nat_lit 191)) ec64359_4088_1_1543) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2014 q p P ec64359_4088_1_1543 Bool.false (nat_lit 191) (ec64359_4088_1_2309 q p P)

private theorem ec64359_4088_1_2378 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (ec64359_4088_1_419 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 ec64359_4088_1_506) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1993 q p P ec64359_4088_1_506 (ec64359_4088_1_419 q p) (ec64359_4088_1_1937 q p P) (ec64359_4088_1_2319 q p P)

private theorem ec64359_4088_1_2383 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_506 (ec64359_4088_1_1937 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_506 (ec64359_4088_1_419 q p) (ec64359_4088_1_1937 q p P) (ec64359_4088_1_2319 q p P)

private theorem ec64359_4088_1_2394 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) ec64359_4088_1_55 ec64359_4088_1_923 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_419 q p) ec64359_4088_1_55) (Nat.add ec64359_4088_1_1034 ec64359_4088_1_923) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2011 q p P (ec64359_4088_1_419 q p) ec64359_4088_1_55 ec64359_4088_1_1034 ec64359_4088_1_923 (ec64359_4088_1_2378 q p P)

private theorem ec64359_4088_1_2419 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_498 (ec64359_4088_1_1902 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_498 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1902 q p P) (ec64359_4088_1_2383 q p P)

private theorem ec64359_4088_1_2463 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_469 (ec64359_4088_1_1879 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_469 (ec64359_4088_1_72 q p) (ec64359_4088_1_1879 q p P) (ec64359_4088_1_2419 q p P)

private theorem ec64359_4088_1_2467 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (ec64359_4088_1_72 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 ec64359_4088_1_469) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1993 q p P ec64359_4088_1_469 (ec64359_4088_1_72 q p) (ec64359_4088_1_1879 q p P) (ec64359_4088_1_2419 q p P)

private theorem ec64359_4088_1_2528 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_455 (ec64359_4088_1_1859 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_455 (ec64359_4088_1_418 q p) (ec64359_4088_1_1859 q p P) (ec64359_4088_1_2463 q p P)

private theorem ec64359_4088_1_2565 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_442 (ec64359_4088_1_1849 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_442 ec64359_4088_1_560 (ec64359_4088_1_1849 q p P) (ec64359_4088_1_2528 q p P)

private theorem ec64359_4088_1_2566 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_626 ec64359_4088_1_442) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1994 q p P ec64359_4088_1_442 ec64359_4088_1_560 (ec64359_4088_1_1849 q p P) (ec64359_4088_1_2528 q p P)

private theorem ec64359_4088_1_2592 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (ec64359_4088_1_72 q p) ec64359_4088_1_979 → @LE.le Real Real.instLE ec64359_4088_1_560 (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_933 ec64359_4088_1_979) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2017 q p P ec64359_4088_1_560 (ec64359_4088_1_72 q p) ec64359_4088_1_933 ec64359_4088_1_979 (ec64359_4088_1_2566 q p P)

private theorem ec64359_4088_1_2600 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_406 (ec64359_4088_1_1845 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_406 ec64359_4088_1_55 (ec64359_4088_1_1845 q p P) (ec64359_4088_1_2565 q p P)

private theorem ec64359_4088_1_2602 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_626 ec64359_4088_1_406) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1994 q p P ec64359_4088_1_406 ec64359_4088_1_55 (ec64359_4088_1_1845 q p P) (ec64359_4088_1_2565 q p P)

private theorem ec64359_4088_1_2605 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) ec64359_4088_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 ec64359_4088_1_406) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1993 q p P ec64359_4088_1_406 ec64359_4088_1_55 (ec64359_4088_1_1845 q p P) (ec64359_4088_1_2565 q p P)

private theorem ec64359_4088_1_2631 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec64359_4088_1_55)) (Nat.mul (nat_lit 4) ec64359_4088_1_914) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2005 q p P ec64359_4088_1_55 ec64359_4088_1_914 (nat_lit 4) (ec64359_4088_1_2602 q p P)

private theorem ec64359_4088_1_2637 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_392 (ec64359_4088_1_1838 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_392 (ec64359_4088_1_664 q p) (ec64359_4088_1_1838 q p P) (ec64359_4088_1_2600 q p P)

private theorem ec64359_4088_1_2638 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_664 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_626 ec64359_4088_1_392) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1994 q p P ec64359_4088_1_392 (ec64359_4088_1_664 q p) (ec64359_4088_1_1838 q p P) (ec64359_4088_1_2600 q p P)

private theorem ec64359_4088_1_2663 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_50) ec64359_4088_1_1126 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_4088_1_102 ec64359_4088_1_50)) (Nat.add ec64359_4088_1_948 ec64359_4088_1_1126) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec64359_4088_1_1996 q p P) ec64359_4088_1_102 ec64359_4088_1_50 ec64359_4088_1_948 ec64359_4088_1_1126 (ec64359_4088_1_2631 q p P)

private theorem ec64359_4088_1_2676 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (ec64359_4088_1_477 q p) ec64359_4088_1_1371 → @Eq Real (ec64359_4088_1_664 q p) (ec64359_4088_1_477 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_907 ec64359_4088_1_1371) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2003 q p P (ec64359_4088_1_664 q p) (ec64359_4088_1_477 q p) ec64359_4088_1_907 ec64359_4088_1_1371 (ec64359_4088_1_2638 q p P)

private theorem ec64359_4088_1_2695 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_357 (ec64359_4088_1_1785 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_357 (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1785 q p P) (ec64359_4088_1_2637 q p P)

private theorem ec64359_4088_1_2732 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_347 (ec64359_4088_1_1775 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_347 (ec64359_4088_1_420 q p) (ec64359_4088_1_1775 q p P) (ec64359_4088_1_2695 q p P)

private theorem ec64359_4088_1_2781 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_301 (ec64359_4088_1_1763 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_301 (ec64359_4088_1_454 q p) (ec64359_4088_1_1763 q p P) (ec64359_4088_1_2732 q p P)

private theorem ec64359_4088_1_2826 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_227 (ec64359_4088_1_1748 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_227 (ec64359_4088_1_458 q p) (ec64359_4088_1_1748 q p P) (ec64359_4088_1_2781 q p P)

private theorem ec64359_4088_1_2860 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_403) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_626 ec64359_4088_1_173) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1994 q p P ec64359_4088_1_173 ec64359_4088_1_403 (ec64359_4088_1_1738 q p P) (ec64359_4088_1_2826 q p P)

private theorem ec64359_4088_1_2879 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_4088_1_102 ec64359_4088_1_50)) (Nat.add ec64359_4088_1_948 ec64359_4088_1_1126) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2663 q p P (ec64359_4088_1_2178 q p P)

private theorem ec64359_4088_1_2881 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec64359_4088_1_403)) (Nat.mul (nat_lit 594) ec64359_4088_1_765) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2005 q p P ec64359_4088_1_403 ec64359_4088_1_765 (nat_lit 594) (ec64359_4088_1_2860 q p P)

private theorem ec64359_4088_1_2940 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) ec64359_4088_1_56 ec64359_4088_1_1109 → @Eq Real ec64359_4088_1_56 ec64359_4088_1_265 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1432 ec64359_4088_1_1109) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2007 q p P ec64359_4088_1_265 ec64359_4088_1_56 ec64359_4088_1_1432 ec64359_4088_1_1109 (ec64359_4088_1_2879 q p P)

private theorem ec64359_4088_1_2941 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) ec64359_4088_1_90 ec64359_4088_1_1166 → @LE.le Real Real.instLE ec64359_4088_1_436 ec64359_4088_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_786 ec64359_4088_1_1166) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2017 q p P ec64359_4088_1_436 ec64359_4088_1_90 ec64359_4088_1_786 ec64359_4088_1_1166 (ec64359_4088_1_2881 q p P)

private theorem ec64359_4088_1_3079 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec64359_4088_1_436 ec64359_4088_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_786 ec64359_4088_1_1166) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2941 q p P (ec64359_4088_1_2009 q p P ec64359_4088_1_57 ec64359_4088_1_1160 (nat_lit 256) (ec64359_4088_1_1993 q p P ec64359_4088_1_607 ec64359_4088_1_57 (ec64359_4088_1_1975 q p P) (ec64359_4088_1_2000 q p P)))

private theorem ec64359_4088_1_3081 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_786 ec64359_4088_1_1166) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3079 q p P ec64359_4088_1_282

private theorem ec64359_4088_1_3116 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_419 q p) ec64359_4088_1_55) (Nat.add ec64359_4088_1_1034 ec64359_4088_1_923) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2394 q p P (ec64359_4088_1_2605 q p P)

private theorem ec64359_4088_1_3119 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.mul (Nat.succ (nat_lit 2)) ec64359_4088_1_1387) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2014 q p P ec64359_4088_1_1387 Bool.false (nat_lit 2) (ec64359_4088_1_3081 q p P)

private theorem ec64359_4088_1_3159 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) ec64359_4088_1_1703 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1406 ec64359_4088_1_1703) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2015 q p P ec64359_4088_1_1406 ec64359_4088_1_1703 Bool.false Bool.false (ec64359_4088_1_3119 q p P)

private theorem ec64359_4088_1_3175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec64359_4088_1_560 (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_933 ec64359_4088_1_979) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2592 q p P (ec64359_4088_1_2467 q p P)

private theorem ec64359_4088_1_3201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_933 ec64359_4088_1_979) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3175 q p P (ec64359_4088_1_1971 q p)

private theorem ec64359_4088_1_3209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec64359_4088_1_56 ec64359_4088_1_265 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1432 ec64359_4088_1_1109) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2940 q p P (ec64359_4088_1_2223 q p P)

private theorem ec64359_4088_1_3211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1432 ec64359_4088_1_1109) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3209 q p P ec64359_4088_1_276

private theorem ec64359_4088_1_3220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.mul (Nat.succ (nat_lit 191)) ec64359_4088_1_1357) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2014 q p P ec64359_4088_1_1357 Bool.false (nat_lit 191) (ec64359_4088_1_3201 q p P)

private theorem ec64359_4088_1_3223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.mul (Nat.succ (nat_lit 191)) ec64359_4088_1_1617) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2014 q p P ec64359_4088_1_1617 Bool.false (nat_lit 191) (ec64359_4088_1_3211 q p P)

private theorem ec64359_4088_1_3230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) ec64359_4088_1_1607 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1376 ec64359_4088_1_1607) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2015 q p P ec64359_4088_1_1376 ec64359_4088_1_1607 Bool.false Bool.false (ec64359_4088_1_3220 q p P)

private theorem ec64359_4088_1_3258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) ec64359_4088_1_1558 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1628 ec64359_4088_1_1558) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2015 q p P ec64359_4088_1_1628 ec64359_4088_1_1558 Bool.false Bool.false (ec64359_4088_1_3223 q p P)

private theorem ec64359_4088_1_3405 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1628 ec64359_4088_1_1558) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3258 q p P (ec64359_4088_1_2344 q p P)

private theorem ec64359_4088_1_3413 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) ec64359_4088_1_1764 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1719 ec64359_4088_1_1764) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2015 q p P ec64359_4088_1_1719 ec64359_4088_1_1764 Bool.false Bool.false (ec64359_4088_1_3405 q p P)

private theorem ec64359_4088_1_3426 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_664 q p) (ec64359_4088_1_477 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_907 ec64359_4088_1_1371) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2676 q p P (ec64359_4088_1_3116 q p P)

private theorem ec64359_4088_1_3427 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_907 ec64359_4088_1_1371) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3426 q p P (ec64359_4088_1_2019 q p)

private theorem ec64359_4088_1_3431 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.mul (Nat.succ (nat_lit 63)) ec64359_4088_1_1603) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2014 q p P ec64359_4088_1_1603 Bool.false (nat_lit 63) (ec64359_4088_1_3427 q p P)

private theorem ec64359_4088_1_3579 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1376 ec64359_4088_1_1607) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3230 q p P (ec64359_4088_1_3431 q p P)

private theorem ec64359_4088_1_3603 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1406 ec64359_4088_1_1703) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3159 q p P (ec64359_4088_1_3579 q p P)

private theorem ec64359_4088_1_3635 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1719 ec64359_4088_1_1764) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3413 q p P (ec64359_4088_1_3603 q p P)

private theorem ec64359_4088_1_3638_q846_oai :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) ec64359_4088_1_1921 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1899 ec64359_4088_1_1921) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2015 q p P ec64359_4088_1_1899 ec64359_4088_1_1921 Bool.false Bool.true (ec64359_4088_1_3635 q p P)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3638_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3638_q846_oai
