-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.zone_upper_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:24:33.414486+00:00
-- url     : https://prove2.me/submissions/31a6103d-0907-40cc-ac73-2848636eedd5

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
import Theorems.hex_96.hex_02.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_zone_band_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Zones
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private theorem ec64359_1088_1_27 :
    ∀ (b : Nat), @LE.le Nat instLENat ec64359_1088_1_16 b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec64359_1088_1_16) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec64359_1088_1_16

private theorem ec64359_1088_1_63 :
    ∀ (q i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1088_1_14 q) → @LE.le Real Real.instLE (ec64359_1088_1_11 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_1088_1_14 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1088_1_11 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_1088_1_14 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec64359_1088_1_11 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1088_1_14 q) → @LE.le Real Real.instLE (ec64359_1088_1_14 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1088_1_11 i) → @LE.le Real Real.instLE (ec64359_1088_1_11 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1088_1_14 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1088_1_11 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1088_1_14 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1088_1_11 i))))))))) :=
  fun (q i : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec64359_1088_1_14 q) (ec64359_1088_1_11 i)).2.2.2.2.2

private theorem ec64359_1088_1_65 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1088_1_3 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_1088_1_3 q p) ec64359_1088_1_16)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_1088_1_3 q p) ec64359_1088_1_16)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_1088_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1088_1_3 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1088_1_3 q p) → @LE.le Real Real.instLE (ec64359_1088_1_3 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_1088_1_3 q p) ec64359_1088_1_16) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec64359_1088_1_3 q p) ec64359_1088_1_16 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_1088_1_78 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_1088_1_73 → @LE.le Real Real.instLE ec64359_1088_1_73 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_1088_1_73

private theorem ec64359_1088_1_87 :
    ∀ (q : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec64359_1088_1_71 (ec64359_1088_1_14 q)) (ec64359_1088_1_14 q) Bool.false (nat_lit 100) (nat_lit 1) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec64359_1088_1_71 (ec64359_1088_1_14 q) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

private theorem ec64359_1088_1_111 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_1088_1_19 ec64359_1088_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_1088_1_19 ec64359_1088_1_100) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_1088_1_19 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec64359_1088_1_19 ec64359_1088_1_100

private theorem ec64359_1088_1_112 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_1088_1_19 ec64359_1088_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_1088_1_19 ec64359_1088_1_100) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_1088_1_19 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec64359_1088_1_19 ec64359_1088_1_100

private theorem ec64359_1088_1_114 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_1088_1_19 ec64359_1088_1_100 ec64359_1088_1_19 ec64359_1088_1_100 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec64359_1088_1_19 ec64359_1088_1_100

private theorem ec64359_1088_1_124 :
    ∀ (q d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec64359_1088_1_20 (ec64359_1088_1_117 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec64359_1088_1_20 (ec64359_1088_1_117 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_1088_1_20 d) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec64359_1088_1_20 (ec64359_1088_1_117 q)

private theorem ec64359_1088_1_127 :
    ∀ (q : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec64359_1088_1_20 (ec64359_1088_1_117 q) ec64359_1088_1_20 (ec64359_1088_1_117 q) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec64359_1088_1_20 (ec64359_1088_1_117 q)

private theorem ec64359_1088_1_130 :
    ∀ (q d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec64359_1088_1_20 (ec64359_1088_1_117 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec64359_1088_1_20 (ec64359_1088_1_117 q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_1088_1_20 d) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec64359_1088_1_20 (ec64359_1088_1_117 q)

private theorem ec64359_1088_1_136 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_1088_1_17 ec64359_1088_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_1088_1_17 ec64359_1088_1_131) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_1088_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec64359_1088_1_17 ec64359_1088_1_131

private theorem ec64359_1088_1_137 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_1088_1_17 ec64359_1088_1_131 ec64359_1088_1_17 ec64359_1088_1_131 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec64359_1088_1_17 ec64359_1088_1_131

private theorem ec64359_1088_1_139 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_1088_1_17 ec64359_1088_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_1088_1_17 ec64359_1088_1_131) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_1088_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec64359_1088_1_17 ec64359_1088_1_131

private theorem ec64359_1088_1_163 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_1088_1_19 ec64359_1088_1_100 ec64359_1088_1_1 ec64359_1088_1_58 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec64359_1088_1_19 ec64359_1088_1_100 ec64359_1088_1_1 ec64359_1088_1_73 ec64359_1088_1_58 ec64359_1088_1_114

private theorem ec64359_1088_1_170 :
    ∀ (q : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec64359_1088_1_20 (ec64359_1088_1_117 q) ec64359_1088_1_2 (ec64359_1088_1_53 q) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec64359_1088_1_20 (ec64359_1088_1_117 q) ec64359_1088_1_2 (ec64359_1088_1_89 q) (ec64359_1088_1_53 q) (ec64359_1088_1_127 q)

private theorem ec64359_1088_1_175 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_1088_1_17 ec64359_1088_1_131 ec64359_1088_1_6 ec64359_1088_1_55 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec64359_1088_1_17 ec64359_1088_1_131 ec64359_1088_1_6 ec64359_1088_1_102 ec64359_1088_1_55 ec64359_1088_1_137

private theorem ec64359_1088_1_188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_1088_1_82 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i)

private theorem ec64359_1088_1_189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i)

private theorem ec64359_1088_1_190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i)

private theorem ec64359_1088_1_192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_1088_1_82 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i)

private theorem ec64359_1088_1_193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1088_1_191 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1088_1_191 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_1088_1_191 q p i)

private theorem ec64359_1088_1_194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1088_1_191 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1088_1_191 q p i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_1088_1_191 q p i)

private theorem ec64359_1088_1_195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1088_1_191 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1088_1_191 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1088_1_191 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec64359_1088_1_191 q p i)

private theorem ec64359_1088_1_196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1088_1_191 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1088_1_191 q p i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_1088_1_191 q p i)

private theorem ec64359_1088_1_197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_1088_1_191 q p i)

private theorem ec64359_1088_1_198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1088_1_191 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1088_1_191 q p i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_1088_1_191 q p i)

private theorem ec64359_1088_1_199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_1088_1_191 q p i)

private theorem ec64359_1088_1_203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) ec64359_1088_1_81 (ec64359_1088_1_186 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_190 q p i ec64359_1088_1_81 ec64359_1088_1_9 (ec64359_1088_1_186 q p i) (ec64359_1088_1_189 q p i)

private theorem ec64359_1088_1_204 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_1088_1_73 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec64359_1088_1_19 ec64359_1088_1_100 (Nat.add ec64359_1088_1_61 ec64359_1088_1_72) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_1088_1_73 (nat_lit 0) (ec64359_1088_1_28 ec64359_1088_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec64359_1088_1_113) (ec64359_1088_1_112 ec64359_1088_1_1 ec64359_1088_1_73 ec64359_1088_1_58 ec64359_1088_1_114) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_1088_1_113 ec64359_1088_1_61 ec64359_1088_1_72 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_1088_1_113 ec64359_1088_1_46 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec64359_1088_1_113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_1088_1_24 (nat_lit 0) ec64359_1088_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec64359_1088_1_113) (ec64359_1088_1_111 (nat_lit 1) ec64359_1088_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec64359_1088_1_163) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec64359_1088_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec64359_1088_1_24) ec64359_1088_1_73 ec64359_1088_1_47 ec64359_1088_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_1088_1_113 ec64359_1088_1_24 ec64359_1088_1_39 (nat_lit 2) (ec64359_1088_1_112 (nat_lit 1) ec64359_1088_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec64359_1088_1_163)) (ec64359_1088_1_111 ec64359_1088_1_1 ec64359_1088_1_73 ec64359_1088_1_58 ec64359_1088_1_114) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_1088_1_73 ec64359_1088_1_24 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))

private theorem ec64359_1088_1_205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_1088_1_14 q) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1088_1_78 (ec64359_1088_1_14 q) ec64359_1088_1_204 (ec64359_1088_1_27 q (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.q_ge q p))

private theorem ec64359_1088_1_206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) ec64359_1088_1_80 (ec64359_1088_1_184 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_190 q p i ec64359_1088_1_80 ec64359_1088_1_10 (ec64359_1088_1_184 q p i) (ec64359_1088_1_203 q p i)

private theorem ec64359_1088_1_207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) ec64359_1088_1_76 (ec64359_1088_1_182 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_190 q p i ec64359_1088_1_76 ec64359_1088_1_15 (ec64359_1088_1_182 q p i) (ec64359_1088_1_206 q p i)

private theorem ec64359_1088_1_208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) ec64359_1088_1_70 (ec64359_1088_1_179 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_190 q p i ec64359_1088_1_70 ec64359_1088_1_13 (ec64359_1088_1_179 q p i) (ec64359_1088_1_207 q p i)

private theorem ec64359_1088_1_209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) ec64359_1088_1_67 (ec64359_1088_1_178 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_190 q p i ec64359_1088_1_67 (ec64359_1088_1_94 q) (ec64359_1088_1_178 q p i) (ec64359_1088_1_208 q p i)

private theorem ec64359_1088_1_210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) ec64359_1088_1_66 (ec64359_1088_1_173 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_190 q p i ec64359_1088_1_66 (ec64359_1088_1_43 q p) (ec64359_1088_1_173 q p i) (ec64359_1088_1_209 q p i)

private theorem ec64359_1088_1_211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) ec64359_1088_1_64 (ec64359_1088_1_169 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_190 q p i ec64359_1088_1_64 (ec64359_1088_1_30 i) (ec64359_1088_1_169 q p i) (ec64359_1088_1_210 q p i)

private theorem ec64359_1088_1_212 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) ec64359_1088_1_57 (ec64359_1088_1_166 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_190 q p i ec64359_1088_1_57 (ec64359_1088_1_33 q) (ec64359_1088_1_166 q p i) (ec64359_1088_1_211 q p i)

private theorem ec64359_1088_1_213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) ec64359_1088_1_44 (ec64359_1088_1_148 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_190 q p i ec64359_1088_1_44 (ec64359_1088_1_90 q i) (ec64359_1088_1_148 q p) (ec64359_1088_1_212 q p i)

private theorem ec64359_1088_1_214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) ec64359_1088_1_35 (ec64359_1088_1_142 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_190 q p i ec64359_1088_1_35 (ec64359_1088_1_22 q p) (ec64359_1088_1_142 q p) (ec64359_1088_1_213 q p i)

private theorem ec64359_1088_1_215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i)) (ec64359_1088_1_22 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_1088_1_82 ec64359_1088_1_35) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_188 q p i ec64359_1088_1_35 (ec64359_1088_1_22 q p) (ec64359_1088_1_142 q p) (ec64359_1088_1_213 q p i)

private theorem ec64359_1088_1_216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) ec64359_1088_1_21 ec64359_1088_1_105 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_190 q p i ec64359_1088_1_21 (ec64359_1088_1_79 q p) ec64359_1088_1_105 (ec64359_1088_1_214 q p i)

private theorem ec64359_1088_1_217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_1088_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_1088_1_82 ec64359_1088_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_192 q p i ec64359_1088_1_0 ec64359_1088_1_77 ec64359_1088_1_56 (ec64359_1088_1_216 q p i)

private theorem ec64359_1088_1_218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) ec64359_1088_1_0 ec64359_1088_1_56 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_190 q p i ec64359_1088_1_0 ec64359_1088_1_77 ec64359_1088_1_56 (ec64359_1088_1_216 q p i)

private theorem ec64359_1088_1_219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) ec64359_1088_1_153 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_172 ec64359_1088_1_153) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_199 q p i ec64359_1088_1_172 ec64359_1088_1_153 Bool.false Bool.false (ec64359_1088_1_197 q p i ec64359_1088_1_171 Bool.false (nat_lit 127) (ec64359_1088_1_196 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_1088_1_32 ec64359_1088_1_10) ec64359_1088_1_13 ec64359_1088_1_160 ec64359_1088_1_120 (ec64359_1088_1_195 q p i ec64359_1088_1_32 ec64359_1088_1_10 ec64359_1088_1_128 ec64359_1088_1_126 (ec64359_1088_1_193 q p i ec64359_1088_1_15 ec64359_1088_1_122 (nat_lit 2) (ec64359_1088_1_192 q p i ec64359_1088_1_76 ec64359_1088_1_15 (ec64359_1088_1_182 q p i) (ec64359_1088_1_206 q p i))) (ec64359_1088_1_192 q p i ec64359_1088_1_80 ec64359_1088_1_10 (ec64359_1088_1_184 q p i) (ec64359_1088_1_203 q p i))) (ec64359_1088_1_188 q p i ec64359_1088_1_70 ec64359_1088_1_13 (ec64359_1088_1_179 q p i) (ec64359_1088_1_207 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))))

private theorem ec64359_1088_1_220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real ec64359_1088_1_15 ec64359_1088_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_92 ec64359_1088_1_123) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_196 q p i ec64359_1088_1_77 ec64359_1088_1_15 ec64359_1088_1_92 ec64359_1088_1_123 (ec64359_1088_1_217 q p i) (ec64359_1088_1_188 q p i ec64359_1088_1_76 ec64359_1088_1_15 (ec64359_1088_1_182 q p i) (ec64359_1088_1_206 q p i))

private theorem ec64359_1088_1_221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_92 ec64359_1088_1_123) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_220 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec64359_1088_1_222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) ec64359_1088_1_154 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_158 ec64359_1088_1_154) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_199 q p i ec64359_1088_1_158 ec64359_1088_1_154 Bool.false Bool.false (ec64359_1088_1_194 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec64359_1088_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec64359_1088_1_9) ec64359_1088_1_96 ec64359_1088_1_135 (ec64359_1088_1_193 q p i ec64359_1088_1_77 ec64359_1088_1_92 (nat_lit 594) (ec64359_1088_1_217 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_1088_1_191 q p i) ec64359_1088_1_9 ec64359_1088_1_132 (nat_lit 256) (ec64359_1088_1_188 q p i ec64359_1088_1_81 ec64359_1088_1_9 (ec64359_1088_1_186 q p i) (ec64359_1088_1_189 q p i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)

private theorem ec64359_1088_1_223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LE.le Real Real.instLE (ec64359_1088_1_94 q) (ec64359_1088_1_22 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_119 ec64359_1088_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_194 q p i (ec64359_1088_1_94 q) (ec64359_1088_1_22 q p) ec64359_1088_1_119 ec64359_1088_1_99 (ec64359_1088_1_192 q p i ec64359_1088_1_67 (ec64359_1088_1_94 q) (ec64359_1088_1_178 q p i) (ec64359_1088_1_208 q p i)) (ec64359_1088_1_215 q p i)

private theorem ec64359_1088_1_224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.mul (Nat.succ (nat_lit 255)) ec64359_1088_1_151) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_197 q p i ec64359_1088_1_151 Bool.false (nat_lit 255) (ec64359_1088_1_221 q p i)

private theorem ec64359_1088_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1088_1_191 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_1088_1_33 q) (ec64359_1088_1_30 i)) (Nat.add ec64359_1088_1_107 ec64359_1088_1_109) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_1088_1_191 q p i) (ec64359_1088_1_33 q) (ec64359_1088_1_30 i) ec64359_1088_1_107 ec64359_1088_1_109 (ec64359_1088_1_188 q p i ec64359_1088_1_57 (ec64359_1088_1_33 q) (ec64359_1088_1_166 q p i) (ec64359_1088_1_211 q p i)) (ec64359_1088_1_188 q p i ec64359_1088_1_64 (ec64359_1088_1_30 i) (ec64359_1088_1_169 q p i) (ec64359_1088_1_210 q p i))

private theorem ec64359_1088_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LE.le Real Real.instLE (ec64359_1088_1_43 q p) (ec64359_1088_1_22 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_115 ec64359_1088_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_194 q p i (ec64359_1088_1_43 q p) (ec64359_1088_1_22 q p) ec64359_1088_1_115 ec64359_1088_1_99 (ec64359_1088_1_192 q p i ec64359_1088_1_66 (ec64359_1088_1_43 q p) (ec64359_1088_1_173 q p i) (ec64359_1088_1_209 q p i)) (ec64359_1088_1_215 q p i)

private theorem ec64359_1088_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_115 ec64359_1088_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_226 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_1088_1_34 q p) (ec64359_1088_1_3 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_le q p) (ec64359_1088_1_78 (ec64359_1088_1_34 q p) ec64359_1088_1_204 (ec64359_1088_1_27 (ec64359_1088_1_8 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p))))

private theorem ec64359_1088_1_228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.mul (Nat.succ (nat_lit 127)) ec64359_1088_1_147) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_197 q p i ec64359_1088_1_147 Bool.false (nat_lit 127) (ec64359_1088_1_227 q p i)

private theorem ec64359_1088_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LT.lt Real Real.instLT (ec64359_1088_1_79 q p) (ec64359_1088_1_90 q i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_97 ec64359_1088_1_103) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_198 q p i (ec64359_1088_1_79 q p) (ec64359_1088_1_90 q i) ec64359_1088_1_97 ec64359_1088_1_103 (ec64359_1088_1_192 q p i ec64359_1088_1_21 (ec64359_1088_1_79 q p) ec64359_1088_1_105 (ec64359_1088_1_214 q p i)) (ec64359_1088_1_188 q p i ec64359_1088_1_44 (ec64359_1088_1_90 q i) (ec64359_1088_1_148 q p) (ec64359_1088_1_212 q p i))

private theorem ec64359_1088_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_119 ec64359_1088_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_223 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_1088_1_89 q) (ec64359_1088_1_3 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.q_bound q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec64359_1088_1_20 (ec64359_1088_1_117 q) (Nat.add ec64359_1088_1_62 ec64359_1088_1_68) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_1088_1_89 q) (nat_lit 0) (ec64359_1088_1_29 ec64359_1088_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_1088_1_125 q)) (ec64359_1088_1_124 q ec64359_1088_1_2 (ec64359_1088_1_89 q) (ec64359_1088_1_53 q) (ec64359_1088_1_127 q)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_1088_1_125 q) ec64359_1088_1_62 ec64359_1088_1_68 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_1088_1_125 q) ec64359_1088_1_52 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_1088_1_125 q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_1088_1_14 q) (nat_lit 0) ec64359_1088_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_1088_1_125 q)) (ec64359_1088_1_130 q (nat_lit 1) (ec64359_1088_1_14 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec64359_1088_1_170 q)) (ec64359_1088_1_205 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_1088_1_125 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec64359_1088_1_14 q)) (ec64359_1088_1_89 q) ec64359_1088_1_54 ec64359_1088_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_1088_1_125 q) (ec64359_1088_1_14 q) ec64359_1088_1_40 (nat_lit 100) (ec64359_1088_1_124 q (nat_lit 1) (ec64359_1088_1_14 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec64359_1088_1_170 q))) (ec64359_1088_1_130 q ec64359_1088_1_2 (ec64359_1088_1_89 q) (ec64359_1088_1_53 q) (ec64359_1088_1_127 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec64359_1088_1_89 q) (ec64359_1088_1_14 q) Bool.false (nat_lit 100) (nat_lit 0) (ec64359_1088_1_87 q))))))

private theorem ec64359_1088_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real (ec64359_1088_1_94 q) (ec64359_1088_1_38 q ec64359_1088_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_156 ec64359_1088_1_118) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_196 q p i (ec64359_1088_1_38 q ec64359_1088_1_13) (ec64359_1088_1_94 q) ec64359_1088_1_156 ec64359_1088_1_118 (ec64359_1088_1_195 q p i (ec64359_1088_1_33 q) ec64359_1088_1_13 ec64359_1088_1_108 ec64359_1088_1_121 (ec64359_1088_1_192 q p i ec64359_1088_1_57 (ec64359_1088_1_33 q) (ec64359_1088_1_166 q p i) (ec64359_1088_1_211 q p i)) (ec64359_1088_1_192 q p i ec64359_1088_1_70 ec64359_1088_1_13 (ec64359_1088_1_179 q p i) (ec64359_1088_1_207 q p i))) (ec64359_1088_1_188 q p i ec64359_1088_1_67 (ec64359_1088_1_94 q) (ec64359_1088_1_178 q p i) (ec64359_1088_1_208 q p i))

private theorem ec64359_1088_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) ec64359_1088_1_159 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_152 ec64359_1088_1_159) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_199 q p i ec64359_1088_1_152 ec64359_1088_1_159 Bool.false Bool.true (ec64359_1088_1_228 q p i)

private theorem ec64359_1088_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.mul (Nat.succ (nat_lit 127)) ec64359_1088_1_150) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_197 q p i ec64359_1088_1_150 Bool.false (nat_lit 127) (ec64359_1088_1_230 q p i)

private theorem ec64359_1088_1_234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real (ec64359_1088_1_79 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_1088_1_22 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_106 ec64359_1088_1_95) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_196 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_1088_1_22 q p)) (ec64359_1088_1_79 q p) ec64359_1088_1_106 ec64359_1088_1_95 (ec64359_1088_1_193 q p i (ec64359_1088_1_22 q p) ec64359_1088_1_101 (nat_lit 2) (ec64359_1088_1_192 q p i ec64359_1088_1_35 (ec64359_1088_1_22 q p) (ec64359_1088_1_142 q p) (ec64359_1088_1_213 q p i))) (ec64359_1088_1_188 q p i ec64359_1088_1_21 (ec64359_1088_1_79 q p) ec64359_1088_1_105 (ec64359_1088_1_214 q p i))

private theorem ec64359_1088_1_235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_106 ec64359_1088_1_95) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_234 q p i (ec64359_1088_1_65 q p).2.1

private theorem ec64359_1088_1_236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.mul (Nat.succ (nat_lit 127)) ec64359_1088_1_143) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_197 q p i ec64359_1088_1_143 Bool.false (nat_lit 127) (ec64359_1088_1_235 q p i)

private theorem ec64359_1088_1_237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_156 ec64359_1088_1_118) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_231 q p i ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec64359_1088_1_89 q) (ec64359_1088_1_14 q) Bool.false (nat_lit 100) (nat_lit 1) (ec64359_1088_1_87 q) (@Eq.refl Bool Bool.true)).1 (ec64359_1088_1_205 q p))

private theorem ec64359_1088_1_238 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.mul (Nat.succ (nat_lit 127)) ec64359_1088_1_167) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_197 q p i ec64359_1088_1_167 Bool.false (nat_lit 127) (ec64359_1088_1_237 q p i)

private theorem ec64359_1088_1_239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) ec64359_1088_1_180 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_145 ec64359_1088_1_180) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_199 q p i ec64359_1088_1_145 ec64359_1088_1_180 Bool.false Bool.false (ec64359_1088_1_236 q p i)

private theorem ec64359_1088_1_240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real ec64359_1088_1_77 ec64359_1088_1_24 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_86 ec64359_1088_1_93) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_196 q p i ec64359_1088_1_24 ec64359_1088_1_77 ec64359_1088_1_86 ec64359_1088_1_93 (ec64359_1088_1_192 q p i (nat_lit 1) ec64359_1088_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13968)) (ec64359_1088_1_218 q p i)) (ec64359_1088_1_188 q p i ec64359_1088_1_0 ec64359_1088_1_77 ec64359_1088_1_56 (ec64359_1088_1_216 q p i))

private theorem ec64359_1088_1_241 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_86 ec64359_1088_1_93) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_240 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_1088_1_77 ec64359_1088_1_24 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec64359_1088_1_242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.mul (Nat.succ (nat_lit 849)) ec64359_1088_1_140) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_197 q p i ec64359_1088_1_140 Bool.false (nat_lit 849) (ec64359_1088_1_241 q p i)

private theorem ec64359_1088_1_243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real (ec64359_1088_1_90 q i) (ec64359_1088_1_38 q (ec64359_1088_1_30 i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_104 ec64359_1088_1_149) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_1088_1_191 q p i) (ec64359_1088_1_90 q i) (ec64359_1088_1_38 q (ec64359_1088_1_30 i)) ec64359_1088_1_104 ec64359_1088_1_149 (ec64359_1088_1_192 q p i ec64359_1088_1_44 (ec64359_1088_1_90 q i) (ec64359_1088_1_148 q p) (ec64359_1088_1_212 q p i)) (ec64359_1088_1_225 q p i)

private theorem ec64359_1088_1_244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_172 ec64359_1088_1_153) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_219 q p i (ec64359_1088_1_224 q p i)

private theorem ec64359_1088_1_245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_158 ec64359_1088_1_154) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_222 q p i (ec64359_1088_1_233 q p i)

private theorem ec64359_1088_1_246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_98 ec64359_1088_1_141) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_199 q p i ec64359_1088_1_98 ec64359_1088_1_141 Bool.true Bool.false (ec64359_1088_1_197 q p i ec64359_1088_1_91 Bool.true (nat_lit 849) (ec64359_1088_1_198 q p i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_1088_1_24 (nat_lit 0) ec64359_1088_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_1088_1_191 q p i)) (ec64359_1088_1_188 q p i (nat_lit 1) ec64359_1088_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13968)) (ec64359_1088_1_218 q p i)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec64359_1088_1_242 q p i)

private theorem ec64359_1088_1_247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_162 ec64359_1088_1_176) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_199 q p i ec64359_1088_1_162 ec64359_1088_1_176 Bool.false Bool.false (ec64359_1088_1_197 q p i ec64359_1088_1_161 Bool.false (nat_lit 127) (ec64359_1088_1_196 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec64359_1088_1_9) ec64359_1088_1_10 ec64359_1088_1_134 ec64359_1088_1_129 (ec64359_1088_1_193 q p i ec64359_1088_1_9 ec64359_1088_1_133 (nat_lit 2) (ec64359_1088_1_192 q p i ec64359_1088_1_81 ec64359_1088_1_9 (ec64359_1088_1_186 q p i) (ec64359_1088_1_189 q p i))) (ec64359_1088_1_188 q p i ec64359_1088_1_80 ec64359_1088_1_10 (ec64359_1088_1_184 q p i) (ec64359_1088_1_203 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (ec64359_1088_1_245 q p i)

private theorem ec64359_1088_1_248 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) ec64359_1088_1_200 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_183 ec64359_1088_1_200) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_199 q p i ec64359_1088_1_183 ec64359_1088_1_200 Bool.false Bool.true (ec64359_1088_1_247 q p i)

private theorem ec64359_1088_1_249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_145 ec64359_1088_1_180) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_239 q p i (ec64359_1088_1_244 q p i)

private theorem ec64359_1088_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_152 ec64359_1088_1_159) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_232 q p i (ec64359_1088_1_246 q p i)

private theorem ec64359_1088_1_251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) ec64359_1088_1_185 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_177 ec64359_1088_1_185) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_199 q p i ec64359_1088_1_177 ec64359_1088_1_185 Bool.true Bool.false (ec64359_1088_1_250 q p i)

private theorem ec64359_1088_1_252 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_177 ec64359_1088_1_185) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_251 q p i (ec64359_1088_1_249 q p i)

private theorem ec64359_1088_1_253 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) ec64359_1088_1_202 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add ec64359_1088_1_201 ec64359_1088_1_202) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_199 q p i ec64359_1088_1_201 ec64359_1088_1_202 Bool.true Bool.true (ec64359_1088_1_252 q p i)

private theorem ec64359_1088_1_256 :
    ∀ (q i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1088_1_14 q) → @LE.le Real Real.instLE (ec64359_1088_1_11 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_1088_1_14 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1088_1_11 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_1088_1_14 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec64359_1088_1_11 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1088_1_14 q) → @LE.le Real Real.instLE (ec64359_1088_1_14 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1088_1_11 i) → @LE.le Real Real.instLE (ec64359_1088_1_11 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1088_1_14 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1088_1_11 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1088_1_14 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1088_1_11 i))))))))) :=
  fun (q i : Nat) ↦ ec64359_1088_1_63 q i

private theorem ec64359_1088_1_259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_197 q p i

private theorem ec64359_1088_1_260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1088_1_191 q p i) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec64359_1088_1_199 q p i

private theorem ec64359_1088_1_261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec64359_1088_1_88 q i) (ec64359_1088_1_75 q p)) → @LT.lt Real Real.instLT (ec64359_1088_1_257 q p) (ec64359_1088_1_255 q i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec64359_1088_1_88 q i) (ec64359_1088_1_75 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec64359_1088_1_255 q i) (ec64359_1088_1_257 q p) h

private theorem ec64359_1088_1_262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec64359_1088_1_88 q i) (ec64359_1088_1_75 q p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_1088_1_255 q i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec64359_1088_1_88 q i) (ec64359_1088_1_75 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_1088_1_257 q p) (ec64359_1088_1_255 q i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec64359_1088_1_254 q p) ec64359_1088_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1 (ec64359_1088_1_261 q p i h)

private theorem ec64359_1088_1_263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LE.le Nat instLENat i (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p) → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec64359_1088_1_88 q i) (ec64359_1088_1_75 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (hik : @LE.le Nat instLENat i (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec64359_1088_1_88 q i) (ec64359_1088_1_75 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 13968) ec64359_1088_1_82 (ec64359_1088_1_187 q p i) (Nat.add ec64359_1088_1_201 ec64359_1088_1_202) (ec64359_1088_1_253 q p i (ec64359_1088_1_248 q p i (ec64359_1088_1_260 q p i ec64359_1088_1_181 ec64359_1088_1_174 Bool.false Bool.true (ec64359_1088_1_260 q p i ec64359_1088_1_165 ec64359_1088_1_168 Bool.false Bool.false (ec64359_1088_1_259 q p i ec64359_1088_1_164 Bool.false (nat_lit 127) (ec64359_1088_1_243 q p i ((ec64359_1088_1_256 q i).2.2.2.2.2.1 (ec64359_1088_1_262 q p i h)))) (ec64359_1088_1_238 q p i)) (ec64359_1088_1_260 q p i ec64359_1088_1_157 ec64359_1088_1_146 Bool.false Bool.true (ec64359_1088_1_259 q p i ec64359_1088_1_155 Bool.false (nat_lit 127) (ec64359_1088_1_194 q p i (ec64359_1088_1_30 i) (ec64359_1088_1_258 q p) ec64359_1088_1_110 ec64359_1088_1_116 (ec64359_1088_1_192 q p i ec64359_1088_1_64 (ec64359_1088_1_30 i) (ec64359_1088_1_169 q p i) (ec64359_1088_1_210 q p i)) (ec64359_1088_1_188 q p i ec64359_1088_1_66 (ec64359_1088_1_258 q p) (ec64359_1088_1_173 q p i) (ec64359_1088_1_209 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_1088_1_11 i) (ec64359_1088_1_34 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe i (ec64359_1088_1_8 q p) hik) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_1088_1_11 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_1088_1_11 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec64359_1088_1_255 q i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec64359_1088_1_256 q i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules q).1) (ec64359_1088_1_262 q p i h)))))) (ec64359_1088_1_259 q p i ec64359_1088_1_144 Bool.true (nat_lit 127) (ec64359_1088_1_229 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec64359_1088_1_257 q p) (ec64359_1088_1_255 q i) (ec64359_1088_1_261 q p i h) ((ec64359_1088_1_65 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_1088_1_102 (ec64359_1088_1_254 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec64359_1088_1_17 ec64359_1088_1_131 (Nat.add ec64359_1088_1_60 ec64359_1088_1_69) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_1088_1_102 (nat_lit 0) (ec64359_1088_1_23 ec64359_1088_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec64359_1088_1_138) (ec64359_1088_1_139 ec64359_1088_1_6 ec64359_1088_1_102 ec64359_1088_1_55 ec64359_1088_1_137) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_1088_1_138 ec64359_1088_1_60 ec64359_1088_1_69 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_1088_1_138 ec64359_1088_1_49 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec64359_1088_1_138 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_1088_1_24 (nat_lit 0) ec64359_1088_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec64359_1088_1_138) (ec64359_1088_1_136 (nat_lit 1) ec64359_1088_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_1088_1_175) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec64359_1088_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec64359_1088_1_24) ec64359_1088_1_102 ec64359_1088_1_50 ec64359_1088_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_1088_1_138 ec64359_1088_1_24 ec64359_1088_1_36 (nat_lit 10000) (ec64359_1088_1_139 (nat_lit 1) ec64359_1088_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_1088_1_175)) (ec64359_1088_1_136 ec64359_1088_1_6 ec64359_1088_1_102 ec64359_1088_1_55 ec64359_1088_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_1088_1_102 ec64359_1088_1_24 Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec64359_1088_1_74 ec64359_1088_1_18 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p)))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem zone_upper_q846_oai (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) : P 0 ≤ p.B ^ 2 := by
  have := (div_le_iff₀ (by positivity : 0 < (i : ℝ))).mp (zone_band_q846 h).2
  exact this.trans (by 
                         exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec64359_1088_1_88 q i) (ec64359_1088_1_75 q p)) (ec64359_1088_1_263 q p i hik)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.zone_upper_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.zone_upper_q846_oai
