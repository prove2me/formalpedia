-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.Wall.sector_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:42:46.442735+00:00
-- url     : https://prove2.me/submissions/86026834-9fa6-4d00-ba67-36012975cd5f

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_20.hex_e2.Def_OAIQ846ER022
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Wall
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fan walls

For sufficiently positive horizontal coordinate, small support at a wall
forces membership in the open sector, hence walls for all other bins have
large support.
Here we apply the pin estimate to two wall profiles; their arguments need
not separately be away from the origin.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} (p : Params q) {P : Plane}

private theorem ec52440_971_1_0 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec52440_971_1_14 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_3 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec52440_971_1_3 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_3 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec52440_971_1_3 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec52440_971_1_3 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_3 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_3 q p) → @LE.le Real Real.instLE (ec52440_971_1_3 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec52440_971_1_3 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec52440_971_1_3 q p)

private theorem ec52440_971_1_35 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_3 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec52440_971_1_3 q p) ec52440_971_1_11)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec52440_971_1_3 q p) ec52440_971_1_11)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec52440_971_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_3 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_3 q p) → @LE.le Real Real.instLE (ec52440_971_1_3 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec52440_971_1_3 q p) ec52440_971_1_11) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec52440_971_1_14 q p ec52440_971_1_11 (@Eq.refl Bool Bool.true)).2

private theorem ec52440_971_1_36 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_3 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec52440_971_1_3 q p) ec52440_971_1_17)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec52440_971_1_3 q p) ec52440_971_1_17)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec52440_971_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_3 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_3 q p) → @LE.le Real Real.instLE (ec52440_971_1_3 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec52440_971_1_3 q p) ec52440_971_1_17) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec52440_971_1_14 q p ec52440_971_1_17 (@Eq.refl Bool Bool.true)).2

private theorem ec52440_971_1_49 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec52440_971_1_44 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_44 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_44 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec52440_971_1_44 q p))) (And (@LT.lt Real Real.instLT (ec52440_971_1_44 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec52440_971_1_44 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_44 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec52440_971_1_44 q p))) (@LE.le Real Real.instLE (ec52440_971_1_44 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec52440_971_1_44 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec52440_971_1_44 q p)

private theorem ec52440_971_1_57 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec52440_971_1_40 ec52440_971_1_16) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec52440_971_1_16) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec52440_971_1_16) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec52440_971_1_40 ec52440_971_1_16 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec52440_971_1_103 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec52440_971_1_15 ec52440_971_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec52440_971_1_15 ec52440_971_1_94) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec52440_971_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec52440_971_1_15 ec52440_971_1_94

private theorem ec52440_971_1_104 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec52440_971_1_15 ec52440_971_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec52440_971_1_15 ec52440_971_1_94) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec52440_971_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec52440_971_1_15 ec52440_971_1_94

private theorem ec52440_971_1_105 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec52440_971_1_15 ec52440_971_1_94 ec52440_971_1_15 ec52440_971_1_94 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec52440_971_1_15 ec52440_971_1_94

private theorem ec52440_971_1_108 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_79 P) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_45 q p) → @LT.lt Real Real.instLT (ec52440_971_1_79 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec52440_971_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_79 P) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec52440_971_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec52440_971_1_79 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_45 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_79 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_45 q p) → @LE.le Real Real.instLE (ec52440_971_1_79 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec52440_971_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_79 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec52440_971_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec52440_971_1_79 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_45 q p) → @LE.le Real Real.instLE (ec52440_971_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_79 P) → @LE.le Real Real.instLE (ec52440_971_1_79 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_45 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_79 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_45 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_79 P)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec52440_971_1_45 q p) (ec52440_971_1_79 P)

private theorem ec52440_971_1_144 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec52440_971_1_15 ec52440_971_1_94 ec52440_971_1_5 ec52440_971_1_31 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec52440_971_1_15 ec52440_971_1_94 ec52440_971_1_5 ec52440_971_1_70 ec52440_971_1_31 ec52440_971_1_105

private theorem ec52440_971_1_165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) ec52440_971_1_58 (ec52440_971_1_164 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)

private theorem ec52440_971_1_166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec52440_971_1_58 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)

private theorem ec52440_971_1_167 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)

private theorem ec52440_971_1_169 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec52440_971_1_58 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)

private theorem ec52440_971_1_170 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec52440_971_1_168 q p P)

private theorem ec52440_971_1_171 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec52440_971_1_168 q p P)

private theorem ec52440_971_1_172 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec52440_971_1_168 q p P)

private theorem ec52440_971_1_173 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec52440_971_1_168 q p P)

private theorem ec52440_971_1_174 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec52440_971_1_168 q p P)

private theorem ec52440_971_1_175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec52440_971_1_168 q p P)

private theorem ec52440_971_1_176 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec52440_971_1_168 q p P)

private theorem ec52440_971_1_177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec52440_971_1_168 q p P)

private theorem ec52440_971_1_179 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (ec52440_971_1_12 q p) ec52440_971_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec52440_971_1_12 q p)) (Nat.mul n ec52440_971_1_85) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_176 q p P (ec52440_971_1_12 q p) ec52440_971_1_85

private theorem ec52440_971_1_181 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec52440_971_1_70 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec52440_971_1_15 ec52440_971_1_94 (Nat.add ec52440_971_1_33 ec52440_971_1_41) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec52440_971_1_70 (nat_lit 0) (ec52440_971_1_21 ec52440_971_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec52440_971_1_107) (ec52440_971_1_104 ec52440_971_1_5 ec52440_971_1_70 ec52440_971_1_31 ec52440_971_1_105) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec52440_971_1_107 ec52440_971_1_33 ec52440_971_1_41 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec52440_971_1_107 ec52440_971_1_25 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec52440_971_1_107 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec52440_971_1_20 (nat_lit 0) ec52440_971_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec52440_971_1_107) (ec52440_971_1_103 (nat_lit 1) ec52440_971_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec52440_971_1_144) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec52440_971_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec52440_971_1_20) ec52440_971_1_70 ec52440_971_1_26 ec52440_971_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec52440_971_1_107 ec52440_971_1_20 ec52440_971_1_22 (nat_lit 10000) (ec52440_971_1_104 (nat_lit 1) ec52440_971_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec52440_971_1_144)) (ec52440_971_1_103 ec52440_971_1_5 ec52440_971_1_70 ec52440_971_1_31 ec52440_971_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec52440_971_1_70 ec52440_971_1_20 Bool.false (nat_lit 10000) (nat_lit 0) ec52440_971_1_57)))

private theorem ec52440_971_1_182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) ec52440_971_1_56 (ec52440_971_1_163 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_167 q p P ec52440_971_1_56 ec52440_971_1_10 (ec52440_971_1_163 q p P) (ec52440_971_1_165 q p P)

private theorem ec52440_971_1_183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec52440_971_1_3 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec52440_971_1_70 (ec52440_971_1_3 q p) ec52440_971_1_181 (ec52440_971_1_0 q p)

private theorem ec52440_971_1_184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec52440_971_1_44 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec52440_971_1_49 q p).2.1 ((ec52440_971_1_35 q p).1 (ec52440_971_1_183 q p))

private theorem ec52440_971_1_185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) ec52440_971_1_54 (ec52440_971_1_161 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_167 q p P ec52440_971_1_54 ec52440_971_1_9 (ec52440_971_1_161 q p P) (ec52440_971_1_182 q p P)

private theorem ec52440_971_1_187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) ec52440_971_1_52 (ec52440_971_1_160 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_167 q p P ec52440_971_1_52 ec52440_971_1_7 (ec52440_971_1_160 q p P) (ec52440_971_1_185 q p P)

private theorem ec52440_971_1_188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) ec52440_971_1_47 (ec52440_971_1_158 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_167 q p P ec52440_971_1_47 ec52440_971_1_8 (ec52440_971_1_158 q p P) (ec52440_971_1_187 q p P)

private theorem ec52440_971_1_189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) ec52440_971_1_42 (ec52440_971_1_156 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_167 q p P ec52440_971_1_42 ec52440_971_1_74 (ec52440_971_1_156 q p P) (ec52440_971_1_188 q p P)

private theorem ec52440_971_1_190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) ec52440_971_1_39 (ec52440_971_1_155 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_167 q p P ec52440_971_1_39 (ec52440_971_1_12 q p) (ec52440_971_1_155 q p P) (ec52440_971_1_189 q p P)

private theorem ec52440_971_1_191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)) (ec52440_971_1_12 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec52440_971_1_58 ec52440_971_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_166 q p P ec52440_971_1_39 (ec52440_971_1_12 q p) (ec52440_971_1_155 q p P) (ec52440_971_1_189 q p P)

private theorem ec52440_971_1_192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) ec52440_971_1_37 (ec52440_971_1_154 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_167 q p P ec52440_971_1_37 (ec52440_971_1_50 q p) (ec52440_971_1_154 q p P) (ec52440_971_1_190 q p P)

private theorem ec52440_971_1_193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) ec52440_971_1_34 (ec52440_971_1_152 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_167 q p P ec52440_971_1_34 (ec52440_971_1_82 P) (ec52440_971_1_152 q p P) (ec52440_971_1_192 q p P)

private theorem ec52440_971_1_194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) ec52440_971_1_29 (ec52440_971_1_146 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_167 q p P ec52440_971_1_29 (ec52440_971_1_48 q p) (ec52440_971_1_146 q p P) (ec52440_971_1_193 q p P)

private theorem ec52440_971_1_195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) ec52440_971_1_28 (ec52440_971_1_133 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_167 q p P ec52440_971_1_28 (ec52440_971_1_113 q p P) (ec52440_971_1_133 q p) (ec52440_971_1_194 q p P)

private theorem ec52440_971_1_196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec52440_971_1_51 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec52440_971_1_58 ec52440_971_1_23) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_169 q p P ec52440_971_1_23 (ec52440_971_1_51 q p) (ec52440_971_1_111 q p) (ec52440_971_1_195 q p P)

private theorem ec52440_971_1_197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)) (ec52440_971_1_51 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec52440_971_1_58 ec52440_971_1_23) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_166 q p P ec52440_971_1_23 (ec52440_971_1_51 q p) (ec52440_971_1_111 q p) (ec52440_971_1_195 q p P)

private theorem ec52440_971_1_198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) ec52440_971_1_23 (ec52440_971_1_111 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_167 q p P ec52440_971_1_23 (ec52440_971_1_51 q p) (ec52440_971_1_111 q p) (ec52440_971_1_195 q p P)

private theorem ec52440_971_1_199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (ec52440_971_1_50 q p) ec52440_971_1_83 → @LE.le Real Real.instLE (ec52440_971_1_113 q p P) (ec52440_971_1_50 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_75 ec52440_971_1_83) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_171 q p P (ec52440_971_1_113 q p P) (ec52440_971_1_50 q p) ec52440_971_1_75 ec52440_971_1_83 (ec52440_971_1_169 q p P ec52440_971_1_28 (ec52440_971_1_113 q p P) (ec52440_971_1_133 q p) (ec52440_971_1_194 q p P))

private theorem ec52440_971_1_200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec52440_971_1_74 ec52440_971_1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_93 ec52440_971_1_91) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_172 q p P ec52440_971_1_8 ec52440_971_1_74 ec52440_971_1_93 ec52440_971_1_91 (ec52440_971_1_169 q p P ec52440_971_1_47 ec52440_971_1_8 (ec52440_971_1_158 q p P) (ec52440_971_1_187 q p P)) (ec52440_971_1_166 q p P ec52440_971_1_42 ec52440_971_1_74 (ec52440_971_1_156 q p P) (ec52440_971_1_188 q p P))

private theorem ec52440_971_1_201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec52440_971_1_51 q p))) ec52440_971_1_73 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec52440_971_1_168 q p P) (ec52440_971_1_51 q p) ec52440_971_1_73 (ec52440_971_1_197 q p P)

private theorem ec52440_971_1_202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) ec52440_971_1_13 ec52440_971_1_71 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_167 q p P ec52440_971_1_13 (ec52440_971_1_55 q p) ec52440_971_1_71 (ec52440_971_1_198 q p P)

private theorem ec52440_971_1_203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec52440_971_1_55 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec52440_971_1_58 ec52440_971_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_169 q p P ec52440_971_1_13 (ec52440_971_1_55 q p) ec52440_971_1_71 (ec52440_971_1_198 q p P)

private theorem ec52440_971_1_204 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)) (ec52440_971_1_55 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec52440_971_1_58 ec52440_971_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_166 q p P ec52440_971_1_13 (ec52440_971_1_55 q p) ec52440_971_1_71 (ec52440_971_1_198 q p P)

private theorem ec52440_971_1_205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec52440_971_1_12 q p)) ec52440_971_1_88 → @Eq Real (ec52440_971_1_51 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec52440_971_1_12 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_72 ec52440_971_1_88) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_173 q p P (ec52440_971_1_51 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec52440_971_1_12 q p)) ec52440_971_1_72 ec52440_971_1_88 (ec52440_971_1_196 q p P)

private theorem ec52440_971_1_206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_93 ec52440_971_1_91) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_200 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec52440_971_1_70 Bool.false (nat_lit 10000) (nat_lit 1) ec52440_971_1_57)

private theorem ec52440_971_1_207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) ec52440_971_1_4 ec52440_971_1_30 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_167 q p P ec52440_971_1_4 ec52440_971_1_46 ec52440_971_1_30 (ec52440_971_1_202 q p P)

private theorem ec52440_971_1_208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec52440_971_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec52440_971_1_58 ec52440_971_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_169 q p P ec52440_971_1_4 ec52440_971_1_46 ec52440_971_1_30 (ec52440_971_1_202 q p P)

private theorem ec52440_971_1_209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)) ec52440_971_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec52440_971_1_58 ec52440_971_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_166 q p P ec52440_971_1_4 ec52440_971_1_46 ec52440_971_1_30 (ec52440_971_1_202 q p P)

private theorem ec52440_971_1_210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (ec52440_971_1_55 q p) ec52440_971_1_67 → @Eq Real (ec52440_971_1_55 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec52440_971_1_51 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_73 ec52440_971_1_67) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_172 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec52440_971_1_51 q p)) (ec52440_971_1_55 q p) ec52440_971_1_73 ec52440_971_1_67 (ec52440_971_1_201 q p P)

private theorem ec52440_971_1_211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (ec52440_971_1_82 P) ec52440_971_1_81 → @LE.le Real Real.instLE (ec52440_971_1_55 q p) (ec52440_971_1_82 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_66 ec52440_971_1_81) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_171 q p P (ec52440_971_1_55 q p) (ec52440_971_1_82 P) ec52440_971_1_66 ec52440_971_1_81 (ec52440_971_1_203 q p P)

private theorem ec52440_971_1_212 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 159807)) ec52440_971_1_134) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_177 q p P ec52440_971_1_134 Bool.false (nat_lit 159807) (ec52440_971_1_206 q p P)

private theorem ec52440_971_1_213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)) ec52440_971_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec52440_971_1_58 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_166 q p P (nat_lit 1) ec52440_971_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24651920)) (ec52440_971_1_207 q p P)

private theorem ec52440_971_1_214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec52440_971_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec52440_971_1_58 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_169 q p P (nat_lit 1) ec52440_971_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24651920)) (ec52440_971_1_207 q p P)

private theorem ec52440_971_1_215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec52440_971_1_46)) (Nat.mul (nat_lit 594) ec52440_971_1_64) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_170 q p P ec52440_971_1_46 ec52440_971_1_64 (nat_lit 594) (ec52440_971_1_208 q p P)

private theorem ec52440_971_1_216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) ec52440_971_1_7 ec52440_971_1_95 → @Eq Real ec52440_971_1_7 ec52440_971_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_64 ec52440_971_1_95) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_172 q p P ec52440_971_1_46 ec52440_971_1_7 ec52440_971_1_64 ec52440_971_1_95 (ec52440_971_1_208 q p P)

private theorem ec52440_971_1_217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) ec52440_971_1_143 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_135 ec52440_971_1_143) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_174 q p P ec52440_971_1_135 ec52440_971_1_143 Bool.false Bool.false (ec52440_971_1_212 q p P)

private theorem ec52440_971_1_218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) ec52440_971_1_46 ec52440_971_1_65 → @Eq Real ec52440_971_1_46 ec52440_971_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_62 ec52440_971_1_65) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_172 q p P ec52440_971_1_20 ec52440_971_1_46 ec52440_971_1_62 ec52440_971_1_65 (ec52440_971_1_214 q p P)

private theorem ec52440_971_1_219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec52440_971_1_74 (ec52440_971_1_12 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_87 ec52440_971_1_85) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_171 q p P ec52440_971_1_74 (ec52440_971_1_12 q p) ec52440_971_1_87 ec52440_971_1_85 (ec52440_971_1_169 q p P ec52440_971_1_42 ec52440_971_1_74 (ec52440_971_1_156 q p P) (ec52440_971_1_188 q p P)) (ec52440_971_1_191 q p P)

private theorem ec52440_971_1_220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec52440_971_1_10) ec52440_971_1_102 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec52440_971_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec52440_971_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_68 ec52440_971_1_102) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_171 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec52440_971_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec52440_971_1_10) ec52440_971_1_68 ec52440_971_1_102 (ec52440_971_1_215 q p P)

private theorem ec52440_971_1_221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec52440_971_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec52440_971_1_18 ec52440_971_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_137 ec52440_971_1_92) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_172 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec52440_971_1_18 ec52440_971_1_9) ec52440_971_1_8 ec52440_971_1_137 ec52440_971_1_92 (ec52440_971_1_175 q p P ec52440_971_1_18 ec52440_971_1_9 ec52440_971_1_98 ec52440_971_1_97 (ec52440_971_1_170 q p P ec52440_971_1_7 ec52440_971_1_96 (nat_lit 4) (ec52440_971_1_169 q p P ec52440_971_1_52 ec52440_971_1_7 (ec52440_971_1_160 q p P) (ec52440_971_1_185 q p P))) (ec52440_971_1_169 q p P ec52440_971_1_54 ec52440_971_1_9 (ec52440_971_1_161 q p P) (ec52440_971_1_182 q p P))) (ec52440_971_1_166 q p P ec52440_971_1_47 ec52440_971_1_8 (ec52440_971_1_158 q p P) (ec52440_971_1_187 q p P))

private theorem ec52440_971_1_222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_137 ec52440_971_1_92) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_221 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec52440_971_1_223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec52440_971_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add (nat_lit 0) ec52440_971_1_61) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec52440_971_1_168 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec52440_971_1_20 (nat_lit 0) ec52440_971_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec52440_971_1_168 q p P)) (ec52440_971_1_213 q p P)

private theorem ec52440_971_1_224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add (nat_lit 0) ec52440_971_1_61) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_223 q p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec52440_971_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 159807)) ec52440_971_1_142) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_177 q p P ec52440_971_1_142 Bool.false (nat_lit 159807) (ec52440_971_1_222 q p P)

private theorem ec52440_971_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 2122449)) ec52440_971_1_63) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_177 q p P ec52440_971_1_63 Bool.true (nat_lit 2122449) (ec52440_971_1_224 q p P)

private theorem ec52440_971_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_87 ec52440_971_1_85) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_219 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec52440_971_1_70 (ec52440_971_1_3 q p) (ec52440_971_1_0 q p) ec52440_971_1_181)

private theorem ec52440_971_1_228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) ec52440_971_1_110 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_69 ec52440_971_1_110) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_174 q p P ec52440_971_1_69 ec52440_971_1_110 Bool.true Bool.false (ec52440_971_1_226 q p P)

private theorem ec52440_971_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 159807)) ec52440_971_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_177 q p P ec52440_971_1_129 Bool.false (nat_lit 159807) (ec52440_971_1_227 q p P)

private theorem ec52440_971_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec52440_971_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec52440_971_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_68 ec52440_971_1_102) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_220 q p P (ec52440_971_1_176 q p P ec52440_971_1_10 ec52440_971_1_100 (nat_lit 256) (ec52440_971_1_166 q p P ec52440_971_1_56 ec52440_971_1_10 (ec52440_971_1_163 q p P) (ec52440_971_1_165 q p P)))

private theorem ec52440_971_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_68 ec52440_971_1_102) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_230 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec52440_971_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec52440_971_1_50 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec52440_971_1_12 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_84 ec52440_971_1_90) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_173 q p P (ec52440_971_1_50 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec52440_971_1_12 q p)) ec52440_971_1_84 ec52440_971_1_90 (ec52440_971_1_169 q p P ec52440_971_1_37 (ec52440_971_1_50 q p) (ec52440_971_1_154 q p P) (ec52440_971_1_190 q p P)) (ec52440_971_1_179 q p P (nat_lit 4) (ec52440_971_1_191 q p P))

private theorem ec52440_971_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_84 ec52440_971_1_90) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_232 q p P (ec52440_971_1_14 q p ec52440_971_1_16 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec52440_971_1_234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 2496)) ec52440_971_1_128) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_177 q p P ec52440_971_1_128 Bool.false (nat_lit 2496) (ec52440_971_1_231 q p P)

private theorem ec52440_971_1_235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 31)) ec52440_971_1_127) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_177 q p P ec52440_971_1_127 Bool.false (nat_lit 31) (ec52440_971_1_233 q p P)

private theorem ec52440_971_1_236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec52440_971_1_7 ec52440_971_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_64 ec52440_971_1_95) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_216 q p P (ec52440_971_1_166 q p P ec52440_971_1_52 ec52440_971_1_7 (ec52440_971_1_160 q p P) (ec52440_971_1_185 q p P))

private theorem ec52440_971_1_237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_64 ec52440_971_1_95) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_236 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec52440_971_1_238 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) ec52440_971_1_132 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_130 ec52440_971_1_132) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_174 q p P ec52440_971_1_130 ec52440_971_1_132 Bool.false Bool.false (ec52440_971_1_234 q p P)

private theorem ec52440_971_1_239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 639231)) ec52440_971_1_120) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_177 q p P ec52440_971_1_120 Bool.false (nat_lit 639231) (ec52440_971_1_237 q p P)

private theorem ec52440_971_1_240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec52440_971_1_48 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (ec52440_971_1_12 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_89 ec52440_971_1_78) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_172 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (ec52440_971_1_12 q p)) (ec52440_971_1_48 q p) ec52440_971_1_89 ec52440_971_1_78 (ec52440_971_1_170 q p P (ec52440_971_1_12 q p) ec52440_971_1_86 (nat_lit 5000) (ec52440_971_1_169 q p P ec52440_971_1_39 (ec52440_971_1_12 q p) (ec52440_971_1_155 q p P) (ec52440_971_1_189 q p P))) (ec52440_971_1_166 q p P ec52440_971_1_29 (ec52440_971_1_48 q p) (ec52440_971_1_146 q p P) (ec52440_971_1_193 q p P))

private theorem ec52440_971_1_241 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_89 ec52440_971_1_78) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_240 q p P (ec52440_971_1_36 q p).2.1

private theorem ec52440_971_1_242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) ec52440_971_1_139 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_123 ec52440_971_1_139) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_174 q p P ec52440_971_1_123 ec52440_971_1_139 Bool.false Bool.false (ec52440_971_1_239 q p P)

private theorem ec52440_971_1_243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 31)) ec52440_971_1_125) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_177 q p P ec52440_971_1_125 Bool.false (nat_lit 31) (ec52440_971_1_241 q p P)

private theorem ec52440_971_1_244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec52440_971_1_113 q p P) (ec52440_971_1_50 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_75 ec52440_971_1_83) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_199 q p P (ec52440_971_1_166 q p P ec52440_971_1_37 (ec52440_971_1_50 q p) (ec52440_971_1_154 q p P) (ec52440_971_1_190 q p P))

private theorem ec52440_971_1_245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec52440_971_1_48 q p) (ec52440_971_1_82 P))) (Nat.add ec52440_971_1_77 ec52440_971_1_80) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_175 q p P (ec52440_971_1_48 q p) (ec52440_971_1_82 P) ec52440_971_1_77 ec52440_971_1_80 (ec52440_971_1_169 q p P ec52440_971_1_29 (ec52440_971_1_48 q p) (ec52440_971_1_146 q p P) (ec52440_971_1_193 q p P)) (ec52440_971_1_169 q p P ec52440_971_1_34 (ec52440_971_1_82 P) (ec52440_971_1_152 q p P) (ec52440_971_1_192 q p P))

private theorem ec52440_971_1_246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec52440_971_1_51 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec52440_971_1_12 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_72 ec52440_971_1_88) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_205 q p P (ec52440_971_1_179 q p P (nat_lit 2) (ec52440_971_1_191 q p P))

private theorem ec52440_971_1_247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_72 ec52440_971_1_88) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_246 q p P (ec52440_971_1_35 q p).2.1

private theorem ec52440_971_1_248 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec52440_971_1_168 q p P) (ec52440_971_1_113 q p P) ec52440_971_1_76 → @Eq Real (ec52440_971_1_113 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec52440_971_1_48 q p) (ec52440_971_1_82 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_118 ec52440_971_1_76) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_172 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec52440_971_1_48 q p) (ec52440_971_1_82 P)) (ec52440_971_1_113 q p P) ec52440_971_1_118 ec52440_971_1_76 (ec52440_971_1_245 q p P)

private theorem ec52440_971_1_249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 31)) ec52440_971_1_121) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_177 q p P ec52440_971_1_121 Bool.false (nat_lit 31) (ec52440_971_1_247 q p P)

private theorem ec52440_971_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) ec52440_971_1_126 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_124 ec52440_971_1_126) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_174 q p P ec52440_971_1_124 ec52440_971_1_126 Bool.false Bool.false (ec52440_971_1_249 q p P)

private theorem ec52440_971_1_251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec52440_971_1_55 q p) (ec52440_971_1_82 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_66 ec52440_971_1_81) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_211 q p P (ec52440_971_1_166 q p P ec52440_971_1_34 (ec52440_971_1_82 P) (ec52440_971_1_152 q p P) (ec52440_971_1_192 q p P))

private theorem ec52440_971_1_254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec52440_971_1_55 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec52440_971_1_51 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_73 ec52440_971_1_67) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_210 q p P (ec52440_971_1_204 q p P)

private theorem ec52440_971_1_255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_73 ec52440_971_1_67) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_254 q p P (ec52440_971_1_49 q p).1

private theorem ec52440_971_1_257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 31)) ec52440_971_1_114) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_177 q p P ec52440_971_1_114 Bool.false (nat_lit 31) (ec52440_971_1_255 q p P)

private theorem ec52440_971_1_258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_123 ec52440_971_1_139) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_242 q p P (ec52440_971_1_177 q p P ec52440_971_1_138 Bool.false (nat_lit 159807) (ec52440_971_1_172 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec52440_971_1_10) ec52440_971_1_9 ec52440_971_1_106 ec52440_971_1_99 (ec52440_971_1_170 q p P ec52440_971_1_10 ec52440_971_1_101 (nat_lit 4) (ec52440_971_1_169 q p P ec52440_971_1_56 ec52440_971_1_10 (ec52440_971_1_163 q p P) (ec52440_971_1_165 q p P))) (ec52440_971_1_166 q p P ec52440_971_1_54 ec52440_971_1_9 (ec52440_971_1_161 q p P) (ec52440_971_1_182 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))))

private theorem ec52440_971_1_259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) ec52440_971_1_131 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_115 ec52440_971_1_131) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_174 q p P ec52440_971_1_115 ec52440_971_1_131 Bool.false Bool.false (ec52440_971_1_257 q p P)

private theorem ec52440_971_1_260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec52440_971_1_46 ec52440_971_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_62 ec52440_971_1_65) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_218 q p P (ec52440_971_1_209 q p P)

private theorem ec52440_971_1_261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_62 ec52440_971_1_65) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_260 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec52440_971_1_46 ec52440_971_1_20 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec52440_971_1_262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.mul (Nat.succ (nat_lit 2122449)) ec52440_971_1_109) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_177 q p P ec52440_971_1_109 Bool.false (nat_lit 2122449) (ec52440_971_1_261 q p P)

private theorem ec52440_971_1_263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_135 ec52440_971_1_143) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_217 q p P (ec52440_971_1_225 q p P)

private theorem ec52440_971_1_264 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) ec52440_971_1_150 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_153 ec52440_971_1_150) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_174 q p P ec52440_971_1_153 ec52440_971_1_150 Bool.false Bool.false (ec52440_971_1_263 q p P)

private theorem ec52440_971_1_265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec52440_971_1_113 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec52440_971_1_48 q p) (ec52440_971_1_82 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_118 ec52440_971_1_76) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_248 q p P (ec52440_971_1_166 q p P ec52440_971_1_28 (ec52440_971_1_113 q p P) (ec52440_971_1_133 q p) (ec52440_971_1_194 q p P))

private theorem ec52440_971_1_266 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_130 ec52440_971_1_132) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_238 q p P (ec52440_971_1_229 q p P)

private theorem ec52440_971_1_268 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) ec52440_971_1_151 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_149 ec52440_971_1_151) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_174 q p P ec52440_971_1_149 ec52440_971_1_151 Bool.false Bool.false (ec52440_971_1_266 q p P)

private theorem ec52440_971_1_270 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_124 ec52440_971_1_126) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_250 q p P (ec52440_971_1_243 q p P)

private theorem ec52440_971_1_271 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_69 ec52440_971_1_110) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_228 q p P (ec52440_971_1_262 q p P)

private theorem ec52440_971_1_272 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_115 ec52440_971_1_131) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_259 q p P (ec52440_971_1_235 q p P)

private theorem ec52440_971_1_273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) ec52440_971_1_147 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_145 ec52440_971_1_147) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_174 q p P ec52440_971_1_145 ec52440_971_1_147 Bool.false Bool.false (ec52440_971_1_272 q p P)

private theorem ec52440_971_1_274 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_153 ec52440_971_1_150) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_264 q p P (ec52440_971_1_258 q p P)

private theorem ec52440_971_1_275 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) ec52440_971_1_159 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_162 ec52440_971_1_159) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_174 q p P ec52440_971_1_162 ec52440_971_1_159 Bool.false Bool.false (ec52440_971_1_274 q p P)

private theorem ec52440_971_1_277 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add ec52440_971_1_145 ec52440_971_1_147) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_273 q p P (ec52440_971_1_270 q p P)

private theorem ec52440_971_1_282 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec52440_971_1_44 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec52440_971_1_184 q p

private theorem ec52440_971_1_283 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_177 q p P

private theorem ec52440_971_1_284 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec52440_971_1_168 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_174 q p P

private theorem ec52440_971_1_286 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_79 P) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_45 q p) → @LT.lt Real Real.instLT (ec52440_971_1_79 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec52440_971_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_79 P) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec52440_971_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec52440_971_1_79 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_45 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_79 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_45 q p) → @LE.le Real Real.instLE (ec52440_971_1_79 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec52440_971_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_79 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec52440_971_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec52440_971_1_79 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_45 q p) → @LE.le Real Real.instLE (ec52440_971_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec52440_971_1_79 P) → @LE.le Real Real.instLE (ec52440_971_1_79 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_45 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_79 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_45 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_79 P)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_108 q p P

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem wall_large (h : p.eta ≤ P 0) : p.B ^ 4 < p.W * ‖P‖ := by
  have h' : p.eta ≤ ‖P‖ :=
    h.trans ((le_abs_self _).trans (PiLp.norm_apply_le P 0))
  exact (@Classical.byContradiction (@LT.lt Real Real.instLT (ec52440_971_1_43 q p) (ec52440_971_1_112 q p P)) fun (h : Not (@LT.lt Real Real.instLT (ec52440_971_1_43 q p) (ec52440_971_1_112 q p P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P) (Nat.add ec52440_971_1_178 ec52440_971_1_180) (ec52440_971_1_284 q p P ec52440_971_1_178 ec52440_971_1_180 Bool.true Bool.false (ec52440_971_1_284 q p P ec52440_971_1_148 ec52440_971_1_157 Bool.true Bool.false (ec52440_971_1_284 q p P ec52440_971_1_122 ec52440_971_1_136 Bool.false Bool.true (ec52440_971_1_283 q p P ec52440_971_1_119 Bool.false (nat_lit 31) (ec52440_971_1_244 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec52440_971_1_285 q p P) (ec52440_971_1_281 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (ec52440_971_1_281 q p) (ec52440_971_1_285 q p P) h) ((ec52440_971_1_286 q p P).1 ((ec52440_971_1_36 q p).1 (ec52440_971_1_183 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec52440_971_1_280 q p) (ec52440_971_1_79 P) (ec52440_971_1_282 q p) h'))))) (ec52440_971_1_271 q p P)) (ec52440_971_1_277 q p P)) (ec52440_971_1_275 q p P (ec52440_971_1_268 q p P (ec52440_971_1_284 q p P ec52440_971_1_117 ec52440_971_1_141 Bool.false Bool.false (ec52440_971_1_283 q p P ec52440_971_1_116 Bool.false (nat_lit 31) (ec52440_971_1_251 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec52440_971_1_280 q p) (ec52440_971_1_79 P) h' (ec52440_971_1_282 q p)))) (ec52440_971_1_283 q p P ec52440_971_1_140 Bool.false (nat_lit 31) (ec52440_971_1_265 q p P ((ec52440_971_1_286 q p P).2.2.2.2.2.2.2.2.2.2.1 ((ec52440_971_1_286 q p P).1 ((ec52440_971_1_36 q p).1 (ec52440_971_1_183 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec52440_971_1_280 q p) (ec52440_971_1_79 P) (ec52440_971_1_282 q p) h'))))))))) (@Eq.refl Bool Bool.true))

variable {p}

namespace Bin

variable {i j : p.Bin} {U V : Cell}

theorem Wall.sector_q846_oai (h : i.Wall U)
    (hP : p.eta ≤ P 0) (hs : U.support P ≤ p.B ^ 4) :
    P ∈ i.sector := by
  by_contra ho
  exact (p.wall_large hP).not_ge ((h P ho).trans hs)

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.Wall.sector_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.Wall.sector_q846_oai
