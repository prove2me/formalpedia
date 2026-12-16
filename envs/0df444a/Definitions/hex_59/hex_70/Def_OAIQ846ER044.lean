-- Prove2me | Definitions.hex_59.hex_70.Def_OAIQ846ER044
-- name    : OAIQ846ER044
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:31:31.839071+00:00
-- url     : https://prove2.me/theorems/5970a39c-ab47-5bb3-8554-800fa3498322
-- title:
--   Definitions bundle OAIQ846ER044 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 272 declarations of OpenAI's Lean: 84 definitions, 12 inductive types or structures, 11 instances and 165 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.aff`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Shares.mapBase`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Shares.prod`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Shares.subtract`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Shares.swap`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Slices.HasShift`, `OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.tau`, `OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing.CutSizes`, `OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing.Works`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer.Gap`, `OAI.NumberTheory.ExtendedRiemannHypothesis.View.Shared`, `OAI.NumberTheory.ExtendedRiemannHypothesis.WidthBox`, `OAI.NumberTheory.ExtendedRiemannHypothesis.maskSetup`, `OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites`, `OAI.NumberTheory.Transcendence.Arith.CFT.Char.H`, `OAI.NumberTheory.Transcendence.Arith.CFT.Char.IsUnramified`, `OAI.NumberTheory.Transcendence.Arith.CFT.Char.ann`, `OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime`, `OAI.NumberTheory.Transcendence.Arith.CFT.Char.dualEquiv`, `OAI.NumberTheory.Transcendence.Arith.CFT.Char.dualIncl`, `OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH`, `OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel`, `OAI.NumberTheory.Transcendence.Arith.CFT.Char.powers`, `OAI.NumberTheory.Transcendence.Arith.CFT.CycloAux`, `OAI.NumberTheory.Transcendence.Arith.CFT.Existence`, `OAI.NumberTheory.Transcendence.Arith.CFT.Full`, `OAI.NumberTheory.Transcendence.Arith.CFT.GalChar.hecke`, `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ann`, `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.annEquiv`, `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.galois`, `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.gammaFactor`, `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.invArch`, `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.parity`, `OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.parityBit`, `OAI.NumberTheory.Transcendence.Arith.CFT.Kummer.root`, `OAI.NumberTheory.Transcendence.Arith.CFT.Kummer.value`, `OAI.NumberTheory.Transcendence.Arith.CFT.LocalInfo`, `OAI.NumberTheory.Transcendence.Arith.CFT.Match`, `OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity`, `OAI.NumberTheory.Transcendence.Arith.CFT.ReciprocityAt` and 56 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_Activation_Transfer_Defs`, `ExtendedRiemannHypothesis_Activation_Transfer_Gap`, `ExtendedRiemannHypothesis_Angular_Defs`, `ExtendedRiemannHypothesis_Label_MaskConvexity`, `ExtendedRiemannHypothesis_Label_Read`, `ExtendedRiemannHypothesis_Label_ReadEquiv`, `ExtendedRiemannHypothesis_Pressure_Bose_Slices`, `ExtendedRiemannHypothesis_Pressure_Mask_Proof`, `ExtendedRiemannHypothesis_Price_View_Basic`, `ExtendedRiemannHypothesis_Price_View_Defs`, `ExtendedRiemannHypothesis_Price_View_Pure`, `ExtendedRiemannHypothesis_Primes_Digit_Box`, `ExtendedRiemannHypothesis_Resonance_Tangent_Locate`, `ExtendedRiemannHypothesis_TensorRate_Crossing`, `Transcendence_Arith_Adele_Defs`, `Transcendence_Arith_Artin_Additive`, `Transcendence_Arith_Artin_BaseChange`, `Transcendence_Arith_Artin_Basic`, `Transcendence_Arith_Artin_Character`, `Transcendence_Arith_Artin_Defs`, `Transcendence_Arith_Artin_Hom`, `Transcendence_Arith_Artin_Line`, `Transcendence_Arith_Artin_Pairing`, `Transcendence_Arith_Artin_Quotient`, `Transcendence_Arith_Artin_ScalarAction`, `Transcendence_Arith_Artin_Semisimple`, `Transcendence_Arith_Artin_Sum`, `Transcendence_Arith_CFT_Char`, `Transcendence_Arith_CFT_CharPowers`, `Transcendence_Arith_CFT_Dual`, `Transcendence_Arith_CFT_Field`, `Transcendence_Arith_CFT_GalLocal`, `Transcendence_Arith_CFT_Hecke`, `Transcendence_Arith_CFT_Kummer`, `Transcendence_Arith_CFT_Spec`, `Transcendence_Arith_Galois`, `Transcendence_Arith_Local_Defs`, `Transcendence_Arith_Relative`, `Transcendence_Arith_Thesis_Standard`, `Transcendence_Basic`.
--
--   **Imports.** It imports the bundles `OAIQ846ER000` and `OAIQ846ER001` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ846ER045`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.PowersetCard
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Definitions.hex_2a.hex_6c.Def_OAIQ846ER000
import Definitions.hex_5a.hex_23.Def_OAIQ846ER001

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Momentum space and virtual spectral algebras

Definitions corresponding to §"The local algebraic test" (r:axioms).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace

namespace SpectralAlgebra

variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)

/-- Highest passed tag up to the cutoff `m`. -/
def tau (x : A) (P : Momentum) : ℕ :=
  open scoped Classical in Nat.findGreatest (A.Pass · x P) m

end SpectralAlgebra

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace View

variable {S S' X Y : Type} {A : Type*}

instance instInhabited : Inhabited (View S X) := ⟨⊥⟩

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Gap
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectra at a fixed gap

We use all signals for the ring of a stage. The properties needing a tap at the
origin (notably the ideal property) are only asserted on that subring; it will
contain the finitely many signals used at the stage.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Bose Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R k L X : Type} [CommRing R] [Field k] {π : R →+* k}
  {T : Bose R L X} {m : ℕ} {x y : Signal R L X} {i j : ℕ} {P : Momentum}

/-- Parameters for taking spectra at gap `G`. -/
structure Gap (π : R →+* k) (_m : ℕ) (_T : Bose R L X) where
  p : ℕ
  kernel : ∀ r : R, π r = 0 → (p : R) ∣ r
  G : ℝ
  pos : 0 < G

namespace Gap

variable (g : Gap π m T)

lemma kernel_signal {f : L → R} (hf : π ∘ f = 0) :
    (g.p : Signal R L X) ∣ Signal.C f := by
  choose w hw using fun l => g.kernel (f l) (congrFun hf l)
  have e : f = g.p * w := funext hw
  rw [e, map_mul, map_natCast]
  exact dvd_mul_right _ _

end Gap

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two measures on the momentum plane

`angular` (μ) is supported on the unit circle; `radial` (Λ) uses in addition
the distance `r > 0` from the origin with measure `dr/r²`.
Both definitions use the Euclidean `Plane` itself as carrier, to ease writing
integrals and comparing piecewise linear profiles there.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

instance instIsFiniteMeasurePlaneAngular : IsFiniteMeasure angular :=
  Measure.smul_finite _ (by simp)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}

/-! ## Suprema -/

/-! ## Signals held -/

variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

theorem Has.mono (h : V.Has s f) (he : V ≤ W) : W.Has s f :=
  fun _ _ k => h (he k)

theorem Has.comap (h : V.Has s f) (r : Y → X) : (V.comap r).Has s (fun y => f (r y)) :=
  fun _ _ k => h k

/-! ## Label changes and site changes -/

/-! ## Products -/

/-! ## Centering -/

/-! ## Separation -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Pure
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pure factors on views

A product of local factors is called pure. Adapts parts of
`OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions` to views.

Warning: a pure factor with integral values need not be pure over
the subring; the view may not have all combinations. Use purity over
the intended scalar type.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' X Y K : Type} {V : View S X} {W : View S Y}

/-! ## Extending a local function -/

/-! ## Closure operations -/

section Monoid
variable [CommMonoid K] {T U : X → K}

theorem Pure.mono (h : V.Pure T) {V' : View S X} (he : V ≤ V') : V'.Pure T := by
  obtain ⟨s, c, f, hf, e⟩ := h
  exact ⟨s, c, f, fun i => (hf i).mono he, e⟩

theorem Pure.comap (h : V.Pure T) (f : Y → X) :
    (V.comap f).Pure (fun y => T (f y)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨s, c, fun i y => g i (f y), fun i => (hg i).comap f, fun y => e (f y)⟩

theorem Pure.pull (h : V.Pure T) {f : Y → X} (hf : V.comap f ≤ W) :
    W.Pure (fun y => T (f y)) :=
  (h.comap f).mono hf

end Monoid

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_Read
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite additive reads

A read on a list of
polytopes replaces each label (indexing the summation giving the
tensor) with labels including shares of the signal; the share `i` is
copied to the `i`th polytope.

Here the finite nonempty list is indexed by an arbitrary finite
nonempty type and each polytope represented by a finite list of
sites (adjoin 0 and take convex hull). We also allow vector signals
via direct product groups.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {ι E G K : Type}

namespace View

/-- An already available decomposition on `V.center`. -/
def Shared [AddCommGroup G] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane) : Prop :=
  ∃ p : ι → E → G, (∀ e, ∑ᶠ i, p i e = x e) ∧
    ∀ i, V.center.HoldsOn (s i) (p i)

end View

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_ReadEquiv
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Changes of labels for reads

Pulling back a signal, swapping two reads, adding an independent
context, and subtracting an available share decomposition.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Shares

variable {E F G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- Same shares, changing the base label. -/
def mapBase {ι : Type} (f : F → E) {x : E → G} :
    Shares ι (x ∘ f) → Shares ι x :=
  fun a => ⟨f a.base, a.part, a.sum_part⟩

@[simp] lemma mapBase_base {ι : Type} (f : F → E) {x : E → G} (a : Shares ι (x ∘ f)) :
    (mapBase f a).base = f a.base := rfl

@[simp] lemma mapBase_part {ι : Type} (f : F → E) {x : E → G} (a : Shares ι (x ∘ f)) :
    (mapBase f a).part = a.part := rfl

/-- Swap reads along two signals of the same base label. -/
def swap (ι κ : Type) (x : E → G) (y : E → H) :
    Shares κ (fun a : Shares ι x => y a.base) ≃
      Shares ι (fun a : Shares κ y => x a.base) where
  toFun a := ⟨⟨a.base.base, a.part, a.sum_part⟩, a.base.part, a.base.sum_part⟩
  invFun b := ⟨⟨b.base.base, b.part, b.sum_part⟩, b.base.part, b.base.sum_part⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Read the first of two independent factors. -/
def prod (ι : Type) (x : E → G) (F : Type) :
    Shares ι (fun e : E × F => x e.1) ≃ Shares ι x × F where
  toFun a := (⟨a.base.1, a.part, a.sum_part⟩, a.base.2)
  invFun b := ⟨(b.1.base, b.2), b.1.part, b.1.sum_part⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Subtract a given share decomposition of `x`. -/
def subtract {ι : Type} [Finite ι] {x : E → G}
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e) :
    Shares ι x ≃ E × Shares ι (fun _ : Unit => (0 : G)) where
  toFun a := (a.base, ⟨(), fun i => a.part i - u i a.base, by
    cases nonempty_fintype ι
    rw [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, ← finsum_eq_sum_of_fintype,
      ← finsum_eq_sum_of_fintype, a.sum_part, hu, sub_self]⟩)
  invFun b := ⟨b.1, fun i => b.2.part i + u i b.1, by
    cases nonempty_fintype ι
    rw [finsum_eq_sum_of_fintype, Finset.sum_add_distrib, ← finsum_eq_sum_of_fintype,
      ← finsum_eq_sum_of_fintype, b.2.sum_part, hu, zero_add]⟩
  left_inv a := Shares.ext rfl (funext fun i => sub_add_cancel ..)
  right_inv b := Prod.ext rfl (Shares.ext rfl (funext fun i => add_sub_cancel_right ..))

end Shares

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_MaskConvexity
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The cost of finite reads: convexity, zeros, nonnegativity

Foundational parts of `t:read`. The rest (closed-form baseline,
profile dependence, etc.) is in the finite read lemmas.

The convexity is stated for the single scale of a read in a fixed
context, as needed; underlying it is joint convexity of raw cost
for placement (`Price.convexOn_center`) together with linearity
of each baseline cost individually.

We also prove the nonnegativity result for reads without assuming
a full label at the origin, with arbitrary coefficients.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {ι E G K : Type} [Finite ι] [AddCommGroup G] [Field K]
  {v : AbsoluteValue K ℝ}

/-! ## Adding copies to the base before reading -/

open scoped Classical

/-! ## Scaling -/

/-- Scale each set of holding sites. -/
def scaleSites (s : ι → Finset Plane) (r : ℝ) : ι → Finset Plane :=
  fun i => (s i).image (r • ·)

omit [Finite ι] in
@[simp] lemma scaleSites_one (s : ι → Finset Plane) : scaleSites s 1 = s := by
  funext i
  simp [scaleSites]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Slices
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Translating a block of variables

We derive the coefficient identity for Bose row translation.
Slice a series in variables `X ⊕ Y` by `Y`-degree. Each slice is a
monomial over `K⟦X⟧`. We translate the `Y` variables of each slice and add
back up (requiring coefficientwise convergence). Coefficients use
the polynomial Hasse calculus.

* `HasShift` says that the translated slices of a series sum to another
  series.
* `HasShift.coeff_formula` is the identity with binomial multipliers.
* `HasShift.of_poly` is the case of a `Y`-polynomial with arbitrary shifts.
* `HasShift.of_continuous` works on any series, given a continuous ring
  hom realizing the shift (e.g., formal-series substitution).

In applications `K` will have the discrete topology here, regardless
of any analytic prices; the resulting coefficient sums are finite.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Slices

open MvPowerSeries WithPiTopology
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

variable {K X Y : Type} [CommSemiring K]

variable [TopologicalSpace K]

/-- Translate slice-by-slice. -/
def HasShift (a : Y → MvPowerSeries X K) (F G : MvPowerSeries (X ⊕ Y) K) : Prop :=
  HasSum (fun e =>
    embed (MvPolynomial.translate a (MvPolynomial.monomial e (slice F e)))) G

end OAI.NumberTheory.ExtendedRiemannHypothesis.Slices
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Proof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The mask theorem

We complete the proof of `Mask.Law`, using the general tap
upper bound obtained via extrusion.

* For the upper bound, pay for adding side rows using the
  scalar formula; then add the head taps.
* For the lower bound we have to know that the independent
  dummy system costs at least the dummy integral. We use
  *completion*: one by one, tap each side variable also at
  the head profile. By the tap upper bound this costs at most
  the increase in dummy integral. At full completion we are
  back in the case of independently tapped rows, where the
  scalar formula applies again.
-/

noncomputable section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Bose

open BoseInsertion

def maskSetup [Bose.Law] {R K : Type} [CommRing R] [Field K] (P : Pricing R K)
    {t : ℝ} (ht : 0 < t) : Setup R K :=
  ⟨P, t, ht, Bose.Law.at_scale P ht⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Box
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Counting by width; injectivity of reduction on width boxes

If a norm is large enough that a difference cannot fit in the ideal,
the box injects into the quotient.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {x y : 𝓞 K} {h : ℝ}

abbrev WidthBox (K : Type*) [Field K] [NumberField K] (h : ℝ) :=
  {x : 𝓞 K // WidthLE x h}

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Locate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numerical localization

Here we prove t:loc's numerical core: the affine bound is dominated
globally, and possible shallowness against the bound is confined to a
zone which is additive in the degree. Profiles are measured in units of
the small parameter c.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

/-- Affine comparison bound (ℓᵢ), additive in (degree, momentum). -/
def aff (i : ℕ) (P : Plane) : ℝ :=
  l.A * P 0 + i * l.C - p.kappa * (2 * p.T * P 0 + P 1)

/-! ### The degree-zero controller -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Crossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Crossing for tensor prices

Generalize the complex crossing decomposition in `Tensor.WireGeometry` to an arbitrary field.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open Filter Topology

variable (K : Type) [Field K]

variable {X Y R R' : Type}

variable {K}

def Works [Fintype R] [Fintype R'] (f : Cut K X Y R) (g : Cut K X Y R') :=
  tmul (W K X) (W K Y) = f.eval + g.eval ∘ rev

/-! ## The shifted decomposition -/

variable (K)
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-- Predicate on dimension rates and scale, with all the types existential. -/
def CutSizes (x y r r' : ℝ) (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
    (f : Cut K X Y R) (g : Cut K X Y R'),
    bits X = x * n ∧ bits Y = y * n ∧ bits R = r * n ∧ bits R' = r' * n ∧ Works f g

/-! ## A charge calculus (compare TP) -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adeles and ideles

Standard objects for a number field. We use a unified index `Place K` so that
we can use `RestrictedProduct` directly; both finite and infinite places run
through exactly once. Each completion has exactly the standard topology;
we work with our normalized norm, which extends the norm below.
`Adele` is defined directly as the usual restricted product (and differs in
implementation from Mathlib's `NumberField.AdeleRing`, which treats the
infinite places separately).
`Idele` is the restricted product, and equivalent as a topological group to
the units of the adeles, with Mathlib's unit topology.

Diagonals: `algebraMap` and `Idele.diag`. Single-place injections: `single`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Adele

variable (v : Place K)

instance instNontrivial : Nontrivial (Adele K) :=
  let w : InfinitePlace K := Classical.ofNonempty
  (eval (.inf w)).toRingHom.domain_nontrivial

lemma mul_single (x : Adele K) (y : v.Completion) :
    x * single v y = single v (x v * y) :=
  (RestrictedProduct.mul_single _ _ _ _).symm

lemma eventually_mem (x : Adele K) : ∀ᶠ v in cofinite, x v ∈ v.subring := x.2

end Adele

/-! ### Topology -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation Filter Topology

namespace Artin

variable {k G H : Type} [Field k]
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  (A B : Artin k G)

abbrev Hom := IntertwiningMap A.ρ B.ρ
abbrev Iso := Representation.Equiv A.ρ B.ρ

/-- Character inner product, defined as Hom dimension. -/
def pair : ℕ := Module.finrank k (A.Hom B)

theorem character_iso (e : A.Iso B) :
    A.character = B.character := char_iso e

namespace Irr

def ofRep (hr : A.Irred) : Irr k G :=
  ⟨A.character, _, hr, rfl⟩

instance irred (i : Irr k G) : i.rep.Irred := i.exists_rep.choose_spec.1

end Irr

def mult (i : Irr k G) : ℕ := i.rep.pair A

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.character_res
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary Artin representation lemmas

Here we include dimensions, irreducibles, equivariant maps,
the unit representation, and invariants. No compactness or
semisimplicity assumptions here.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable {A B} in
lemma Hom.map_rho (f : A.Hom B) (g : G) (x : A.V) :
    f (A.ρ g x) = B.ρ g (f x) :=
  f.isIntertwining _ _ g x

variable {A B} in
lemma Iso.character (f : A.Iso B) : A.character = B.character :=
  character_iso A B f

theorem character_apply (g : G) :
    A.character g = LinearMap.trace k A.V (A.ρ g) := rfl

@[simp] theorem character_conj (g h : G) :
    A.character (g * h * g⁻¹) = A.character h :=
  A.ρ.char_conj ..

theorem dim_pos_iff : 0 < A.dim ↔ Nontrivial A.V :=
  Module.finrank_pos_iff

theorem dim_eq_zero_iff : A.dim = 0 ↔ Subsingleton A.V :=
  Module.finrank_zero_iff

theorem dim_iso (e : A.Iso B) : A.dim = B.dim :=
  e.toLinearEquiv.finrank_eq

@[simp] theorem dim_prod [IsTopologicalGroup G] :
    (A.prod B).dim = A.dim + B.dim := Module.finrank_prod

@[simp] theorem dim_dual [IsTopologicalGroup G] :
    A.dual.dim = A.dim := Subspace.dual_finrank_eq

@[simp] theorem dim_tensor [IsTopologicalGroup G] :
    (A.tensor B).dim = A.dim * B.dim := Module.finrank_tensorProduct

@[simp] theorem dim_comp {H : Type} [Group H] [TopologicalSpace H]
    (f : H →* G) (hf : Continuous f) :
    (A.comp f hf).dim = A.dim := rfl

@[simp] theorem dim_restrict (S : Subgroup G) :
    (A.restrict S).dim = A.dim := rfl

theorem pair_pos_iff :
    0 < A.pair B ↔ ∃ f : A.Hom B, f ≠ 0 :=
  Module.finrank_pos_iff.trans (nontrivial_iff_exists_ne 0)

lemma Irred.nontrivial {A : Artin k G} (h : A.Irred) : Nontrivial A.V := by
  contrapose! h
  intro hA
  refine bot_ne_top (α := Subrepresentation A.ρ)
    (Subrepresentation.toSubmodule_injective ?_)
  exact Subsingleton.elim _ _

lemma Irred.dim_pos {A : Artin k G} (h : A.Irred) : 0 < A.dim :=
  A.dim_pos_iff.mpr h.nontrivial


lemma irred_iff : A.Irred ↔
    0 < A.dim ∧ ∀ W : Subrepresentation A.ρ,
      W.toSubmodule = ⊥ ∨ W.toSubmodule = ⊤ := by
  constructor
  · intro h
    refine ⟨h.dim_pos, fun W => ?_⟩
    obtain rfl | rfl := eq_bot_or_eq_top W
    · exact .inl rfl
    · exact .inr rfl
  · rintro ⟨hp,h⟩
    have := A.dim_pos_iff.mp hp
    refine (isSimpleOrder_iff _).mpr ⟨⟨⊥, ⊤, fun e => ?_⟩, fun W => ?_⟩
    · exact bot_ne_top (α := Submodule k A.V) (congrArg Subrepresentation.toSubmodule e)
    · obtain hh | hh := h W
      · exact .inl (Subrepresentation.toSubmodule_injective hh)
      · exact .inr (Subrepresentation.toSubmodule_injective hh)

variable {A B} in
theorem Irred.injective (h : A.Irred) (f : A.Hom B) (hf : f ≠ 0) :
    Function.Injective f :=
  (IsIrreducible.injective_or_eq_zero f).resolve_right hf


variable {A B} in
theorem Irred.surjective (h : B.Irred) (f : A.Hom B) (hf : f ≠ 0) :
    Function.Surjective f := by
  obtain e|e := (B.irred_iff.mp h).2 f.range
  · exfalso
    refine hf (IntertwiningMap.ext ?_)
    exact LinearMap.range_eq_bot.mp e
  · exact LinearMap.range_eq_top.mp e

theorem pair_pos_of_injective (ha : 0 < A.dim) (f : A.Hom B) (hf : Function.Injective f) :
    0 < A.pair B := by
  have := A.dim_pos_iff.mp ha
  obtain ⟨x,y,hxy⟩ := exists_pair_ne A.V
  exact (pair_pos_iff ..).mpr ⟨f, fun e => hxy (hf (by rw [e]; rfl))⟩

theorem pair_self_pos (ha : 0 < A.dim) : 0 < A.pair A :=
  pair_pos_of_injective A A ha (.id _) Function.injective_id

variable {A B} in
theorem Irred.pair_pos_iff (h : A.Irred) :
    0 < A.pair B ↔ ∃ f : A.Hom B, Function.Injective f :=
  ⟨fun hp => let ⟨f,hf⟩ := (A.pair_pos_iff B).mp hp; ⟨f,h.injective f hf⟩,
   fun ⟨f,hf⟩ => pair_pos_of_injective A B h.dim_pos f hf⟩


variable {A B} in
theorem Irred.pair_pos_iff_iso (ha : A.Irred) (hb : B.Irred) :
    0 < A.pair B ↔ Nonempty (A.Iso B) := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := (A.pair_pos_iff B).mp h
    exact ⟨f.ofBijective ⟨ha.injective f hf, hb.surjective f hf⟩⟩
  · rintro ⟨e⟩
    exact ha.pair_pos_iff.mpr ⟨e.toIntertwiningMap, EquivLike.injective e⟩


variable (k G) in
@[implicit_reducible] def inert (V : Type) [AddCommGroup V] [Module k V]
    [Module.Finite k V] : Artin k G where
  V := V
  ρ := trivial k G V
  isOpen_ker := by
    convert isOpen_univ using 1
    all_goals try with_reducible_and_instances rfl
    exact Set.eq_univ_of_forall (fun _ => rfl)

variable (k G) in
/-- Unit representation. -/
abbrev triv := inert k G k

@[simp] theorem triv_rho (g : G) : (triv k G).ρ g = 1 := rfl

@[simp] theorem dim_triv : (triv k G).dim = 1 := Module.finrank_self _

@[simp] theorem character_triv : (triv k G).character = 1 := by
  funext g
  exact ((triv k G).character_one.trans (by rw [dim_triv, Nat.cast_one]; rfl))

/-- Equivariant maps from the unit representation give invariants. -/
def homTriv : (triv k G).Hom A ≃ₗ[k] A.ρ.invariants where
  toFun f := ⟨f (1 : k), fun g => (f.map_rho g (1 : k)).symm⟩
  invFun x := ⟨LinearMap.toSpanSingleton k A.V x.val, fun g =>
    LinearMap.ext fun c => by
      change c • x.val = A.ρ g (c • x.val)
      rw [map_smul, x.prop g]⟩
  left_inv f := DFunLike.ext _ _ fun c => by
    change k at c
    change c • f (1 : k) = f c
    rw [← map_smul]
    exact congrArg (fun x : k => f x) (mul_one c)
  right_inv x := Subtype.ext (one_smul k x.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem homTriv_apply (f : (triv k G).Hom A) :
    (A.homTriv f).val = f (1 : k) := rfl

section Zero

variable (k G) in
/-- Zero representation. -/
abbrev null := inert k G (Fin 0 → k)

@[simp] theorem dim_null : (null k G).dim = 0 :=
  (null k G).dim_eq_zero_iff.mpr (inferInstanceAs (Subsingleton (Fin 0 → k)))

theorem pair_of_dim_zero_left (h : A.dim = 0) : A.pair B = 0 := by
  have := A.dim_eq_zero_iff.mp h
  apply Module.finrank_zero_iff.mpr
  exact ⟨fun f g => IntertwiningMap.ext (Subsingleton.elim ..)⟩

theorem pair_of_dim_zero_right (h : B.dim = 0) : A.pair B = 0 := by
  have := B.dim_eq_zero_iff.mp h
  apply Module.finrank_zero_iff.mpr
  exact ⟨fun f g => IntertwiningMap.ext (Subsingleton.elim ..)⟩

@[simp] theorem pair_null_left : (null k G).pair A = 0 :=
  pair_of_dim_zero_left _ _ dim_null

@[simp] theorem pair_null_right : A.pair (null k G) = 0 :=
  pair_of_dim_zero_right _ _ dim_null

@[simp] theorem mult_null (i : Irr k G) :
    (null k G).mult i = 0 :=
  pair_null_right _

end Zero

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Quotient
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.character_res
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restriction and quotients of Artin representations

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable {H : Type} [Group H] [TopologicalSpace H]

section
variable (f : H →* G) (hf : Continuous f)

@[simp] theorem ker_comp : (A.comp f hf).ρ.ker = A.ρ.ker.comap f := rfl

def homComp : A.Hom B →ₗ[k] (A.comp f hf).Hom (B.comp f hf) where
  toFun x := ⟨x.toLinearMap, fun h => x.isIntertwining' (f h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem homComp_apply (x : A.Hom B) (v : A.V) :
    A.homComp B f hf x v = x v := rfl

def homCompEquiv (hs : Function.Surjective f) :
    A.Hom B ≃ₗ[k] (A.comp f hf).Hom (B.comp f hf) where
  __ := A.homComp B f hf
  invFun x := ⟨x.toLinearMap, hs.forall.mpr x.isIntertwining'⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pair_comp (hs : Function.Surjective f) :
    (A.comp f hf).pair (B.comp f hf) = A.pair B :=
  (A.homCompEquiv B f hf hs).finrank_eq.symm


def subrepComp (hs : Function.Surjective f) :
    Subrepresentation A.ρ ≃o Subrepresentation (A.comp f hf).ρ where
  toFun W := ⟨W.toSubmodule, fun h => W.apply_mem_toSubmodule (f h)⟩
  invFun W := ⟨W.toSubmodule, hs.forall.mpr W.apply_mem_toSubmodule⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end


section
variable (f : G →* H) (hs : Function.Surjective f)
  (ho : IsOpenMap f) (ha : f.ker ≤ A.ρ.ker)

def descended (hs : Function.Surjective f) (ha : f.ker ≤ A.ρ.ker) :
    Representation k H A.V :=
  (QuotientGroup.lift _ A.ρ ha).comp
    (QuotientGroup.quotientKerEquivOfSurjective f hs).symm.toMonoidHom

omit [TopologicalSpace H] in
lemma descended_apply (g : G) : A.descended f hs ha (f g) = A.ρ g := by
  let e := QuotientGroup.quotientKerEquivOfSurjective f hs
  change (QuotientGroup.lift _ A.ρ ha) (e.symm (e ↑g)) = _
  rw [e.symm_apply_apply]
  rfl

/-- Pass through an epimorphism. -/
@[implicit_reducible] def descend (hs : Function.Surjective f)
    (ho : IsOpenMap f) (ha : f.ker ≤ A.ρ.ker) : Artin k H where
  V := A.V
  ρ := A.descended f hs ha
  isOpen_ker := by
    rw [← Set.image_preimage_eq ((A.descended f hs ha).ker : Set H) hs]
    apply ho
    convert A.isOpen_ker using 1
    all_goals try with_reducible_and_instances rfl
    ext g
    change A.descended f hs ha (f g) = 1 ↔ A.ρ g = 1
    rw [descended_apply]

@[simp] theorem descend_apply (g : G) : (A.descend f hs ho ha).ρ (f g) = A.ρ g :=
  descended_apply ..


@[simp] theorem descend_comp (hf : Continuous f) : (A.descend f hs ho ha).comp f hf = A := by
  cases A
  dsimp only [comp, descend]
  congr 1
  apply MonoidHom.ext
  intro g
  rw [MonoidHom.comp_apply, descended_apply]

@[simp] theorem character_descend (g : G) :
    (A.descend f hs ho ha).character (f g) = A.character g := by
  rw [character_apply,descend_apply]
  rfl

end


def kernel : OpenNormalSubgroup G where
  toSubgroup := A.ρ.ker
  isOpen' := A.isOpen_ker
  isNormal' := MonoidHom.normal_ker _

section
variable [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]

/-- As a representation of a quotient group. -/
@[implicit_reducible]
def quotient (h : N ≤ A.ρ.ker) : Artin k (G ⧸ N) :=
  A.descend (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    QuotientGroup.isOpenMap_coe (by rwa [QuotientGroup.ker_mk'])

variable (h : N ≤ A.ρ.ker)

@[simp] theorem quotient_apply (g : G) :
    (A.quotient N h).ρ (g : G ⧸ N) = A.ρ g :=
  A.descend_apply ..

@[simp] theorem character_quotient (g : G) :
    (A.quotient N h).character (g : G ⧸ N) = A.character g :=
  A.character_descend ..

@[simp] theorem quotient_comp :
    (A.quotient N h).comp (QuotientGroup.mk' N) QuotientGroup.continuous_mk = A :=
  A.descend_comp ..

end


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Pairing
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.character_res
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Character pairing of Artin representations

We extend normalized summation to the infinite compact-group setting;
the extension only needs to be meaningful on characters of these
representations. The pairing has its finite-group formula in terms of
the averaging functional; in particular it is bilinear in characters.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [CharZero k]

theorem pair_eq_sum [Fintype G] :
    (A.pair B : k) = (Nat.card G : k)⁻¹ *
      ∑ g : G, B.character g * A.character g⁻¹ := by
  let : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact (A.ρ.card_inv_mul_sum_char_mul_char_eq_finrank B.ρ).symm


theorem pair_comm_finite [Finite G] : A.pair B = B.pair A := by
  let := Fintype.ofFinite G
  apply Nat.cast_injective (R := k)
  rw [pair_eq_sum, pair_eq_sum]
  congr 1
  exact Fintype.sum_equiv (_root_.Equiv.inv G) _ _ (fun g => by simp [mul_comm])

variable [IsTopologicalGroup G]

omit [CharZero k] in
@[simp] theorem pair_quotient (N : Subgroup G) [N.Normal]
    (ha : N ≤ A.ρ.ker) (hb : N ≤ B.ρ.ker) :
    (A.quotient N ha).pair (B.quotient N hb) = A.pair B := by
  rw [← pair_comp _ _ (QuotientGroup.mk' N) QuotientGroup.continuous_mk
      (QuotientGroup.mk'_surjective N), quotient_comp, quotient_comp]

variable [CompactSpace G]

theorem pair_comm : A.pair B = B.pair A := by
  let N := (A.kernel ⊓ B.kernel).toSubgroup
  erw [← A.pair_quotient B N inf_le_left inf_le_right, pair_comm_finite, pair_quotient]


open Filter

variable (k G) in
/-- Average functional, to apply to functions such as characters.
Use a linear extension of eventual-value; do not expect a canonical
average on arbitrary functions. -/
def average : (G → k) →ₗ[k] k :=
  have : Nonempty (OpenNormalSubgroup G) := ⟨(triv k G).kernel⟩
  (filterAverage atBot k).comp (LinearMap.pi sampleMean)

theorem pair_eq_average :
    (A.pair B : k) = average k G (fun g => B.character g * A.character g⁻¹) := by
  symm
  rw [average, LinearMap.comp_apply]
  have : Nonempty (OpenNormalSubgroup G) := ⟨A.kernel⟩
  apply filterAverage_eq
  filter_upwards [eventually_le_atBot A.kernel, eventually_le_atBot B.kernel]
    with U ha hb
  change U.toSubgroup ≤ A.ρ.ker at ha
  change U.toSubgroup ≤ B.ρ.ker at hb
  change sampleMean U _ = _
  let := Fintype.ofFinite (G ⧸ U.toSubgroup)
  rw [← A.pair_quotient B U.toSubgroup ha hb, pair_eq_sum, sampleMean,
    LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  change B.character t.out * A.character t.out⁻¹ = _
  rw [← B.character_quotient U.toSubgroup hb, ← A.character_quotient U.toSubgroup ha,
    QuotientGroup.mk_inv, show (t.out : G ⧸ U.toSubgroup) = t from t.out_eq]


/-- `A.pairing` is the linear functional recovering multiplicities for A. -/
def pairing : (G → k) →ₗ[k] k :=
  (average k G).comp (LinearMap.mulRight k (fun g => A.character g⁻¹))

@[simp] theorem pairing_character : A.pairing B.character = A.pair B :=
  A.pair_eq_average B |>.symm

theorem pair_congr_right {B C : Artin k G} (h : B.character = C.character) :
    A.pair B = A.pair C := by
  apply Nat.cast_injective (R := k)
  rw [← pairing_character, h, pairing_character]

theorem pair_congr_left {A B : Artin k G} (C : Artin k G)
    (h : A.character = B.character) :
    A.pair C = B.pair C := by
  rw [pair_comm, pair_comm B, C.pair_congr_right h]

theorem mult_congr {A B : Artin k G} (h : A.character = B.character) :
    A.mult = B.mult :=
  funext fun _ => pair_congr_right _ h


@[simp] theorem pair_dual : A.dual.pair B.dual = A.pair B := by
  apply Nat.cast_injective (R := k)
  rw [pair_eq_average, pair_comm A, pair_eq_average]
  congr 1
  funext g
  simp [mul_comm]


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BaseChange
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.character_conj _root_.OAI.NumberTheory.Transcendence.Artin.character_descend _root_.OAI.NumberTheory.Transcendence.Artin.character_quotient _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.character_triv _root_.OAI.NumberTheory.Transcendence.Artin.descend_apply _root_.OAI.NumberTheory.Transcendence.Artin.descend_comp _root_.OAI.NumberTheory.Transcendence.Artin.dim_comp _root_.OAI.NumberTheory.Transcendence.Artin.dim_dual _root_.OAI.NumberTheory.Transcendence.Artin.dim_null _root_.OAI.NumberTheory.Transcendence.Artin.dim_prod _root_.OAI.NumberTheory.Transcendence.Artin.dim_restrict _root_.OAI.NumberTheory.Transcendence.Artin.dim_tensor _root_.OAI.NumberTheory.Transcendence.Artin.dim_triv _root_.OAI.NumberTheory.Transcendence.Artin.homComp_apply _root_.OAI.NumberTheory.Transcendence.Artin.homTriv_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_comp _root_.OAI.NumberTheory.Transcendence.Artin.pair_dual _root_.OAI.NumberTheory.Transcendence.Artin.pair_null_left _root_.OAI.NumberTheory.Transcendence.Artin.pair_null_right _root_.OAI.NumberTheory.Transcendence.Artin.pair_quotient _root_.OAI.NumberTheory.Transcendence.Artin.pairing_character _root_.OAI.NumberTheory.Transcendence.Artin.quotient_apply _root_.OAI.NumberTheory.Transcendence.Artin.quotient_comp _root_.OAI.NumberTheory.Transcendence.Artin.triv_rho
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Scalar extension and permutation actions as Artin representations. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Artin
open TensorProduct Filter Topology

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Artin k G)

section

variable (L : Type) [Field L] [Algebra k L]

/-- Extend scalars to L. -/
@[implicit_reducible] def baseChange : Artin L G where
  V := L ⊗[k] A.V
  ρ :=
    { toFun := fun g => LinearMap.baseChange L (A.ρ g)
      map_one' := by rw [map_one, LinearMap.baseChange_one]
      map_mul' := fun g h => by rw [map_mul, LinearMap.baseChange_mul] }
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [A.eventually_one] with g hg
    change LinearMap.baseChange L (A.ρ g) = 1
    rw [hg, LinearMap.baseChange_one]

@[simp] lemma dim_baseChange : (A.baseChange L).dim = A.dim :=
  Module.finrank_baseChange

@[simp] lemma character_baseChange (g : G) :
    (A.baseChange L).character g = algebraMap k L (A.character g) :=
  LinearMap.trace_baseChange _ _

end

@[implicit_reducible] def onSubmodule (W : Submodule k A.V)
    (hW : ∀ g, W ≤ W.comap (A.ρ g)) : Artin k G where
  V := W
  ρ := A.ρ.subrepresentation W hW
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [A.eventually_one] with g hg
    change _ = (1 : Module.End k W)
    refine LinearMap.ext fun x => Subtype.ext ?_
    change A.ρ g x.val = x.val
    rw [hg]; rfl

variable (k) {X : Type} (σ : G →* Equiv.Perm X) (hσ : IsOpen (σ.ker : Set G))

section
variable [Finite X]

/-- Functions on a finite G-set. -/
@[implicit_reducible] def permFun (ho : IsOpen (σ.ker : Set G)) : Artin k G where
  V := X → k
  ρ :=
    { toFun := fun g => {
        toFun := fun x i => x ((σ g)⁻¹ i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul, mul_inv_rev]; rfl }
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [ho.mem_nhds σ.ker.one_mem] with g hg
    change σ g = 1 at hg
    change _ = (1 : Module.End k (X → k))
    refine LinearMap.ext fun x => funext fun i => ?_
    change x ((σ g)⁻¹ i) = _
    rw [hg]; rfl

end

end OAI.NumberTheory.Transcendence.Artin
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Hom
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.character_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.character_descend _root_.OAI.NumberTheory.Transcendence.Artin.character_quotient _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.descend_apply _root_.OAI.NumberTheory.Transcendence.Artin.descend_comp _root_.OAI.NumberTheory.Transcendence.Artin.dim_baseChange _root_.OAI.NumberTheory.Transcendence.Artin.homComp_apply _root_.OAI.NumberTheory.Transcendence.Artin.ker_comp _root_.OAI.NumberTheory.Transcendence.Artin.pair_dual _root_.OAI.NumberTheory.Transcendence.Artin.pair_quotient _root_.OAI.NumberTheory.Transcendence.Artin.pairing_character _root_.OAI.NumberTheory.Transcendence.Artin.quotient_apply _root_.OAI.NumberTheory.Transcendence.Artin.quotient_comp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Artin equivariant Hom API

A few constructions not already directly supplied by
`Representation.IntertwiningMap`, and wrappers for convenience.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

section
variable {A B C}

variable (A) in
/-- Postcomposition. -/
abbrev post :
    B.Hom C →ₗ[k] A.Hom B →ₗ[k] A.Hom C :=
  IntertwiningMap.llcomp A.ρ B.ρ C.ρ

variable (C) in
/-- Precomposition. -/
abbrev pre :
    A.Hom B →ₗ[k] B.Hom C →ₗ[k] A.Hom C :=
  (post (B := B) (C := C) A).flip

variable (A) in
def postIso (e : B.Iso C) :
    A.Hom B ≃ₗ[k] A.Hom C :=
  LinearEquiv.ofLinearMap (post A e.toIntertwiningMap) (post A e.symm.toIntertwiningMap)
    (LinearMap.ext fun f => DFunLike.ext _ _ fun v => e.apply_symm_apply (f v))
    (LinearMap.ext fun f => DFunLike.ext _ _ fun v => e.symm_apply_apply (f v))

theorem pair_iso_right (C : Artin k G) (e : A.Iso B) : C.pair A = C.pair B :=
  (postIso C e).finrank_eq

theorem mult_iso (e : A.Iso B) : A.mult = B.mult :=
  funext fun _ => pair_iso_right _ e

theorem post_injective (A : Artin k G) {f : B.Hom C} (hf : Function.Injective f) :
    Function.Injective (post A f) :=
  fun _ _ h => DFunLike.ext _ _ fun v => hf (DFunLike.congr_fun h v)


theorem pair_le_post (A : Artin k G) (f : B.Hom C) (hf : Function.Injective f) :
    A.pair B ≤ A.pair C :=
  LinearMap.finrank_le_finrank_of_injective (post_injective A hf)

theorem mult_le_of_injective (f : A.Hom B) (hf : Function.Injective f) (i : Irr k G) :
    A.mult i ≤ B.mult i :=
  pair_le_post _ f hf

theorem dim_le_of_injective (f : A.Hom B) (hf : Function.Injective f) :
    A.dim ≤ B.dim :=
  LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hf

end

variable [IsTopologicalGroup G]


def fst : (A.prod B).Hom A := IntertwiningMap.fst k A.ρ B.ρ
def snd : (A.prod B).Hom B := IntertwiningMap.snd k A.ρ B.ρ
def inl : A.Hom (A.prod B) := IntertwiningMap.inl k A.ρ B.ρ
def inr : B.Hom (A.prod B) := IntertwiningMap.inr k A.ρ B.ρ

@[simp] theorem fst_apply (x : (A.prod B).V) : A.fst B x = x.1 := rfl
@[simp] theorem snd_apply (x : (A.prod B).V) : A.snd B x = x.2 := rfl
@[simp] theorem inl_apply (x : A.V) : A.inl B x = (x,0) := rfl
@[simp] theorem inr_apply (x : B.V) : A.inr B x = (0,x) := rfl

theorem inl_add_inr (x : A.V) (y : B.V) :
    A.inl B x + A.inr B y = (x,y) :=
  Prod.ext (add_zero x) (zero_add y)


def homProdRight : A.Hom (B.prod C) ≃ₗ[k] A.Hom B × A.Hom C where
  __ := (post A (fst B C)).prod (post A (snd B C))
  invFun p := p.1.prod p.2
  left_inv _ := rfl
  right_inv _ := rfl

variable {A B C} in
def Hom.coprod (f : A.Hom C) (g : B.Hom C) : (A.prod B).Hom C :=
  f.comp (fst A B) + g.comp (snd A B)

variable {A B C} in
@[simp] theorem Hom.coprod_apply (f : A.Hom C) (g : B.Hom C) (x : (A.prod B).V) :
    f.coprod g x = f x.1 + g x.2 := rfl

def homProdLeft : (A.prod B).Hom C ≃ₗ[k] A.Hom C × B.Hom C where
  __ := (pre C (inl A B)).prod (pre C (inr A B))
  invFun p := p.1.coprod p.2
  left_inv f := DFunLike.ext _ _ fun x => by
    change f (inl A B x.1) + f (inr A B x.2) = f x
    rw [← map_add, inl_add_inr]
    rfl
  right_inv p := Prod.ext
    (DFunLike.ext _ _ fun x => show p.1 x + p.2 0 = p.1 x by simp)
    (DFunLike.ext _ _ fun x => show p.1 0 + p.2 x = p.2 x by simp)


@[simp] theorem pair_prod_left :
    (A.prod B).pair C = A.pair C + B.pair C :=
  (homProdLeft A B C).finrank_eq.trans Module.finrank_prod

@[simp] theorem pair_prod_right :
    A.pair (B.prod C) = A.pair B + A.pair C :=
  (homProdRight A B C).finrank_eq.trans Module.finrank_prod

@[simp] theorem mult_prod (i : Irr k G) :
    (A.prod B).mult i = A.mult i + B.mult i :=
  pair_prod_right _ A B

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Semisimple
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.pair_dual _root_.OAI.NumberTheory.Transcendence.Artin.pair_quotient _root_.OAI.NumberTheory.Transcendence.Artin.pairing_character
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semisimplicity of Artin representations

Over compact groups in characteristic zero. We work with
subrepresentations, complements, and resulting splittings.
We also give some useful proof principles: finding a
constituent, peeling off a summand, and induction on
representations.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G]

section Subrep
variable (W : Subrepresentation A.ρ)

@[implicit_reducible]
def subrep : Artin k G :=
  A.onSubmodule W.toSubmodule (fun g _ h => W.apply_mem_toSubmodule g h)

def incl : (A.subrep W).Hom A :=
  ⟨W.toSubmodule.subtype, fun _ => rfl⟩

@[simp] theorem incl_apply (x : (A.subrep W).V) :
    A.incl W x = x.val := rfl

theorem incl_injective : Function.Injective (A.incl W) := Subtype.val_injective

@[simp] theorem dim_subrep :
    (A.subrep W).dim = Module.finrank k W.toSubmodule := rfl

end Subrep

/-- A nonzero representation has a simple subrepresentation. -/
theorem exists_irred (h : 0 < A.dim) :
    ∃ B : Artin k G, B.Irred ∧ ∃ f : B.Hom A, Function.Injective f := by
  induction A using (measure dim).wf.induction with
  | h A ih =>
    by_cases hi : A.Irred
    · exact ⟨A,hi,.id _,Function.injective_id⟩
    rw [A.irred_iff] at hi
    push Not at hi
    obtain ⟨W,hb,ht⟩ := hi h
    obtain ⟨B,hB,f,hf⟩ := ih (A.subrep W)
      (Submodule.finrank_lt ht) (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hb))
    exact ⟨B,hB,(A.incl W).comp f,(A.incl_injective W).comp hf⟩

variable [CompactSpace G] [CharZero k]

/-- Semisimplicity via Maschke on a finite quotient. -/
theorem semisimple : IsSemisimpleRepresentation A.ρ := by
  let N := A.kernel.toSubgroup
  let B := A.quotient N le_rfl
  have hb : IsSemisimpleRepresentation B.ρ := inferInstance
  rw [← A.quotient_comp N le_rfl]
  exact (B.subrepComp (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective N)).complementedLattice_iff.mp hb

theorem exists_complement (W : Subrepresentation A.ρ) :
    ∃ W' : Subrepresentation A.ρ, IsCompl W.toSubmodule W'.toSubmodule := by
  have := A.semisimple
  obtain ⟨W',h⟩ := exists_isCompl W
  exact ⟨W', disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.inf_eq_bot),
    codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.sup_eq_top)⟩


section
variable {A B}

theorem split_injection (f : A.Hom B) (hf : Function.Injective f) :
    ∃ (C : Artin k G) (e : (A.prod C).Iso B), ∀ x, e (x,0) = f x := by
  obtain ⟨W,h⟩ := B.exists_complement f.range
  have hd : Disjoint f.toLinearMap.range W.toSubmodule.subtype.range := by
    rw [Submodule.range_subtype]
    exact h.disjoint
  have hb : Function.Bijective (f.coprod (B.incl W)) := by
    change Function.Bijective (f.toLinearMap.coprod W.toSubmodule.subtype)
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range _ _ hd,
        Submodule.ker_subtype, LinearMap.ker_eq_bot.mpr (show Function.Injective f.toLinearMap from hf),
        Submodule.prod_bot]
    · rw [← LinearMap.range_eq_top, LinearMap.range_coprod, Submodule.range_subtype]
      exact h.sup_eq_top

  refine ⟨_, IntertwiningMap.ofBijective _ hb, fun x => ?_⟩
  change f x + B.incl W 0 = f x
  rw [map_zero, add_zero]


theorem Irred.split (h : A.Irred) (hp : 0 < A.pair B) :
    ∃ C, Nonempty ((A.prod C).Iso B) := by
  obtain ⟨f,hf⟩ := h.pair_pos_iff.mp hp
  obtain ⟨C,e,-⟩ := split_injection f hf
  exact ⟨C,⟨e⟩⟩

end

theorem split_irred (h : 0 < A.dim) :
    ∃ B C : Artin k G, B.Irred ∧ Nonempty ((B.prod C).Iso A) := by
  obtain ⟨B,hB,f,hf⟩ := A.exists_irred h
  obtain ⟨C,e,-⟩ := split_injection f hf
  exact ⟨B,C,hB,⟨e⟩⟩

/-- Peel off irreducible summands. -/
@[elab_as_elim] theorem peel {motive : Artin k G → Prop} (A : Artin k G)
    (zero : ∀ A : Artin k G, A.dim = 0 → motive A)
    (step : ∀ (A B C : Artin k G), B.Irred → (B.prod C).Iso A →
      motive C → motive A) :
    motive A := by
  induction A using (measure dim).wf.induction with
  | h A ih =>
    rcases Nat.eq_zero_or_pos A.dim with h | h
    · exact zero A h
    · obtain ⟨B,C,hB,⟨e⟩⟩ := A.split_irred h
      refine step A B C hB e (ih C ?_)
      change C.dim < A.dim
      rw [← dim_iso _ _ e, dim_prod]
      exact Nat.lt_add_of_pos_left hB.dim_pos


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Character
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.character_res
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Characters classify Artin representations

Character equality iff isomorphism. Constituents and their
multiplicities. Linear independence. In `Irr` we retain
the character itself and arbitrarily choose its model `rep`.

For general characteristic-zero k, `mult` is an isotypic
multiplicity weighted by endomorphism-algebra dimension;
over algebraically closed k it is ordinary multiplicity.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)


@[simp] theorem Irr.character_ofRep (h : A.Irred) :
    (Irr.ofRep A h).character = A.character := rfl

variable [IsTopologicalGroup G] [CompactSpace G] [CharZero k]

@[simp] theorem mult_ofRep (h : A.Irred) :
    B.mult (Irr.ofRep A h) = A.pair B :=
  pair_congr_left _ (Irr.character_rep _)

theorem mult_eq_zero_iff : A.mult = 0 ↔ A.dim = 0 := by
  constructor
  · intro h
    by_contra! hp
    obtain ⟨B,hB,f,hf⟩ := A.exists_irred (Nat.pos_of_ne_zero hp)
    have hp := hB.pair_pos_iff.mpr ⟨f,hf⟩
    rw [← mult_ofRep _ _ hB,h] at hp
    exact (Nat.lt_irrefl 0) hp
  · exact fun h => funext fun _ => pair_of_dim_zero_right _ A h


/-- Embedding criterion. -/
theorem mult_le_iff : A.mult ≤ B.mult ↔ ∃ f : A.Hom B, Function.Injective f := by
  refine ⟨fun h => ?_, fun ⟨f,hf⟩ => mult_le_of_injective f hf⟩
  induction A using peel generalizing B with
  | zero A ha =>
    have := A.dim_eq_zero_iff.mp ha
    exact ⟨0,fun _ _ _ => Subsingleton.elim ..⟩
  | step A I C hi e ih =>
    rw [← mult_iso e] at h
    have hp : 0 < I.pair B := by
      rw [← mult_ofRep _ _ hi]
      apply lt_of_lt_of_le _ (h _)
      rw [mult_ofRep, pair_prod_right]
      exact Nat.add_pos_left (I.pair_self_pos hi.dim_pos) _
    obtain ⟨D,⟨p⟩⟩ := hi.split hp
    rw [← mult_iso p] at h
    obtain ⟨f,hf⟩ := ih D (fun i => by simpa only [mult_prod, add_le_add_iff_left] using h i)
    let g : (I.prod C).Hom (I.prod D) :=
      (I.fst C).prod (f.comp (I.snd C))
    have hg : Function.Injective g := fun _ _ d =>
      let a := congrArg Prod.fst d
      let b := congrArg Prod.snd d
      Prod.ext a (hf b)
    exact ⟨p.toIntertwiningMap.comp (g.comp e.symm.toIntertwiningMap),
      (EquivLike.injective p).comp (hg.comp (EquivLike.injective e.symm))⟩


theorem dim_le_of_mult_le (h : A.mult ≤ B.mult) : A.dim ≤ B.dim := by
  obtain ⟨f,hf⟩ := (A.mult_le_iff B).mp h
  exact dim_le_of_injective f hf

theorem iso_of_mult_le (h : A.mult ≤ B.mult) (hd : B.dim ≤ A.dim) : Nonempty (A.Iso B) := by
  obtain ⟨f,hf⟩ := (A.mult_le_iff B).mp h
  exact ⟨f.ofBijective ⟨hf,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
      (le_antisymm (dim_le_of_injective f hf) hd)).mp hf⟩⟩

theorem iso_iff_mult_eq : Nonempty (A.Iso B) ↔ A.mult = B.mult :=
  ⟨fun ⟨e⟩ => mult_iso e,
   fun h => iso_of_mult_le A B h.le (dim_le_of_mult_le B A h.ge)⟩

/-- Character criterion. -/
theorem iso_iff : Nonempty (A.Iso B) ↔ A.character = B.character :=
  ⟨fun ⟨e⟩ => e.character,
   fun h => (iso_iff_mult_eq A B).mpr (mult_congr h)⟩

variable {A B} in
def isoOfCharacter (h : A.character = B.character) : A.Iso B :=
  Classical.choice ((iso_iff ..).mpr h)


namespace Irr

variable (i j : Irr k G)

omit [IsTopologicalGroup G] [CompactSpace G] [CharZero k] in
@[simp] theorem character_inj : i.character = j.character ↔ i = j :=
  ⟨fun h => Irr.ext h, congrArg Irr.character⟩

@[simp] theorem iso_rep_iff : Nonempty (i.rep.Iso j.rep) ↔ i = j := by
  rw [iso_iff, character_rep, character_rep, character_inj]

omit [IsTopologicalGroup G] [CompactSpace G] [CharZero k] in
@[simp] theorem ofRep_rep : ofRep i.rep i.irred = i :=
  Irr.ext i.character_rep

@[simp] theorem pairing_character :
    A.pairing i.character = A.pair i.rep := by
  rw [← i.character_rep, Artin.pairing_character]

end Irr

variable {A B} in
theorem Irred.pair_pos_iff_character (ha : A.Irred) (hb : B.Irred) :
    0 < A.pair B ↔ A.character = B.character :=
  (ha.pair_pos_iff_iso hb).trans (iso_iff ..)

variable {A} in
theorem Irred.mult_pos_iff (ha : A.Irred) (i : Irr k G) :
    0 < A.mult i ↔ i.character = A.character := by
  rw [← i.character_rep]
  exact i.irred.pair_pos_iff_character ha


theorem finite_support_mult : (Function.support A.mult).Finite := by
  induction A using peel with
  | zero A ha => rw [A.mult_eq_zero_iff.mpr ha]; simp
  | step A B C h e ih =>
    rw [← mult_iso e]
    refine (ih.insert (Irr.ofRep B h)).subset ?_
    intro i hi
    by_cases hc : C.mult i = 0
    · have := Nat.pos_of_ne_zero hi
      rw [mult_prod, hc, add_zero] at this
      exact .inl (Irr.ext ((h.mult_pos_iff i).mp this))
    · exact .inr hc

/-- Irreducible constituents. -/
def constituents : Finset (Irr k G) :=
  A.finite_support_mult.toFinset

@[simp] theorem mem_constituents (i : Irr k G) :
    i ∈ A.constituents ↔ 0 < A.mult i := by
  simp [constituents, Nat.pos_iff_ne_zero]

@[simp] theorem constituents_null :
    (null k G).constituents = ∅ := by ext; simp

@[simp] theorem constituents_prod [DecidableEq (Irr k G)] :
    (A.prod B).constituents = A.constituents ∪ B.constituents := by
  ext; simp

/-- Peel with chosen irreducibles. -/
@[elab_as_elim] theorem peelIrr {motive : Artin k G → Prop} (A : Artin k G)
    (zero : ∀ A, A.dim = 0 → motive A)
    (step : ∀ A (i : Irr k G) C, (i.rep.prod C).Iso A →
      motive C → motive A) :
    motive A := by
  induction A using peel with
  | zero A h => exact zero A h
  | step A B C h e ih =>
    refine step A (Irr.ofRep B h) C (isoOfCharacter ?_) ih
    rw [← e.character]
    simp

omit [CompactSpace G] [CharZero k] in
@[simp] theorem character_dual_dual : A.dual.dual.character = A.character := by
  ext; simp

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Sum
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite direct sums of Artin representations

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

open scoped DirectSum Topology
open Filter

variable [IsTopologicalGroup G] {ι : Type}

@[implicit_reducible]
def directSum [Finite ι] (R : ι → Artin k G) : Artin k G where
  V := ⨁ i, (R i).V
  ρ := Representation.directSum fun i => (R i).ρ
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [eventually_all.mpr (fun i => (R i).eventually_one)] with g hg
    apply LinearMap.ext
    intro x
    ext i
    change DirectSum.lmap (fun i => (R i).ρ g) x i = x i
    rw [DirectSum.lmap_apply, hg]; rfl


/-- Sum of `n` copies. -/
@[implicit_reducible] def copies (n : ℕ) : Artin k G :=
  directSum (fun _ : Fin n => A)

/-- Direct sum over a finite set. -/
@[implicit_reducible] def sumOver (s : Finset ι) (R : ι → Artin k G) : Artin k G :=
  directSum (fun i : s => R i)


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Additive
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Additive invariants on Artin representations

This API is designed also for domains like odd representations.
`Stable` describes a class cut out by allowed constituents.
`IsAdditiveOn` (resp. `IsMultiplicativeOn`) describes an invariant
of such representations in a commutative monoid, taking direct sums
to sums (resp. products). We also give versions on all representations.
This file includes finite sum formulas; the next includes decomposition
and span principles.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G]

/-- Closed under finite sums and subrepresentations. -/
structure Stable (P : Artin k G → Prop) : Prop where
  base : P (null k G)
  prod {A B : Artin k G} : P A → P B → P (A.prod B)
  sub {A B : Artin k G} : P B → ∀ f : A.Hom B, Function.Injective f → P A

section
variable {M : Type*} [AddCommMonoid M]

structure IsAdditiveOn (P : Artin k G → Prop) (f : Artin k G → M) : Prop where
  stable : Stable P
  base : f (null k G) = 0
  congr {A B : Artin k G} : P A → A.character = B.character → f A = f B
  prod {A B : Artin k G} : P A → P B → f (A.prod B) = f A + f B

structure IsAdditive (f : Artin k G → M) : Prop where
  base : f (null k G) = 0
  congr {A B : Artin k G} : A.character = B.character → f A = f B
  prod (A B : Artin k G) : f (A.prod B) = f A + f B

end

variable {M : Type*} [CommMonoid M]

@[to_additive existing (dont_translate := k G) IsAdditiveOn]
structure IsMultiplicativeOn (P : Artin k G → Prop) (f : Artin k G → M) : Prop where
  stable : Stable P
  base : f (null k G) = 1
  congr {A B : Artin k G} : P A → A.character = B.character → f A = f B
  prod {A B : Artin k G} : P A → P B → f (A.prod B) = f A * f B

@[to_additive existing (dont_translate := k G) IsAdditive]
structure IsMultiplicative (f : Artin k G → M) : Prop where
  base : f (null k G) = 1
  congr {A B : Artin k G} : A.character = B.character → f A = f B
  prod (A B : Artin k G) : f (A.prod B) = f A * f B


variable {P : Artin k G → Prop} {f : Artin k G → M}

@[to_additive (dont_translate := k G)]
theorem IsMultiplicative.on (h : IsMultiplicative f) (hP : Stable P) :
    IsMultiplicativeOn P f :=
  ⟨hP, h.base, fun _ => h.congr, fun _ _ => h.prod ..⟩


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.compactSpace_GK _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common field -/

namespace OAI.NumberTheory.Transcendence

instance instIsAlgClosedSubtypeComplexMemIntermediateFieldRatQbar : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ

end OAI.NumberTheory.Transcendence
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Galois
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/

section
noncomputable section

open IntermediateField Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.Transcendence

/-! ### The Krull topology -/

/-! ### Global groups -/

variable (K : IntermediateField ℚ ℂ)

theorem forall_GK_apply_eq_iff {x : qbar} :
    (∀ g ∈ GK K, g x = x) ↔ (x : ℂ) ∈ K := by
  rw [← mem_qPart, ← fixedField_GK]
  exact (mem_fixedField_iff ..).symm

/-! ### Number fields inside `ℂ` -/

section Finite

variable [NumberField K]

variable (L : IntermediateField ℚ ℂ) [NumberField L]

omit [NumberField K] in
theorem GK_le_iff : GK K ≤ GK L ↔ L ≤ K := by
  refine ⟨fun h x hx => ?_, fun h => GK_antitone h⟩
  exact (forall_GK_apply_eq_iff K (x := inclQbar L ⟨x, hx⟩)).mp fun _ hg =>
    (mem_GK_iff_incl L).mp (h hg) _

end Finite

/-- Every open subgroup is some `GK`. -/
theorem exists_GK_eq (U : Subgroup GQ) (h : IsOpen (U : Set GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ GK L = U := by
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  have hf : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  have : NumberField L := NumberField.of_module_finite ℚ _
  exact ⟨L.map qbar.val, inferInstance, (GK_map L).trans he⟩

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Char
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Characters

Characters valued in the algebraic numbers (`qbar`) with open kernel.
Used for reciprocity; range not required to be finite (automatic over compact
domains).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology

namespace Char

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

instance instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar : MonoidHomClass (Char G) G qbar where
  map_one χ := map_one χ.toMonoidHom
  map_mul χ := map_mul χ.toMonoidHom

variable (χ : Char G)

lemma mem_ker {g : G} : g ∈ χ.ker ↔ χ g = 1 := Iff.rfl

end Char

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local-global Galois theory: definitions

We encode *pointed* p-adic places of a number field inside `ℂ` via embeddings of
the full `qbar` into `Qpbar p`. The associated Frobenius elements are **geometric**
(inverse acts by a positive power on residue); we do not choose a distinguished one.

See also headers of `Local.Basic` and `Local.Action` for scoped instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-! ### Restriction to qbar -/

/-! ### Associated local fields and Galois groups -/

variable (K L : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)

/-! ### Residue cardinality and degree -/

/-! ### Frobenius -/

/-- A geometric Frobenius for the local field (intended for number fields). -/
def IsGeoFrobAt (g : GQp p) : Prop :=
  g ∈ localGal K ι ∧ IsGeoFrob g (resCard K ι)

/-- A geometric Frobenius in the absolute Galois group of a number field. -/
def IsGeoFrobK (σ : GK K) : Prop :=
  ∃ g, IsGeoFrobAt K ι g ∧ resQ ι g = (σ : GQ)

/-! ### Place relation -/

/-! ### Topological Chebotarev interface -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_ScalarAction
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Artin.character_res
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar actions and kernels

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

/-- A specified element acts by a specified scalar. -/
def Acts (g : G) (c : k) : Prop := A.ρ g = c • 1

@[simp] theorem acts_one {g : G} : A.Acts g 1 ↔ g ∈ A.ρ.ker := by
  rw [Acts, one_smul]; rfl

@[simp] theorem acts_null (g : G) (c : k) : (null k G).Acts g c := by
  have := (null k G).dim_eq_zero_iff.mp dim_null
  exact Subsingleton.elim ..

@[simp] theorem ker_null : (null k G).ρ.ker = ⊤ := by
  ext g
  exact iff_of_true ((acts_one _).mp (acts_null g 1)) trivial

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Line
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lines and eigenspaces

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation Arith

variable {G : Type} [Group G] [TopologicalSpace G]

namespace Artin

variable (A : Artin qbar G) (χ : CFT.Char G)


/-- Space of vectors transforming by a character. -/
def weight : Submodule qbar A.V where
  carrier := {x | ∀ g, A.ρ g x = χ g • x}
  zero_mem' g := by rw [map_zero, smul_zero]
  add_mem' hx hy g := by rw [map_add, hx, hy, smul_add]
  smul_mem' c x hx g := by rw [map_smul, hx, smul_comm]

/-- Maps from a character pick out vectors of that weight. -/
def homWeight : χ.toArtin.Hom A ≃ₗ[qbar] A.weight χ where
  toFun f := ⟨f (1 : qbar), fun g => by rw [← f.map_rho, ← map_smul]; rfl⟩
  invFun x := ⟨LinearMap.toSpanSingleton qbar A.V x.val, fun g =>
    LinearMap.ext fun c => by
      change qbar at c
      change (χ g * c) • x.val = A.ρ g (c • x.val)
      rw [map_smul, x.prop g, smul_smul, mul_comm]⟩
  left_inv f := DFunLike.ext _ _ fun c => by
    change qbar at c
    change c • f (1 : qbar) = f c
    rw [← map_smul]
    exact congrArg f (mul_one c)
  right_inv x := Subtype.ext (one_smul qbar x.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


@[simp] theorem homWeight_apply (f : χ.toArtin.Hom A) :
    (A.homWeight χ f).val = f (1 : qbar) := rfl

end Artin

namespace Arith.CFT.Char

variable (χ ψ : CFT.Char G)

@[simp] theorem character_toArtin_inj :
    χ.toArtin.character = ψ.toArtin.character ↔ χ = ψ := by
  rw [toArtin_character, toArtin_character, DFunLike.coe_fn_eq]


end Arith.CFT.Char

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_CharPowers
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Powers of a character
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open scoped Classical

namespace Char

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable [CompactSpace G]

/-- Enumerate all powers. -/
def powers (χ : Char G) : Finset (Char G) :=
  (Finset.range (orderOf χ)).image (χ ^ ·)

end Char
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Hecke
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite order Hecke characters

Characters of the idele class group with open kernel (in particular finite order),
valued in our fixed algebraic closure `qbar`.
Euler values use uniformizers (not inverse), at ramified places set to zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

namespace Hecke

variable {K} (ψ : Hecke K)

instance instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar : MonoidHomClass (Hecke K) (Idele K) qbar where
  map_one ψ := map_one ψ.toChar
  map_mul ψ := map_mul ψ.toChar

/-- Value at minus one at an archimedean place. -/
def parity (v : InfinitePlace K) : qbar := ψ.component (.inf v) (-1)

open Place

end Hecke
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Dual
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Character duality helpers
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology NumberField

namespace Char

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Characters trivial on a subgroup. -/
def ann (U : Subgroup G) : Subgroup (Char G) where
  carrier := {χ | U ≤ χ.ker}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    rintro χ ψ (h : U ≤ χ.ker) (k : U ≤ ψ.ker) g hg
    rw [mem_ker, mul_apply, mem_ker _ |>.mp (h hg), mem_ker _ |>.mp (k hg), mul_one]
  inv_mem' := by
    rintro χ (h : U ≤ χ.ker) g hg
    rw [mem_ker, inv_apply, mem_ker _ |>.mp (h hg), inv_one]

lemma mem_ann {U : Subgroup G} {χ : Char G} : χ ∈ ann U ↔ U ≤ χ.ker := Iff.rfl

variable {U : Subgroup G} [U.Normal]

/-- Characters lifted from a discrete quotient. -/
def dualIncl (h : IsOpen (U : Set G)) (ψ : G ⧸ U →* (↥qbar)ˣ) : ann U :=
  let φ := (Units.coeHom _).comp (ψ.comp (QuotientGroup.mk' U))
  have hle : U ≤ φ.ker := fun g hg => by
    change ((ψ g : (↥qbar)ˣ) : qbar) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr hg, map_one, Units.val_one]
  ⟨⟨φ, Subgroup.isOpen_mono hle h⟩, hle⟩

/-- Character correspondence for a discrete quotient. -/
def dualEquiv (h : IsOpen (U : Set G)) : (G ⧸ U →* (↥qbar)ˣ) ≃* ann U where
  toFun := dualIncl h
  map_mul' _ _ := Subtype.ext (Char.ext fun _ => rfl)
  invFun χ := QuotientGroup.lift U χ.val.toUnits
    (by rw [ker_toUnits]; exact χ.prop)
  left_inv ψ := MonoidHom.ext fun g => by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ g
    exact Units.ext rfl
  right_inv _ := Subtype.ext (Char.ext fun _ => rfl)

open scoped IsMulCommutative

end Char

namespace Hecke

variable {K : Type*} [Field K] [NumberField K]

/-- Hecke characters trivial on a subgroup. -/
def ann (U : Subgroup (Idele K)) : Subgroup (Hecke K) :=
  (Char.ann U).comap toCharHom

variable {U : Subgroup (Idele K)}

def annEquiv (hd : Idele.diag.range ≤ U) : ann U ≃* Char.ann U where
  toFun ψ := ⟨ψ.val.toChar, ψ.prop⟩
  invFun χ := ⟨⟨χ.val, fun x => (Char.mem_ann.mp χ.prop) (hd ⟨x,rfl⟩)⟩, χ.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end Hecke

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Relative
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instFunLikeSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instMonoidHomClassSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toMonoidHom _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.coe_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.comp_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_toUnits _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ker_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.restrict_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.GalChar.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relative Galois groups

Group-centric wrappers for extensions of algebraic subfields of the
complex numbers. For `K ≤ L` and `(GKrel K L).Normal`, use
`GK K ⧸ GKrel K L` to reason about the relative group; to access
the natural action on the bigger field turn on `letI := incAlg h`
and use `galRelEquiv`.
-/

section
noncomputable section


namespace OAI.NumberTheory.Transcendence

open IntermediateField Topology

variable {K L M : IntermediateField ℚ ℂ}

/-- Absolute Galois group of the overfield as subgroup of the base
group (when `K ≤ L`). -/
abbrev GKrel (K L : IntermediateField ℚ ℂ) : Subgroup (GK K) :=
  (GK L).subgroupOf (GK K)

lemma mem_GKrel {g : GK K} : g ∈ GKrel K L ↔ (g : GQ) ∈ GK L := Iff.rfl

@[simp] lemma GKrel_self : GKrel K K = ⊤ := by ext; simp

/-- Relative form of `exists_GK_eq`. -/
lemma exists_GKrel_eq [NumberField K] (U : Subgroup (GK K)) (hU : IsOpen (U : Set (GK K))) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ GKrel K L = U := by
  obtain ⟨L, hL, h⟩ := exists_GK_eq (U.map (GK K).subtype)
    ((isOpen_GK K).isOpenMap_subtype_val _ hU)
  refine ⟨L, hL, (GK_le_iff _ _).mp ?_, ?_⟩
  · rw [h]; rintro _ ⟨g, -, rfl⟩; exact g.prop
  · rw [GKrel, h]
    exact Subgroup.comap_map_eq_self_of_injective (GK K).subtype_injective _

section Algebraic

variable [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L]

lemma alg_le_qbar : K ≤ qbar := by
  exact @le_algebraicClosure ℚ ℂ _ _ _ K ‹_›

/-- Inclusions of algebraic fields into our fixed closure. -/
abbrev inclAlg (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] : K →+* qbar :=
  inc alg_le_qbar

@[simp] lemma coe_inclAlg (x : K) : (inclAlg K x : ℂ) = x := rfl

lemma mem_GK_iff_alg {g : GQ} : g ∈ GK K ↔ ∀ x, g (inclAlg K x) = inclAlg K x := by
  rw [mem_GK]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x,hx⟩⟩

@[simp] lemma GK_apply_inclAlg (g : GK K) (x : K) :
    (g : GQ) (inclAlg K x) = inclAlg K x := mem_GK_iff_alg.mp g.prop x

omit [Algebra.IsAlgebraic ℚ K] in
lemma GK_le_iff_alg : GK K ≤ GK L ↔ L ≤ K :=
  ⟨fun h x hx =>
    (forall_GK_apply_eq_iff K (x := inclAlg L ⟨x,hx⟩)).mp
      fun _ hg => mem_GK_iff_alg.mp (h hg) _, fun h => GK_antitone h⟩

/-- Algebra structure on `qbar`. -/
abbrev qbAlg (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] : Algebra K qbar :=
  incAlg alg_le_qbar

attribute [local instance] qbAlg

local instance qbAlg_alg_r6edec8_1 : Algebra.IsAlgebraic K qbar :=
  Algebra.IsAlgebraic.tower_top (K := ℚ) _
local instance qbAlg_galois : IsGalois K qbar :=
  IsGalois.tower_top_of_isGalois ℚ _ _

lemma tower_qb (h : K ≤ L) :
    letI := incAlg h
    IsScalarTower K L qbar := tower_inc h alg_le_qbar

/-- Switch base algebra on the Galois group. -/
def GKEquiv (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] :
    GK K ≃* Gal(qbar/K) where
  toFun g :=
    { (g : GQ) with
      commutes' := GK_apply_inclAlg g }
  invFun g := ⟨g.restrictScalars ℚ, mem_GK_iff_alg.mpr g.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma GKEquiv_apply (g : GK K) (x : qbar) :
    GKEquiv K g x = (g : GQ) x := rfl

lemma normal_GKrel_iff (h : K ≤ L) :
    letI := incAlg h
    (GKrel K L).Normal ↔ IsGalois K L := by
  let := incAlg h
  let : IsScalarTower K L qbar := tower_qb h
  let f := IsScalarTower.toAlgHom K L qbar
  let e : L ≃ₐ[K] f.fieldRange := AlgEquiv.ofInjectiveField f
  have heq : GKrel K L = f.fieldRange.fixingSubgroup.comap (GKEquiv K).toMonoidHom := by
    ext g
    rw [Subgroup.mem_comap, mem_GKrel, mem_GK_iff_alg, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h _ ⟨x, hx⟩ => hx ▸ h x, fun h x => h _ ⟨x,rfl⟩⟩
  rw [heq, Subgroup.normal_comap_iff_of_surjective (GKEquiv K).surjective,
    InfiniteGalois.normal_iff_isGalois]
  exact e.transfer_galois.symm

variable (h : K ≤ L) [(GKrel K L).Normal]

lemma galoisRel : letI := incAlg h; IsGalois K L :=
  (normal_GKrel_iff h).mp inferInstance

/-- Restriction to the extension. -/
def restrictRel :
    letI := incAlg h
    GK K →* Gal(L/K) :=
  letI := incAlg h
  letI : IsScalarTower K L qbar := tower_qb h
  letI : IsGalois K L := galoisRel h
  (AlgEquiv.restrictNormalHom L).comp (GKEquiv K).toMonoidHom

lemma restrictRel_surjective : Function.Surjective (restrictRel h) := by
  let := incAlg h
  let : IsScalarTower K L qbar := tower_qb h
  let : IsGalois K L := galoisRel h
  exact (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) qbar).comp (GKEquiv K).surjective

@[simp] lemma inclAlg_restrictRel (g : GK K) (x : L) :
    inclAlg L (restrictRel h g x) = (g : GQ) (inclAlg L x) :=
  letI := incAlg h
  letI : IsScalarTower K L qbar := tower_qb h
  letI : IsGalois K L := galoisRel h
  AlgEquiv.restrictNormal_commutes (GKEquiv K g) L x

@[simp] lemma coe_restrictRel (g : GK K) (x : L) :
    (restrictRel h g x : ℂ) = ((g : GQ) (inclAlg L x) : ℂ) :=
  congrArg Subtype.val (inclAlg_restrictRel h g x)

@[simp] lemma ker_restrictRel : (restrictRel h).ker = GKrel K L := by
  let := incAlg h
  ext g
  rw [mem_GKrel, mem_GK_iff_alg, MonoidHom.mem_ker, AlgEquiv.ext_iff]
  simp_rw [← inclAlg_restrictRel h, (inclAlg L).injective.eq_iff]
  rfl

@[fun_prop] lemma continuous_restrictRel : Continuous (restrictRel h) := by
  let := incAlg h
  rw [continuous_krull_iff]
  intro x hx g
  have hx' : IsAlgebraic ℚ (inclAlg L x) := Algebra.IsAlgebraic.isAlgebraic _
  filter_upwards [(continuous_subtype_val.tendsto g).eventually
      (eventually_krull_apply_eq hx' (g : GQ))] with i hi
  apply (inclAlg L).injective
  rwa [inclAlg_restrictRel, inclAlg_restrictRel]

set_option synthInstance.maxHeartbeats 200000 in
/-- Identification of the quotient with the Galois group. -/
def galRelEquiv :
    letI := incAlg h
    GK K ⧸ GKrel K L ≃ₜ* Gal(L/K) := by
  letI := incAlg h
  have : IsGalois K L := galoisRel h
  let f := QuotientGroup.lift (GKrel K L) (restrictRel h) (ker_restrictRel h).ge
  have hb : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_one]
      rintro x hx
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
      apply (QuotientGroup.eq_one_iff _).mpr
      rw [← ker_restrictRel h]
      exact hx
    · intro g
      obtain ⟨x,rfl⟩ := restrictRel_surjective h g
      exact ⟨x,rfl⟩
  let e := MulEquiv.ofBijective f hb
  have he : Continuous e.toEquiv :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_restrictRel h)
  letI : Algebra.IsIntegral K L := ⟨IsGalois.integral K⟩
  letI : T2Space Gal(L/K) := krullTopology_t2
  exact ⟨e, he, he.homeoOfEquivCompactToT2.symm.continuous⟩

@[simp] lemma galRelEquiv_mk (g : GK K) : galRelEquiv h g = restrictRel h g := rfl

end Algebraic

lemma GKrel_antitone : Antitone (GKrel K) :=
  fun _ _ h => Subgroup.subgroupOf_mono _ (GK_antitone h)

lemma GKrel_le_iff [Algebra.IsAlgebraic ℚ M] (h : K ≤ L) :
    GKrel K L ≤ GKrel K M ↔ M ≤ L :=
  ⟨fun h' => GK_le_iff_alg.mp fun g hg =>
    @h' (⟨g, GK_antitone h hg⟩ : GK K) hg,
    fun h => GKrel_antitone h⟩

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Field
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpInertia _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The field cut out by a character
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

namespace Char


variable {K L : IntermediateField ℚ ℂ} [NumberField K] (χ : Char (GK K))

/-- The fixed field of the kernel of `χ`. -/
def H : IntermediateField ℚ ℂ :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose

instance instNumberFieldSubtypeComplexMemIntermediateFieldRatH : NumberField χ.H :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.left

lemma le_H : K ≤ χ.H :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.right.left

lemma GKrel_H : GKrel K χ.H = χ.ker :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.right.right

instance instAlgebraSubtypeComplexMemIntermediateFieldRatH : Algebra K χ.H := incAlg χ.le_H

instance instNormalSubtypeGQMemSubgroupGKGKrelH : (GKrel K χ.H).Normal := by
  rw [χ.GKrel_H]
  infer_instance

instance instIsGaloisSubtypeComplexMemIntermediateFieldRatH : IsGalois K χ.H := galoisRel χ.le_H

lemma H_le_iff (h : K ≤ L) : χ.H ≤ L ↔ GKrel K L ≤ χ.ker := by
  rw [← χ.GKrel_H, GKrel_le_iff h]

section

variable [Algebra.IsAlgebraic ℚ L] [(GKrel K L).Normal] (h : K ≤ L) (h' : χ.H ≤ L)

/-- Character on the relative Galois group of a Galois extension containing `χ.H`. -/
def onRel : letI := incAlg h; Gal(L/K) →* qbar :=
  letI := incAlg h
  (QuotientGroup.lift (GKrel K L) χ.toMonoidHom ((χ.H_le_iff h).mp h')).comp
    (galRelEquiv h).symm.toMulEquiv.toMonoidHom

@[simp] lemma onRel_restrictRel (g : GK K) : χ.onRel h h' (restrictRel h g) = χ g := by
  let := incAlg h
  change QuotientGroup.lift _ _ ((χ.H_le_iff h).mp h') ((galRelEquiv h).symm _) = _
  rw [← galRelEquiv_mk h, ContinuousMulEquiv.symm_apply_apply]
  rfl

end

/-- `χ` realized on the Galois group of `χ.H`. -/
def onH : Gal(χ.H/K) →* qbar :=
  χ.onRel χ.le_H le_rfl

@[simp] lemma onH_restrictRel (g : GK K) :
    χ.onH (restrictRel χ.le_H g) = χ g :=
  χ.onRel_restrictRel ..

end Char
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_GalLocal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite places and Galois characters
Shared definitions with Gross. Frobenius existence and independence results elsewhere.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith.CFT.Char

open Classical
open scoped Local

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K) (v : FinPlace K)

/-- Unramified at v. -/
def IsUnramified : Prop :=
  inertiaGroup v ≤ χ.ker

/-- Value on arithmetic Frobenius if unramified, else zero. -/
def atPrime : qbar :=
  if χ.IsUnramified v then χ (arithFrob v) else 0

@[simp] theorem atPrime_ne_zero_iff : χ.atPrime v ≠ 0 ↔ χ.IsUnramified v := by
  simp [atPrime]

end Arith.CFT.Char

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Spec
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.character_toArtin_inj _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onH_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.onRel_restrictRel _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Artin.character_res _root_.OAI.NumberTheory.Transcendence.Artin.homWeight_apply _root_.OAI.NumberTheory.Transcendence.GKEquiv_apply _root_.OAI.NumberTheory.Transcendence.GK_apply_inclAlg _root_.OAI.NumberTheory.Transcendence.GKrel_self _root_.OAI.NumberTheory.Transcendence.coe_inclAlg _root_.OAI.NumberTheory.Transcendence.coe_restrictRel _root_.OAI.NumberTheory.Transcendence.galRelEquiv_mk _root_.OAI.NumberTheory.Transcendence.inclAlg_restrictRel _root_.OAI.NumberTheory.Transcendence.ker_restrictRel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Class field theory: character correspondence

`Match χ ψ` means values of a continuous Galois character χ on arithmetic
Frobenii agree with values of a finite order Hecke character ψ on
uniformizers away from some finite set of primes.

`Reciprocity` is the assembly node that every χ has a match; uniqueness
(both sides); and local compatibility. `Existence` is that every ψ has a
match. We bundle the main interface into class `Full`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Local Place

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- The graph of the character correspondence. -/
def Match (χ : GalChar K) (ψ : Hecke K) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : GK K), IsGeoFrobK K ι g⁻¹ →
    ∀ x, (finPlace K ι).ord x = 1 → χ g = ψ.component (fin (finPlace K ι)) x

/-- Local compatibilities at a finite place. See `Match.localInfo`. -/
structure LocalInfo (χ : GalChar K) (ψ : Hecke K) {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Qpbar p) : Prop where
  /-- Value set on Frobenius lifts = value set on uniformizers. -/
  frobenius :
    χ '' {g | IsGeoFrobK K ι g⁻¹} =
    ψ.component (fin (finPlace K ι)) '' {x | (finPlace K ι).ord x = 1}
  /-- Value set on inertia = value set on units. -/
  ramification :
    (fun g : localGal K ι => χ (resK K ι g)) '' {g | (g : GQp p) ∈ inertia p} =
    ψ.component (fin (finPlace K ι)) '' ((fin (finPlace K ι)).subgroup : Set _)
  /-- Full local image. -/
  decomposition :
    Set.range (fun g : localGal K ι => χ (resK K ι g)) =
    Set.range (ψ.component (fin (finPlace K ι)))

/-- Collection of reciprocity properties at a number field. -/
structure ReciprocityAt (K : IntermediateField ℚ ℂ) [NumberField K] : Prop where
  unique_left {χ χ' ψ} : Match (K := K) χ ψ → Match χ' ψ → χ = χ'
  unique_right {χ ψ ψ'} : Match (K := K) χ ψ → Match χ ψ' → ψ = ψ'
  exists_match (χ : GalChar K) : ∃ ψ, Match χ ψ
  fin_loc {χ ψ} : Match (K := K) χ ψ →
    ∀ {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p), LocalInfo χ ψ ι
  arch_loc {χ ψ} : Match (K := K) χ ψ → ∀ g (h : archConj g ∈ GK K),
    ψ.parity (.mk (archEmb K g)) = χ ⟨_, h⟩

class Reciprocity : Prop where
  atField (K : IntermediateField ℚ ℂ) [NumberField K] : ReciprocityAt K

class Existence : Prop where
  exists_match {K : IntermediateField ℚ ℂ} [NumberField K] (ψ : Hecke K) : ∃ χ, Match χ ψ

class Full : Prop extends Reciprocity, Existence

namespace Match

variable {χ χ' : GalChar K} {ψ ψ' : Hecke K}

lemma one : Match (K := K) 1 1 := by simp [Match]

lemma mul (h : Match χ ψ) (h' : Match χ' ψ') : Match (χ * χ') (ψ * ψ') := by
  filter_upwards [h, h'] with p h h' ι g hg x hx
  simp [h ι g hg x hx, h' ι g hg x hx]

variable [Reciprocity]

lemma unique_left (h : Match χ ψ) (h' : Match χ' ψ) : χ = χ' :=
  (Reciprocity.atField K).unique_left h h'

lemma unique_right (h : Match χ ψ) (h' : Match χ ψ') : ψ = ψ' :=
  (Reciprocity.atField K).unique_right h h'

end Match

/-- Corresponding Hecke character (chooses a match when available). -/
def GalChar.hecke (χ : GalChar K) : Hecke K :=
  open Classical in if h : ∃ ψ, Match χ ψ then h.choose else 1

/-- Corresponding Galois character (chooses a match when available). -/
def Hecke.galois (ψ : Hecke K) : GalChar K :=
  open Classical in if h : ∃ χ, Match χ ψ then h.choose else 1

lemma GalChar.match_hecke [Reciprocity] (χ : GalChar K) : Match χ χ.hecke := by
  have h := (Reciprocity.atField K).exists_match χ
  rw [GalChar.hecke, dite_eq_left h]; exact h.choose_spec

lemma Hecke.match_galois [Existence] (ψ : Hecke K) : Match ψ.galois ψ := by
  have h := Existence.exists_match ψ
  rw [Hecke.galois, dite_eq_left h]; exact h.choose_spec

variable [Reciprocity] (χ : GalChar K) (ψ : Hecke K)

lemma match_iff : Match χ ψ ↔ χ.hecke = ψ :=
  ⟨fun h => χ.match_hecke.unique_right h, fun h => h ▸ χ.match_hecke⟩

/-- Pull back finite-order characters along the Artin symbol. -/
def heckeHom : GalChar K →* Hecke K where
  toFun := GalChar.hecke
  map_one' := (match_iff _ _).mp Match.one
  map_mul' χ χ' := (match_iff _ _).mp (χ.match_hecke.mul χ'.match_hecke)

@[simp] lemma heckeHom_apply : heckeHom χ = χ.hecke := rfl

variable [Existence]

lemma match_iff' : Match χ ψ ↔ ψ.galois = χ :=
  ⟨fun h => ψ.match_galois.unique_left h, fun h => h ▸ ψ.match_galois⟩

lemma GalChar.galois_hecke : χ.hecke.galois = χ := (match_iff' ..).mp χ.match_hecke

lemma Hecke.hecke_galois : ψ.galois.hecke = ψ := (match_iff ..).mp ψ.match_galois

/-- The class field theory correspondence. -/
def heckeEquiv : GalChar K ≃* Hecke K where
  __ := heckeHom
  invFun := Hecke.galois
  left_inv x := GalChar.galois_hecke x
  right_inv x := Hecke.hecke_galois x

@[simp] lemma heckeEquiv_apply : heckeEquiv χ = χ.hecke := rfl
@[simp] lemma heckeEquiv_symm_apply : heckeEquiv.symm ψ = ψ.galois := rfl

end OAI.NumberTheory.Transcendence.Arith.CFT

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open NumberField Place

/-- Assembly input: cyclotomic Hecke characters. -/
class CycloAux : Prop where
  exists_cyclo (K : IntermediateField ℚ ℂ) [NumberField K] (m : ℕ) [NeZero m]
    (φ : (ZMod m)ˣ →* qbar) :
    ∃ ψ : Hecke K,
      (∀ v : FinPlace K, ¬ v.resPrime.val ∣ m → ∀ x, v.ord x = 1 →
        ∀ z : (ZMod m)ˣ, z.val = v.asIdeal.absNorm → ψ.component (fin v) x = φ z) ∧
      (∀ v : InfinitePlace K, v.IsReal → ψ.parity v = φ (-1))

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Kummer
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Kummer tests

The characters of GK furnished by nth roots, assuming μ_n is already
in K. We give the elementary unramifiedness test (also stated for
individual roots, not assuming that containment). From reciprocity,
nth powers are detected by their images at finite places, since the
associated Kummer character otherwise matches the trivial Hecke character.

Then we prove an enlargement lemma: finite sets of primes S can be
chosen so the S-units mod n embed in the S-local multiplicative groups
mod n. Here S denotes rational primes and we use all places above.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Kummer

open Local Place Filter Topology


variable {K : IntermediateField ℚ ℂ} [NumberField K] {p n : ℕ}
  [Fact p.Prime] (ι : qbar →+* Qpbar p)

/-! ## Local inertia -/

/-! ## Kummer symbol -/

variable [NeZero n]

def root (n : ℕ) [NeZero n] (t : Kˣ) : qbar :=
  (IsAlgClosed.exists_pow_nat_eq (inclQbar K t) (Nat.pos_of_neZero n)).choose

lemma root_pow (t : Kˣ) : root n t ^ n = inclQbar K t :=
  (IsAlgClosed.exists_pow_nat_eq (inclQbar K t) (Nat.pos_of_neZero n)).choose_spec

variable {ζ : K} (hζ : IsPrimitiveRoot ζ n)

lemma root_ne (t : Kˣ) : root n t ≠ 0 := by
  intro h
  exact ((map_ne_zero (inclQbar K)).mpr t.ne_zero) (by rw [← root_pow (n := n), h, zero_pow (NeZero.ne n)])

def value (n : ℕ) [NeZero n] (t : Kˣ) (g : GK K) : qbar :=
  g.val (root n t) / root n t

include hζ in
lemma value_eq {t : Kˣ} (g : GK K) {x : qbar} (hx : x^n = inclQbar K t) :
    value n t g = g.val x / x :=
  (ratio_eq (hζ.map_of_injective (inclQbar K).injective)
    g.val.toRingEquiv.toRingHom (apply_inclQbar K g ζ)
    (root_ne t) (hx.trans (root_pow t).symm)).symm

/-! ## S-unit detection -/

open Idele

end OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Standard
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Standard test tensors and gamma factors

See also `Shared.Wave` for the wave computations.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace CFT.Hecke
open Thesis Place Infinity

variable (ψ : Hecke K)

/-- 0 or 1 at each infinite place. -/
def parityBit (w : InfinitePlace K) : ℕ :=
  if ψ.parity w = 1 then 0 else 1

/-- Gamma factor, with constant from our complex multiplicative measure. -/
def gammaFactor (w : InfinitePlace K) (s : ℂ) : ℂ :=
  if w.IsReal then Complex.Gammaℝ (s + ψ.parityBit w)
  else Real.pi * Complex.Gammaℂ s

/-- Reciprocal archimedean factor. -/
def invArch (s : ℂ) : ℂ :=
  ∏ w, (ψ.gammaFactor w s)⁻¹

end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
end
end
end


