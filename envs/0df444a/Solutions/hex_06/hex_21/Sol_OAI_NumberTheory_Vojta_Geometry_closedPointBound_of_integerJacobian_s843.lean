-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Geometry.closedPointBound_of_integerJacobian_s843
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T00:06:49.007923+00:00
-- url     : https://prove2.me/submissions/54e556e2-b8b6-4df0-b251-6b08485f2f38

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.WithBotTop
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_df.hex_9e.Def_OAIQ843VT019
import Theorems.hex_43.hex_7c.Thm_OAI_NumberTheory_Vojta_Geometry_ArithmeticJacobian_Bridge_closedPointBound_of_jacobian_s843
import Theorems.hex_08.hex_25.Thm_OAI_NumberTheory_Vojta_Geometry_tensorBound_s843

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of adèlic embeddings and mean

* `light` calculus: the class of place costs dominated by summable functions of
  the place downstairs.
* `light.hasSum`: the global mean is the sum of local means on that class.
* `mean_mono`: monotonicity on that class.
* `mean_arch` and more generally mean of costs supported at one rational place.
* `mean_comap`: mean of a restriction from a number field.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

variable {K L : Type*} [Field K] [Field L]

/-! ## Domination -/

section

variable {ι : Type*} {f g : Emb K → ℝ}

lemma light.comp_base {g : Option Nat.Primes → ℝ} (hg : Summable g) :
    light (fun v : Emb K ↦ g v.base) :=
  ⟨_, hg.abs, fun _ ↦ le_rfl⟩

lemma light_zero : light (fun _ : Emb K ↦ (0 : ℝ)) := light.comp_base summable_zero

lemma light_sum {s : Finset ι} {f : ι → Emb K → ℝ} (h : ∀ i ∈ s, light (f i)) :
    light (fun v ↦ ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact light_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi)))

end

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

variable {f g : Emb K → ℝ}

/-! Linearity lemmas in lambda style -/

lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → Emb K → ℝ) :
    mean K (fun v ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, mean K (f i) := by
  simp only [← map_sum, ← Finset.sum_apply]

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Place_Value
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]

instance instSubsingletonPPlaceRat : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Place_Product
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/

section
noncomputable section


open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open Function

namespace Place

lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (ite_eq_right (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh

lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)

lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (ite_eq_right h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl

lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one

@[simp] lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos

@[simp] lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight]

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Place_Budget
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height budgets and denominators in number fields

* `Place.logHeight_eq`: rewrite Mathlib's logarithmic height per degree as
  a sum with the absolute weights.
* `Place.exists_denominator'`: simultaneous archimedean and denominator
  bounds for a tuple.
-/

section
noncomputable section


open NumberField Function Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

lemma dvd_finprod {M : Type*} [CommMonoid M] {f : ι → M}
    (hf : HasFiniteMulSupport f) (i : ι) : f i ∣ ∏ᶠ j, f j := by
  by_cases hi : f i = 1
  · rw [hi]; exact one_dvd _
  rw [finprod_eq_prod f hf]
  exact Finset.dvd_prod_of_mem f (hf.mem_toFinset.mpr hi)

namespace FinPlace

variable (w : FinPlace K)

lemma exists_nat_pow {x : K} (hx : 1 ≤ w.abv x) : ∃ n : ℕ, w.abv x = w.step ^ n := by
  have hx0 : x ≠ 0 := w.abv.pos_iff.mp (zero_lt_one.trans_le hx)
  rw [w.abv_eq_step hx0] at hx ⊢
  have hn := (one_le_zpow_iff_right₀ w.one_lt_step).mp hx
  exact ⟨_, by rw [← zpow_natCast, Int.toNat_of_nonneg hn]⟩

lemma exists_nat_denom {r : ℝ} (hr : 1 ≤ r) (hx : ∃ x, w.abv x = r) :
    ∃ d : ℕ, (d:ℝ) = r ^ w.deg ∧ w.abv d * r ≤ 1 := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨n, hn⟩ := w.exists_nat_pow hr
  have hd : w.abv x ^ w.deg = ((w.resPrime.val : ℝ) ^ w.f) ^ n := by
    rw [hn, ←pow_mul, Nat.mul_comm, pow_mul, step_pow_deg, absNorm_eq, Nat.cast_pow]
  refine ⟨(w.resPrime.val ^ w.f) ^ n, by rw [hd, Nat.cast_pow, Nat.cast_pow], ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, abv_resPrime,
    inv_pow, inv_pow, ← hd]
  rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _), mul_one]
  exact le_self_pow₀ hr w.deg_pos.ne'

lemma exists_nat_denom_all {R : FinPlace K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ w, 1 ≤ R w)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R w) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) = ∏ᶠ w, R w ^ w.deg ∧
      ∀ w : FinPlace K, w.abv D * R w ≤ 1 := by
  choose d hd hd' using fun w => exists_nat_denom w (hR w) (hx w)
  have hdF : HasFiniteMulSupport d := by
    refine hf.subset ?_
    intro w hw (he : R w = 1)
    exact hw (by simpa [he] using hd w)
  have e : ((∏ᶠ w, d w):ℕ) = (∏ᶠ w, R w ^ w.deg : ℝ) := by
    rw [Nat.cast_finprod']
    exact finprod_congr hd
  refine ⟨_, ?_, e, fun w => ?_⟩
  · have h : 1 ≤ ∏ᶠ w, R w ^ w.deg :=
      one_le_finprod (fun w => one_le_pow₀ (hR w))
    exact_mod_cast e.symm ▸ zero_lt_one.trans_le h
  · obtain ⟨n, hn⟩ := dvd_finprod hdF w
    rw [hn, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) (hd' w)).trans
      (w.isNonarchimedean.apply_natCast_le_one)

end FinPlace

namespace Place

lemma exists_nat_denom {R : Place K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ v, 1 ≤ R v)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R (fin w)) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * R (inf z) ≤ ∏ᶠ v, R v ^ v.deg) ∧
      ∀ w : FinPlace K, w.abv D * R (fin w) ≤ 1 := by
  obtain ⟨D,hD,e,h⟩ := FinPlace.exists_nat_denom_all
    (hf.comp_of_injective fin_injective) (fun w => hR (fin w)) hx
  refine ⟨D, hD, fun z => ?_, h⟩
  have hfp : HasFiniteMulSupport fun v => R v ^ v.deg :=
    hf.subset fun v hv (he : R v = 1) => hv (by simp [he])
  change _ = ∏ᶠ w, R (fin w) ^ (fin w).deg at e
  rw [finprod_split hfp, ← e, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  exact (le_self_pow₀ (hR _) (inf z).deg_pos.ne').trans
    (le_mul_of_one_le_right ((one_le_pow₀ (hR _)).trans' zero_le_one)
      (Finset.one_le_prod fun _ _ => one_le_pow₀ (hR _)))

variable (v : Place K) {x : ι → K}

lemma log_abvMax_le_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    Real.log (v.abvMax x) ≤ Height.logHeight x := by
  rw [logHeight_eq_finsum hx]
  have h' (w : Place K) := Real.log_nonneg (h w)
  refine le_trans ?_ (single_le_finsum v
    ((hasFiniteSupport_log_abvMax hx).mul_right fun w => (w.deg : ℝ))
    (fun w => mul_nonneg (by positivity) (h' w)))
  exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)

lemma abvMax_le_exp_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    v.abvMax x ≤ Real.exp (Height.logHeight x) :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
    (v.log_abvMax_le_logHeight hx h)

lemma exp_logHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Real.exp (Height.logHeight x) = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  rw [Height.logHeight, mulHeight_eq hx hx0, Real.exp_log]
  rw [finprod_eq_prod _ (hasFiniteMulSupport_abvMax_pow hx hx0)]
  exact Finset.prod_pos fun v _ => pow_pos (v.abvMax_pos hx hx0) _

lemma exists_denominator' [Nonempty ι] (hx : (Set.range x).Finite)
    (h : ∀ v : Place K, 1 ≤ v.abvMax x) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * (inf z).abvMax x ≤ Real.exp (Height.logHeight x)) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply not_le_of_gt (zero_lt_one (α := ℝ))
    simpa using h (inf (Classical.ofNonempty : InfinitePlace K))
  obtain ⟨D,hD,h₁,h₂⟩ := exists_nat_denom (hasFiniteMulSupport_abvMax hx hx0) h (by
    intro w
    obtain ⟨i,hi⟩ := (fin w).exists_eq_abvMax hx
    exact ⟨_,hi⟩)
  rw [exp_logHeight_eq hx hx0]
  refine ⟨D, hD, h₁, fun i => ?_⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left ((fin w).le_abvMax hx i) (w.abv.nonneg _)).trans (h₂ w)

omit [Field K] [NumberField K] in
lemma finite_range_elim (hx : (Set.range x).Finite) (a : K) :
    (Set.range fun o => Option.elim o a x).Finite := by
  apply (hx.insert a).subset
  rintro _ ⟨(_|i),rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩

lemma one_le_abvMax_elim (hx : (Set.range x).Finite) :
    1 ≤ v.abvMax fun o => Option.elim o 1 x := by
  simpa using v.le_abvMax (finite_range_elim hx 1) none

lemma abv_le_exp_logHeight (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
  (v.le_abvMax (finite_range_elim hx 1) (some i)).trans
    (v.abvMax_le_exp_logHeight (finite_range_elim hx 1) (fun w => w.one_le_abvMax_elim hx))

lemma exists_denominator (x : ι → K) (hx : (Set.range x).Finite) :
    ∃ D : ℕ, 0 < D ∧
      (D:ℝ) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  obtain ⟨D,hD,h₁,h₂⟩ := exists_denominator' (finite_range_elim hx 1)
    (fun v => v.one_le_abvMax_elim hx)
  refine ⟨D, hD, ?_, fun i => h₂ (some i)⟩
  exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (one_le_abvMax_elim _ hx)).trans
    (h₁ Classical.ofNonempty)

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.frameCost_self _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Basic gauge calculus
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}

/-! ## Archimedean losses -/

lemma arch_eq {v : P} (h : IsArch v) (c : ℝ) : arch v c = c := ite_eq_left h

lemma arch_eq_zero {v : P} (h : ¬IsArch v) (c : ℝ) : arch v c = 0 := ite_eq_right h

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

section

variable [Laws P] {f g : P → ℝ}

lemma light_zero : Light (fun _ : P => 0) := by
  simpa using (light_arch (P := P) 0)

lemma Light.mono (hg : Light g) (h : ∀ v, |f v| ≤ |g v|) : Light f :=
  Laws.light_of_le hg h

lemma Light.add (hf : Light f) (hg : Light g) : Light fun v => f v + g v :=
  Laws.light_add hf hg

lemma Light.const_mul (c : ℝ) (hf : Light f) : Light fun v => c * f v :=
  Laws.light_mul c hf

lemma Light.abs (hf : Light f) : Light fun v => |f v| :=
  hf.mono (fun _ => (abs_abs _).le)

lemma Light.neg (hf : Light f) : Light fun v => - f v :=
  hf.mono (fun _ => (abs_neg _).le)

lemma Light.sub (hf : Light f) (hg : Light g) : Light fun v => f v - g v := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma light_squeeze {h : P → ℝ} (hf : Light f) (hg : Light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : Light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  rw [abs_of_nonneg (by positivity : 0 ≤ |f v| + |g v|), abs_le]
  exact ⟨le_trans (by linear_combination abs_nonneg (g v) + neg_le_abs (f v)) (hl v),
    (hr v).trans (by linear_combination abs_nonneg (f v) + le_abs_self (g v))⟩

lemma mean_zero : mean (fun _ : P => 0) = 0 := by simpa using (mean_arch (P := P) 0)

end

theorem Light.hasMean {f : P → ℝ} (hf : Light f) : HasMean f (mean f) := ⟨hf, rfl⟩

section

variable [Laws P] {f g : P → ℝ} {a b : ℝ}

theorem HasMean.le (hf : HasMean f a) (hg : HasMean g b)
    (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact mean_mono hf.light hg.light h

theorem hasMean_log (x : K) : HasMean (fun v : P => log (abv v x)) 0 :=
  ⟨light_log _, product_formula _⟩

theorem hasMean_zero : HasMean (fun _ : P => 0) 0 := ⟨light_zero, mean_zero⟩

theorem HasMean.add (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, by rw [mean_add hf.light hg.light, hf.eq, hg.eq]⟩

theorem HasMean.const_mul (c : ℝ) (hf : HasMean f a) :
    HasMean (fun v => c * f v) (c * a) :=
  ⟨hf.light.const_mul c, by rw [mean_mul c hf.light, hf.eq]⟩

theorem hasMean_sum {s : Finset ι} {f : ι → P → ℝ} {m : ι → ℝ}
    (h : ∀ i ∈ s, HasMean (f i) (m i)) :
    HasMean (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasMean_zero (P := P))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))

end

/-! ## Local seminorms -/

/-! ## Local gauges -/

/-! ## Global gauges -/

/-! ## Sup and test gauges -/

/-! ## Estimates via a basis -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Gauge_NF
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges over number fields

* `Place K` as a Gauge system.
* Interface (`MinkowskiLaws`) for adelic minima and counts.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

universe u v

variable {K : Type u} [Field K] [NumberField K]

theorem mean_place (f : Place K → ℝ) :
    mean f = ∑ᶠ w, w.weight * f w := rfl

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Gauge_NFLaws
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges and determinants over number fields: basics

* Height comparisons (also general systems).
* `Laws` for `Place K`.
* Gauges good off a finite set.
* Computing determinant norms via tests in the completion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-! ## The mean -/

open Filter

variable [NumberField K]

theorem light_iff_eventually {f : Place K → ℝ} :
    Light f ↔ ∀ᶠ v in cofinite, f v = 0 := Iff.rfl

theorem Light.hasFiniteSupport {f : Place K → ℝ} (hf : Light f) :
    Function.HasFiniteSupport f := hf

theorem Light.hasSum {f : Place K → ℝ} (hf : Light f) :
    HasSum (fun v => v.weight * f v) (mean f) :=
  hasSum_finsum (hf.hasFiniteSupport.mul_right _)

instance instLawsPlace : Laws (Place K) where
  light_arch c := Place.finite_isInf.subset fun v hv =>
    of_not_not fun h => hv (arch_eq_zero h c)
  light_log x := Place.hasFiniteSupport_log x
  light_of_le {f g} hg h := light_iff_eventually.mpr
    ((light_iff_eventually.mp hg).mono fun v hv =>
      abs_nonpos_iff.mp ((h v).trans_eq (by rw [hv, abs_zero])))
  light_add hf hg := hf.hasFiniteSupport.add hg.hasFiniteSupport
  light_mul c {_} hf := hf.hasFiniteSupport.mul_right (fun _ => c)
  mean_arch c := by
    rw [mean_place]
    refine Eq.trans ?_ ((congrArg (· * c) (Place.sum_weight_base K none)).trans (one_mul _))
    rw [finsum_mul]
    apply finsum_congr
    intro v
    by_cases h : v.base = none
    · rw [ite_eq_left h, arch_eq h]
    · rw [ite_eq_right h, arch_eq_zero h, mul_zero, zero_mul]
  product_formula := Place.product_formula
  mean_mono hf hg h := hasSum_le
    (fun v => mul_le_mul_of_nonneg_left (h v) v.weight_pos.le) hf.hasSum hg.hasSum
  mean_add hf hg := by
    simp only [mean_place, mul_add]
    exact finsum_add_distrib (hf.hasFiniteSupport.mul_right _) (hg.hasFiniteSupport.mul_right _)
  mean_mul c {_} _ := by
    rw [mean_place, mean_place, mul_finsum]
    exact finsum_congr fun _ => mul_left_comm ..

theorem Light.eventually {f : Place K → ℝ} (hf : Light f) :
    ∀ᶠ v in cofinite, f v = 0 := hf

/-! ## The `Good` predicate via agreement at almost all places -/

/-! ## Tests in the completion -/

/-! ## Existence of rounding budgets -/

universe u

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_HeightBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local absolute values and the absolute logarithmic height -/

section

namespace OAI.NumberTheory.ABC

open NumberField Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K ι : Type*} [Field K] [NumberField K]

private lemma abvMax_pair (v : Place K) (x : Fin 2 → K) :
    v.abvMax x = max (v.abv (x 0)) (v.abv (x 1)) := by
  -- as in Mathlib.NumberTheory.Height.Basic (max_eq_iSup, M. Stoll)
  apply eq_of_forall_ge_iff
  simp [Place.abvMax, ciSup_le_iff, Fin.forall_fin_two]

lemma hasMean_projectiveHeight {x : ι → K} (hx : (Set.range x).Finite) :
    HasMean (fun v : Place K => log (v.abvMax x)) (projectiveHeight x) := by
  rw [projectiveHeight_eq hx, Place.logHeight_eq _ hx]
  exact ⟨Place.hasFiniteSupport_log_abvMax hx, rfl⟩

lemma projectiveHeight_pair (a b : K) :
    projectiveHeight ![a, b] = height (a / b) := by
  rw [projectiveHeight_eq (Set.finite_range _), height_eq, Height.logHeight₁_div_eq_logHeight]

lemma hasMean_height_div (a b : K) :
    HasMean (fun v : Place K => log (max (v.abv a) (v.abv b))) (height (a / b)) := by
  have h := hasMean_projectiveHeight (Set.finite_range ![a, b])
  simp only [abvMax_pair, projectiveHeight_pair] at h
  exact h

lemma abv_le_height (v : Place K) (x : K) :
    v.abv x ≤ exp (Module.finrank ℚ K * height x) := by
  have hf := Set.finite_range (fun _ : Unit => x)
  have hpos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  rw [height, affineHeight_eq hf, mul_div_cancel₀ _ hpos.ne']
  exact Place.abv_le_exp_logHeight v hf ()

end OAI.NumberTheory.ABC
end
end

section
-- module Solutions.OAIQ843VT.GeneralLinear_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal, permutation and inverse-transpose matrices -/

section
noncomputable section
open Matrix

namespace OAI.LinearAlgebra.GeneralLinear

namespace Gn

variable {m n : ℕ} {R S : Type} [CommRing R] [CommRing S]

lemma val_perm (w : Equiv.Perm (Fin n)) :
    (perm R w).val = (w⁻¹).permMatrix R := rfl

lemma perm_apply (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    perm R w i j = if i = w j then 1 else 0 := by
  simp [val_perm, Equiv.symm_apply_eq]

variable (f : R →+* S)

theorem map_perm (w : Equiv.Perm (Fin n)) :
    map f (perm R w) = perm S w := by
  ext i j
  simp [perm_apply, apply_ite f]

end Gn
end OAI.LinearAlgebra.GeneralLinear
end
end
end

section
-- module Solutions.OAIQ843VT.GeneralLinear_Unitriangular
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unipotent subgroups from root patterns (strict partial orders) -/

section
noncomputable section

open Matrix

namespace OAI.LinearAlgebra.GeneralLinear

namespace Pattern

variable {m n : ℕ} (r : Pattern n)

variable {R : Type} [CommRing R]

namespace Fits

variable {r} {A B : Mat n n R}

lemma diag (ha : r.Fits A) (i) : A i i = 1 := by rw [ha (r.irrefl i), one_apply_eq]

lemma det (ha : r.Fits A) : A.det = 1 := by
  have h : BlockTriangular A r.rank := by
    intro i j hij
    rw [ha (fun l => lt_asymm hij (r.rank_lt l))]
    exact one_apply_ne (ne_of_apply_ne _ hij.ne')
  rw [h.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : A.toSquareBlock r.rank a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change r.rank i = a at hi; change r.rank j = a at hj
    rw [one_apply]
    change A i j = _
    rw [ha (fun l => (r.rank_lt l).ne (hi.trans hj.symm))]
    simp [one_apply]
  rw [this, det_one]

end Fits

lemma mem_grp (g : Gn n R) : g ∈ r.grp R ↔ r.Fits g.val := .rfl

end Pattern

namespace Gn
variable {m n : ℕ} {R : Type} [CommRing R]

lemma mem_N (g : Gn n R) :
    g ∈ N n R ↔ ∀ ⦃i j⦄, j ≤ i → g i j = (1 : Mat n n R) i j := by
  simp [N, Pattern.mem_grp, Pattern.Fits]

@[simp] lemma tinv_perm (w : Equiv.Perm (Fin n)) :
    tinv (perm R w) = perm R w := by
  apply Units.ext; ext
  rw [val_tinv, ← map_inv, transpose_apply, perm_apply, perm_apply]
  simp [Equiv.eq_symm_apply, eq_comm]

end Gn
end OAI.LinearAlgebra.GeneralLinear
end
end
end

section
-- module Solutions.OAIQ843VT.GeneralLinear_Bruhat
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gaussian elimination and Bruhat decomposition

A single pivoting lemma underlies Bruhat, Cartan and Iwasawa (finite place).
For a pair of row/column operation groups with suitable pivot criterion,
reduce any rectangular matrix to a weighted partial permutation matrix.
-/

section
noncomputable section
set_option autoImplicit false

open Matrix

namespace OAI.LinearAlgebra.GeneralLinear.Elimination
variable {F : Type} [Field F] {m n : ℕ}

lemma val_left (A : Mat m n F) (i j) :
    (left A i j).val = 1 - op i (fun r => A r j / A i j) := rfl

lemma val_left_inv (A : Mat m n F) (i j) :
    ((left A i j)⁻¹).val = 1 + op i (fun r => A r j / A i j) := rfl

lemma val_right (A : Mat m n F) (i j) :
    (right A i j).val = 1 - (op j fun c => A i c / A i j)ᵀ := by
  simp only [right, Gn.val_tinv, inv_inv, val_left, transpose_sub, transpose_one, transpose_apply]

lemma mul_transpose_op (A : Mat m n F) (j : Fin n) (z : Fin n → F) (r c) :
    (A * (op j z)ᵀ) r c = if c = j then 0 else z c * A r j := by
  rw [← transpose_apply (A * (op j z)ᵀ) c r, transpose_mul, transpose_transpose, op_mul, transpose_apply]

lemma clearPivot_apply {A : Mat m n F} {i j} (h : A i j ≠ 0) (r c) :
    clearPivot A i j r c =
    if r = i ∧ c = j then A i j else A r c - (A r j * A i c / A i j) := by
  rw [clearPivot, val_left, val_right, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one]
  simp only [Matrix.sub_apply, op_mul, mul_transpose_op]
  by_cases hr : r = i <;> by_cases hc : c = j <;> simp [hr, hc, h]
  field_simp

variable {A : Mat m n F} {i r : Fin m} {j c : Fin n}

lemma Bad.row (h : Bad A i j) (hc : A i c ≠ 0) : Bad A i c :=
  if e : j = c then e ▸ h else ⟨hc, fun hi => h.ne (hi.row e)⟩
lemma Bad.col (h : Bad A i j) (hr : A r j ≠ 0) : Bad A r j :=
  if e : i = r then e ▸ h else ⟨hr, fun hi => h.ne (hi.col e)⟩

lemma isolated_clearPivot (h : A i j ≠ 0) : Isolated (clearPivot A i j) i j :=
  ⟨by simpa [clearPivot_apply h], fun _ hc => by simp [clearPivot_apply h, hc, h],
    fun _ hr => by simp [clearPivot_apply h, hr, h]⟩

lemma clearPivot_preserves (h : Bad A i j) (hrc : Isolated A r c) :
    Isolated (clearPivot A i j) r c := by
  have hr : i ≠ r := by
    rintro rfl; exact (h.row hrc.ne).not_iso hrc
  have hc : j ≠ c := by
    rintro rfl; exact (h.col hrc.ne).not_iso hrc
  constructor
  · simpa [clearPivot_apply h.ne, hr.symm, hrc.row hc] using hrc.ne
  · intro c' hc'
    simp [clearPivot_apply h.ne, hr.symm, hrc.row hc, hrc.row hc']
  · intro r' hr'
    simp [clearPivot_apply h.ne, hc.symm, hrc.col hr, hrc.col hr']

lemma Pivotable.exists_reduced {H : Subgroup (Gn m F)} {K : Subgroup (Gn n F)}
    (h : Pivotable H K) (A : Mat m n F) :
    ∃ x ∈ H, ∃ y ∈ K, Reduced (x.val * A * y.val) := by
  let s (B : Mat m n F) : Set (Fin m × Fin n) := {ij | Isolated B ij.1 ij.2}
  let S := {t | ∃ x ∈ H, ∃ y ∈ K, t = s (x.val * A * y.val)}
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hmax⟩ := S.toFinite.exists_maximal
    ⟨_, 1, H.one_mem, 1, K.one_mem, rfl⟩
  let B := x.val * A * y.val
  refine ⟨x, hx, y, hy, ?_⟩
  intro r c hne
  by_contra hn
  obtain ⟨i, j, hij, hL, hR⟩ := h B ⟨r, c, hne, hn⟩
  have hS : s (clearPivot B i j) ∈ S :=
    ⟨_, H.mul_mem hL hx, _, K.mul_mem hy hR, by
      simp [clearPivot, B, Matrix.mul_assoc]⟩
  have he : s (clearPivot B i j) ⊆ s B :=
    hmax hS (fun _ => clearPivot_preserves hij)
  exact hij.not_iso (he (a := (i, j)) (isolated_clearPivot hij.ne))

lemma exists_perm_term (g : Gn n F) : ∃ w : Equiv.Perm (Fin n), ∀ j, g (w j) j ≠ 0 := by
  have h := GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_apply] at h
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨w, fun j h0 => hw ?_⟩
  rw [Finset.prod_eq_zero (f := fun i => g (w i) i) (Finset.mem_univ j) h0, smul_zero]

lemma Reduced.monomial {g : Gn n F} (h : Reduced g.val) :
    ∃ a w, g = Gn.diag a * Gn.perm F w := by
  obtain ⟨w, hw⟩ := exists_perm_term g
  refine ⟨fun i => Units.mk0 _ (hw (w.symm i)), w, Units.ext ?_⟩
  ext i j
  rw [Units.val_mul, Gn.val_diag, diagonal_mul, Gn.perm_apply]
  split
  next e => simp [e]
  next e => rw [mul_zero]; exact (h (hw j)).col e

lemma Pivotable.decomp {H K : Subgroup (Gn n F)} (h : Pivotable H K) (g : Gn n F) :
    ∃ x ∈ H, ∃ y ∈ K, ∃ a w, g = x * Gn.diag a * Gn.perm F w * y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h.exists_reduced g.val
  obtain ⟨a, w, he⟩ := Reduced.monomial (g := x*g*y) hxy
  exact ⟨_, H.inv_mem hx, _, K.inv_mem hy, a, w, by rw [mul_assoc _ (Gn.diag a), ← he]; simp [mul_assoc]⟩

lemma left_mem_N (hi : ∀ r, i < r → A r j = 0) : left A i j ∈ Gn.N m F := by
  rw [Gn.mem_N]
  intro r s hs
  rw [val_left, Matrix.sub_apply, op_apply]
  split
  next h =>
    rcases h with ⟨rfl, h⟩
    simp [hi r (lt_of_le_of_ne hs h.symm)]
  · simp

lemma right_mem_N (hj : ∀ c, c < j → A i c = 0) : right A i j ∈ Gn.N n F := by
  rw [Gn.mem_N]
  intro r s hs
  rw [val_right, Matrix.sub_apply, transpose_apply, op_apply]
  split
  next h =>
    rcases h with ⟨rfl, h⟩
    simp [hj s (lt_of_le_of_ne hs h)]
  · simp

lemma exists_best {α : Type} [LinearOrder α] (f : Fin m → Fin n → α)
    (h : ∃ i j, Bad A i j) :
    ∃ i j, Bad A i j ∧
      (∀ r, A r j ≠ 0 → f r j ≤ f i j) ∧ (∀ c, A i c ≠ 0 → f i c ≤ f i j) := by
  obtain ⟨i, j, h⟩ := h
  obtain ⟨⟨i, j⟩, hij, hb⟩ := Set.exists_max_image {ij : Fin m × Fin n | Bad A ij.1 ij.2}
    (fun ij => f ij.1 ij.2) (Set.toFinite _) ⟨(i, j), h⟩
  change Bad A i j at hij
  exact ⟨i, j, hij, fun r h => hb (r, j) (hij.col h), fun c h => hb (i, c) (hij.row h)⟩

lemma pivotable_N {K : Subgroup (Gn n F)} {α : Type} [LinearOrder α]
    (f : Mat m n F → Fin m → Fin n → α)
    (hf : ∀ A i j, A i j ≠ 0 → (∀ c, A i c ≠ 0 → f A i c ≤ f A i j) → right A i j ∈ K) :
    Pivotable (Gn.N m F) K := by
  intro A h
  obtain ⟨i, j, hij, hL, hR⟩ := exists_best (fun i j => toLex (i, f A i j)) h
  refine ⟨i, j, hij, left_mem_N ?_, hf _ _ _ hij.ne ?_⟩
  · intro r hr
    by_contra hn
    rcases Prod.Lex.le_iff.mp (hL r hn) with h|⟨h, -⟩
    · exact hr.not_gt h
    · exact hr.ne' h
  · intro c hc
    simpa [Prod.Lex.le_iff] using hR c hc

lemma pivotable_bruhat : Pivotable (Gn.N m F) (Gn.N n F) :=
  pivotable_N (fun _ _ j => OrderDual.toDual j) fun _ _ _ _ h =>
    right_mem_N fun c hc => by_contra fun hn => hc.not_ge (h c hn)

end OAI.LinearAlgebra.GeneralLinear.Elimination

namespace OAI.LinearAlgebra.GeneralLinear.Gn
variable {F : Type} [Field F] {n : ℕ}

/-- Bruhat decomposition over any field. -/
theorem bruhat (g : Gn n F) :
    ∃ x ∈ N n F, ∃ y ∈ N n F, ∃ a w, g = x * diag a * perm F w * y :=
  Elimination.pivotable_bruhat.decomp g

end OAI.LinearAlgebra.GeneralLinear.Gn
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_AlgHeight_Int
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.affineHeight_zero _root_.OAI.NumberTheory.Transcendence.Arith.height_inv _root_.OAI.NumberTheory.Transcendence.Arith.height_neg _root_.OAI.NumberTheory.Transcendence.Arith.height_one _root_.OAI.NumberTheory.Transcendence.Arith.height_zero _root_.OAI.NumberTheory.Transcendence.Arith.projectiveHeight_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine height of integer entries
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Arith

open Real NumberField

variable {ι : Type*}

private theorem logHeight_intCast {F : Type*} [Field F] [NumberField F]
    (x : ι → ℤ) (i : ι) (hi : x i = 1) :
    Height.logHeight (fun j => (x j : F)) =
      Module.finrank ℚ F * log (⨆ j, ‖x j‖) := by
  have hx : (fun j => (x j : F)) ≠ 0 := by intro h; simpa [hi] using congrFun h i
  have : Nonempty ι := ⟨i⟩
  have hna (v : FinitePlace F) : (⨆ j, v (x j : F)) = 1 := by
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    have hb (j : ι) : v (x j : F) ≤ 1 := hv.apply_intCast_le_one
    refine le_antisymm (ciSup_le hb) ?_
    have H : BddAbove (Set.range (fun j => v (x j : F))) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact hb j⟩
    simpa [hi] using le_ciSup H i
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rw [finprod_eq_one_of_forall_eq_one hna, mul_one]
  simp only [InfinitePlace.map_intCast, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, Real.log_pow]

variable (K : Type*) [Field K] [CharZero K]

private lemma adjoin_intCast (x : ι → ℤ) :
    IntermediateField.adjoin ℚ (Set.range fun j => (x j : K)) = ⊥ := by
  rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact IntermediateField.intCast_mem _ _

theorem jointDegree_intCast (x : ι → ℤ) : jointDegree (fun j => (x j : K)) = 1 := by
  rw [jointDegree, adjoin_intCast, IntermediateField.finrank_bot]

theorem projectiveHeight_intCast_of_one {x : ι → ℤ} (hx : (Set.range x).Finite)
    (i : ι) (hi : x i = 1) :
    projectiveHeight (fun j => (x j : K)) = log (⨆ j, ‖x j‖) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun j => (x j : K))
  have fd : FiniteDimensional ℚ F := by unfold F; rw [adjoin_intCast]; infer_instance
  have : NumberField F := @NumberField.mk _ _ _ fd
  rw [projectiveHeight]
  have hx' : (Set.range fun j => (x j : K)).Finite := by
    simpa [← Set.range_comp] using! hx.image (Int.cast : ℤ → K)
  rw [dite_eq_left ⟨hx', this⟩, jointDegree_intCast]
  change Height.logHeight (fun j => (x j : F)) / _ = _
  have hf : Module.finrank ℚ F = 1 := jointDegree_intCast K x
  rw [logHeight_intCast x i hi, hf, Nat.cast_one, div_one, one_mul]

theorem affineHeight_intCast {x : ι → ℤ} (hx : (Set.range x).Finite) :
    affineHeight (fun i => (x i : K)) = log (max 1 (⨆ i, ‖x i‖)) := by
  let y (i : Option ι) := i.elim 1 x
  have hy : (Set.range y).Finite :=
    (hx.insert 1).subset (by rintro _ ⟨(_|i), rfl⟩; exact .inl rfl; exact .inr ⟨_, rfl⟩)
  rw [affineHeight, show (fun i : Option ι => i.elim 1 (fun j => (x j : K))) =
    (fun i => (y i : K)) by ext (_|i) <;> simp [y]]
  rw [projectiveHeight_intCast_of_one K hy none rfl]
  congr 1
  have hx' : BddAbove (Set.range fun i => ‖x i‖) := by
    simpa only [← Set.range_comp] using! (hx.image norm).bddAbove
  have hy' : BddAbove (Set.range fun i => ‖y i‖) := by
    simpa only [← Set.range_comp] using! (hy.image norm).bddAbove
  have h1 : (1 : ℝ) ≤ ⨆ i, ‖y i‖ := by simpa [y] using le_ciSup hy' none
  refine le_antisymm (ciSup_le ?_)
    (max_le h1 (Real.iSup_le (fun i => le_ciSup hy' (some i)) (zero_le_one.trans h1)))
  rintro (_|i)
  · simp [y]
  exact (le_ciSup hx' i).trans (le_max_right ..)

theorem height_intCast (x : ℤ) :
    height (x : K) = log (max 1 ‖x‖) := by
  simpa [height] using affineHeight_intCast K (Set.finite_range (fun _ : Unit => x))

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_AlgHeight_Operations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of tuples: operations

Throughout, the ambient field here is an algebraic extension of ℚ; one can e.g.
apply these lemmas in a relative algebraic closure. Recall invariance under
embeddings (`affineHeight_map`, etc).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

section Scaling

variable {x : ι → K}

lemma projectiveHeight_mul_le (hx : (Set.range x).Finite) (a : K) :
    projectiveHeight (fun i ↦ a * x i) ≤ projectiveHeight x := by
  by_cases h : (fun i ↦ a * x i) = 0
  · rw [h, projectiveHeight_zero]
    exact projectiveHeight_nonneg x
  have hb := projectiveHeight_le (finiteRange_map hx (a * ·)) h
    ((light_log a).add (light_logs hx))
    (fun v i ↦ v.abv_mul_le (le_exp_log _) (v.abv_le_exp_logs hx i))
  rwa [mean_add, product_formula, zero_add, mean_logs hx] at hb

lemma projectiveHeight_mul (hx : (Set.range x).Finite) {a : K} (ha : a ≠ 0) :
    projectiveHeight (fun i ↦ a * x i) = projectiveHeight x := by
  refine le_antisymm (projectiveHeight_mul_le hx a) ?_
  simpa only [inv_mul_cancel_left₀ ha] using projectiveHeight_mul_le
    (finiteRange_map hx (a * ·)) a⁻¹

end Scaling

/-! ## Arithmetic -/

namespace Emb

namespace Budget

variable {f g : Emb K → ℝ} {a b : ℝ}

lemma sum {s : Finset ι} {f : ι → Emb K → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Budget (f i) (a i)) :
    Budget (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) :=
  ⟨light_sum (fun i hi ↦ (hf i hi).light), fun v ↦ Finset.sum_nonneg
    (fun i hi ↦ (hf i hi).nonneg v),
    (mean_sum s f).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).cost)⟩

end Budget

end Emb

section Arithmetic

variable {x y : ι → K}

lemma affineHeight_le_sum_of_cover {J : κ → Type*} {y : ∀ j, J j → K}
    {s : Finset κ} (hy : ∀ j ∈ s, (Set.range (y j)).Finite)
    (h : ∀ i, ∃ j ∈ s, x i ∈ Set.range (y j)) :
    affineHeight x ≤ ∑ j ∈ s, affineHeight (y j) := by
  refine (Budget.sum (fun j hj ↦ budget_logsAff (hy j hj))).aff fun v i ↦ ?_
  obtain ⟨j, hj, k, hk⟩ := h i
  rw [← hk]
  exact (v.abv_le_exp_logsAff (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
    (f := fun l ↦ v.logsAff (y l)) (fun l hl ↦ v.logsAff_nonneg (hy l hl)) hj))

lemma affineHeight_le_sum [Fintype ι] (x : ι → K) :
    affineHeight x ≤ ∑ i, height (x i) :=
  affineHeight_le_sum_of_cover (fun _ _ ↦ Set.finite_range_const)
    (fun i ↦ ⟨i, Finset.mem_univ _, (), rfl⟩)

end Arithmetic

/-! ## Lower bounds -/

/-! ## Bounds via integrality -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_AlgHeight_Roots
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree and height bounds for roots

Also local bounds in arbitrary normed fields.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Polynomial

/-! ## Local bounds -/

variable {K ι : Type*} [Field K] {P : K[X]}

/-! ## Height -/

variable [CharZero K]

/-! ## Degree -/

open IntermediateField

/-! ## Height of a polynomial in terms of its roots -/

/-! ## Combining fields -/

lemma finrank_iSup_le {F L : Type*} [Field F] [Field L] [Algebra F L]
    (s : Finset ι) (f : ι → IntermediateField F L) :
    Module.finrank F ↥(⨆ i ∈ s, f i) ≤ ∏ i ∈ s, Module.finrank F (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have he : ⨆ i ∈ (∅ : Finset ι), f i = ⊥ :=
      bot_unique (iSup₂_le fun i hi ↦ (Finset.notMem_empty i hi).elim)
    rw [he]
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.iSup_insert]
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ih)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Place_Approx
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Approximation, fractional ideals and completions

* Weak and strong (all finite places) approximation.
* Finite-place value groups in the completions.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
* Maps on completions and relative degrees.
-/

section
noncomputable section


open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-! ### Fractional ideals and radii -/

open FractionalIdeal

variable {I J : FracIdeal K}

namespace FinPlace

variable (v : FinPlace K)

lemma radius_eq (hI : I ≠ 0) : v.radius I = v.step ^ (- count K v I) :=
  ite_eq_right hI

lemma radius_pos (hI : I ≠ 0) : 0 < v.radius I := by
  rw [radius_eq v hI]
  exact zpow_pos v.step_pos _

lemma radius_nonneg (I : FracIdeal K) : 0 ≤ v.radius I := by
  rcases eq_or_ne I 0 with rfl | h
  · simp
  exact (v.radius_pos h).le

lemma radius_mono : Monotone v.radius := by
  intro I J h
  rcases eq_or_ne I 0 with rfl | hI
  · rw [map_zero]
    exact v.radius_nonneg J
  have hJ : J ≠ 0 := by
    rintro rfl
    exact hI (h.antisymm I.zero_le)
  rw [radius_eq v hI, radius_eq v hJ, zpow_le_zpow_iff_right₀ v.one_lt_step, neg_le_neg_iff]
  exact count_mono K v hI h

lemma eventually_radius (hI : I ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, v.radius I = 1 := by
  filter_upwards [finite_factors I] with v hv
  rw [radius_eq _ hI, hv, neg_zero, zpow_zero]

lemma absNorm_eq_finprod (hI : I ≠ 0) :
    (absNorm I : ℝ) = ∏ᶠ w : FinPlace K, (w.radius I)⁻¹ ^ w.deg := by
  let f (w : FinPlace K) := (w.asIdeal : FracIdeal K) ^ count K w I
  have hf : HasFiniteMulSupport f := by
    apply (eventually_cofinite (p := fun w => f w = 1)).mp
    filter_upwards [finite_factors I] with w hw
    simp [f,hw]
  have h : ∏ᶠ w, f w = I := finprod_heightOneSpectrum_factorization' K hI
  let g : FracIdeal K →*₀ ℝ := (Rat.castHom ℝ).toMonoidWithZeroHom.comp absNorm
  change g I = _
  conv => lhs; rw [← h, map_finprod g hf]
  refine finprod_congr fun w => ?_
  change (absNorm ((w.asIdeal : FracIdeal K) ^ count K w I) : ℝ) = _
  rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, ← w.step_pow_deg,
    radius_eq w hI, zpow_neg, inv_inv, ← zpow_natCast, ← zpow_mul, mul_comm _ (count ..),
    zpow_mul, zpow_natCast]

lemma log_absNorm (hI : I ≠ 0) :
    Real.log (absNorm I) = ∑ᶠ w : FinPlace K, -(w.deg * Real.log (w.radius I)) := by
  rw [absNorm_eq_finprod hI,
    Real.log_finprod (fun w => pow_pos (inv_pos.mpr (w.radius_pos hI)) _)]
  exact finsum_congr (fun _ => by rw [Real.log_pow, Real.log_inv, mul_neg])

end FinPlace

/-! ### Maps on completions -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_RZ_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Riemann–Zariski space of a field extension

Points are all valuation subrings; the membership predicates form an open subbasis.
We also consider the subspace over an arbitrary set of elements (valuation subrings
containing them). This is spectral, e.g. directly by ultrafilters.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Set Filter Topology TopologicalSpace Spectral

namespace RZ

variable {K L M : Type*} [Field K] [Field L] [Field M]

/-! ## The relative space -/

/-! ## Functoriality -/

section

open ValuationSubring

variable {A : ValuationSubring K} {B : ValuationSubring L}

theorem nonunits_comap (f : K →+* L) {x : K} :
    x ∈ (B.comap f).nonunits ↔ f x ∈ B.nonunits := by
  simp only [mem_nonunits_iff_or, ValuationSubring.mem_comap, map_eq_zero, map_inv₀]

/-- A ring map between valuation subrings over a field embedding is local iff the source
is precisely the restriction of the target. -/
theorem local_iff (f : K →+* L) (g : A →+* B) (h : ∀ x : A, (g x : L) = f x) :
    IsLocalHom g ↔ B.comap f = A := by
  have e : IsLocalHom g ↔ IsLocalRing.maximalIdeal A ≤
      (IsLocalRing.maximalIdeal B).comap g := (IsLocalRing.local_hom_TFAE g).out (1-1) (4-1)
  rw [e]
  constructor
  · intro hg
    refine le_antisymm (nonunits_le_nonunits.mp fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hx, hx'⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
      rw [nonunits_comap]
      exact h ⟨x, hx⟩ ▸ coe_mem_nonunits_iff.mpr (hg hx')
    · exact ValuationSubring.mem_comap.mpr (h ⟨x, hx⟩ ▸ (g ⟨x, hx⟩).2)
  · intro he x hx
    rw [Ideal.mem_comap, ← coe_mem_nonunits_iff, h, ← nonunits_comap, he,
      coe_mem_nonunits_iff]
    exact hx

instance instIsLocalHomSubtypeMemValuationSubringComapRingHomValuationMap (f : K →+* L) : IsLocalHom (valuationMap (A := B.comap f) f le_rfl) :=
  (local_iff f _ (fun _ => rfl)).mpr rfl

theorem exists_extension (f : K →+* L) (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, W.comap f = V := by
  obtain ⟨W, h, H⟩ := IsLocalRing.exists_factor_valuationRing (f.comp V.subtype)
  exact ⟨W, (local_iff f ((f.comp V.subtype).codRestrict W h) (fun _ => rfl)).mp H⟩

end

/-! ## Everywhere regular functions -/

end RZ
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Fields_Core
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Field rank calculus

Shared wrappers around `IntermediateField`, algebraic independence and transcendence
degree, convenient to work in a fixed ambient field. No characteristic hypotheses needed.
-/

section
noncomputable section

universe u v w

open Set Function Cardinal

namespace IntermediateField

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
  {K L M N : IntermediateField F E} {x : E} {s t : Set E}
  {E' : Type*} [Field E'] [Algebra F E']

/-! ## Adjoining to an intermediate field -/

/-! ## Change of base -/

/-! ## Algebraic closure -/

/-! ## Finitary character -/

/-! ## Relative transcendence degree -/

open AlgebraicIndependent

variable {I : Type u} {a : I → E}

theorem matroid_indep : (matroid F E).Indep s ↔ AlgebraicIndependent F ((↑) : s → E) :=
  matroid_indep_iff

theorem matroid_closure : (matroid F E).closure s = ((adjoin F s).acl : Set E) := by
  ext
  rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    SetLike.mem_coe, mem_acl, isAlgebraic_adjoin_iff]

/-! ## Independence criteria and bases -/

theorem exists_basis_subset (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent F ((↑) : t → E) ∧ s ⊆ (adjoin F t).acl := by
  obtain ⟨t, h⟩ := (matroid F E).exists_isBasis s
  refine ⟨t, h.subset, matroid_indep.mp h.indep, ?_⟩
  rw [← matroid_closure]
  exact h.subset_closure

/-! ## Changing generators -/

end IntermediateField
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Exponential_Displacement_Interpolation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From a logarithmic orbit seed to the displacement witness

By interpolation on conjugates. Includes the confluent-Vandermonde lemma
giving the near-island frame property, and polynomial denominator clearing.

Then, if such witnesses are prohibited, we obtain algebraic
consequences. In particular `lift_matrix_of_no_witness` prepares
the character obstruction.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement

open Matrix Function


open MvPolynomial

section denominators

section
variable {R E κ : Type*} [CommRing R] [Field E] [Finite κ]

/-- Clearing finitely many denominators at once. -/
theorem clear_of_closure (f : R →+* E) {z : κ → E}
    (hz : ∀ i, z i ∈ Subfield.closure (Set.range f)) :
    ∃ d, f d ≠ 0 ∧ ∃ c : κ → R, ∀ i, f d * z i = f (c i) := by
  classical
  let := Fintype.ofFinite κ
  have hle : Subring.closure (Set.range f) ≤ f.range :=
    Subring.closure_le.mpr Set.Subset.rfl
  have one (i : κ) : ∃ d, f d ≠ 0 ∧ ∃ c, f d * z i = f c := by
    obtain ⟨x, hx, y, hy, he⟩ := Subfield.mem_closure_iff.mp (hz i)
    obtain ⟨c, rfl⟩ := hle hx
    obtain ⟨d, rfl⟩ := hle hy
    by_cases hd : f d = 0
    · exact ⟨1, by simp, 0, by simp [← he, hd]⟩
    exact ⟨d, hd, c, by rw [← he, mul_div_cancel₀ _ hd]⟩
  choose d hd c hc using one
  refine ⟨∏ i, d i, ?_, fun i => (∏ j ∈ Finset.univ.erase i, d j) * c i, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, mul_assoc, hc]


variable {ν : Type*}

private theorem clear_of_adjoin_aux {K : Type*} [Field K] [Algebra K E] [Algebra R E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x))
    (hk : ∀ S : Subfield E, (∀ a : R, algebraMap R E a ∈ S) →
      ∀ a, algebraMap K E a ∈ S) :
    ∃ d : MvPolynomial ν R, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν R, ∀ i, aeval x d * z i = aeval x (c i) := by
  let f := aeval (R := R) x
  let S := Subfield.closure (Set.range f)
  have hR (a) : algebraMap R E a ∈ S :=
    Subfield.subset_closure ⟨_, f.commutes a⟩
  have le : IntermediateField.adjoin K (Set.range x) ≤ S.toIntermediateField (hk S hR) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact Subfield.subset_closure ⟨X i, aeval_X x i⟩
  exact clear_of_closure f.toRingHom (z := z) fun i => le (hz i)


theorem clear_of_rat_adjoin [CharZero E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ d : MvPolynomial ν ℤ, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν ℤ, ∀ i, aeval x d * z i = aeval x (c i) :=
  clear_of_adjoin_aux hz (fun S _ a => SubfieldClass.ratCast_mem S a)

end
end denominators


/-! ## Interpolation -/

/-! ## Algebraic action lifted through a joint period -/

end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Ideal_Decompose
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decomposing Cartier divisors

A Cartier divisor supported in a finite union of integral effective Cartier
divisors is a product of their powers, exponents given by colengths at the
generic points (assuming no repeats).
-/

section

open CategoryTheory TopologicalSpace
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X : Scheme.{u}} {I J K : X.IdealSheafData} {ι : Type*}
variable {D : ι → X.IdealSheafData}

variable [IsLocallyNoetherian X]

lemma IsCartier.of_support_le (h : J.IsCartier) (hs : I.support ≤ J.support)
    (hp : ∀ x, ∃ a, I.stalk x = Ideal.span {a}) : I.IsCartier := by
  refine ⟨I.fg, fun x => ?_⟩
  obtain ⟨a,ha⟩ := hp x
  obtain ⟨b,hb,he⟩ := h.exists_stalk x
  have g := stalk_mono (le_support_iff_le_vanishingIdeal.mp hs) x
  rw [vanishingIdeal_support, stalk_radical,ha,he] at g
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp (g (Ideal.subset_span rfl))
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp hn
  exact ⟨a,(mul_mem_nonZeroDivisors.mp (hc.symm ▸ pow_mem hb n)).2,ha⟩

end AlgebraicGeometry.Scheme.IdealSheafData
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_TopAlgebra
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regularity and algebraic operations

For ringed spaces, regularity API including testing on generators.
-/

section

namespace OAI.NumberTheory.Transcendence.ModSh

open Filter Topology
open scoped TensorProduct

variable {X : Type} [TopologicalSpace X] {x : X} {U : Set X} {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {P : ModSh R}
  {ι : Type*} [Finite ι]

variable {s : M.Raw} {t : N.Raw}

lemma Alt.regAt (f : M.Alt N ι) {v : ι → M.Raw} (hv : ∀ i, M.RegAt x (v i)) :
    N.RegAt x (fun y ↦ f y (fun i ↦ v i y)) :=
  f.toMulti.regAt hv

end OAI.NumberTheory.Transcendence.ModSh
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Finite
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finiteness properties on ringed spaces

This file records stalk consequences of finite type / finite presentation /
vector bundle hypotheses and criteria for propagating facts at one stalk to a
neighborhood. It also shows how to extract finitely many generators over a
compact set. Finally we show that pullback preserves presentations, hence
quasi-coherence and the finiteness properties.

Highlights:
* `FTAt.eventually_surjective`, `FPAt.eventually_bijective`
* `FPAt.exists_homRegAt`: spreading a map from the stalk
* `FPAt.vbAt_of_free`
* `RingSh.freeSec`, `FreeOn.isBC_germ`: sections on compact opens
* `IsPullOn`: local realization of a pullback; preservation properties
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

variable {X : Type} [TopologicalSpace X]
variable {R : RingSh (TopSite X)} {M N P : ModSh R}
variable {x : X} {U : Set X} {ι κ : Type*}

/-! ## Descending and lifting maps -/

/-! ## Sections of a free sheaf -/

/-! ## Pullback -/

namespace ModSh

variable {Y : Type} [TopologicalSpace Y] {S : RingSh (TopSite Y)}

namespace IsPullOn

open OAI.NumberTheory.Transcendence.QC

variable {L : ModSh S} {W : Set Y} {f : Y → X}
  {σ : ∀ y, R (f y) → S y} {i : ∀ y, M (f y) → L y}
  (h : IsPullOn M L W f σ i)

include h

lemma mono {W' : Set Y} (he : W' ⊆ W) : IsPullOn M L W' f σ i where
  continuousAt _ hy := h.continuousAt _ (he hy)
  map_zero := h.map_zero
  regAt_ring hy _ hs := h.regAt_ring (he hy) hs
  regAt hy _ hs := h.regAt (he hy) hs
  bc _ hy := h.bc _ (he hy)

variable {y : Y}

lemma regOn (hf : Set.MapsTo f W U) {s : M.Raw} (hs : M.RegOn U s) :
    L.RegOn W (fun y ↦ i y (s (f y))) :=
  fun _ hy ↦ h.regAt hy (hs (hf hy))

lemma freeOn (hf : Set.MapsTo f W U) (hm : M.FreeOn U ι) :
    L.FreeOn W ι := by
  obtain ⟨s, hs, hb⟩ := freeOn_iff_basis.mp hm
  refine freeOn_iff_basis.mpr ⟨_, fun j ↦ h.regOn hf (hs j), fun y hy ↦ ?_⟩
  obtain ⟨_, _, hbc⟩ := h.bc y hy
  obtain ⟨b, e⟩ := hb _ (hf hy)
  exact ⟨hbc.basis b, fun j ↦ by rw [IsBC.basis_apply, e]⟩

lemma freeAt (hy : W ∈ 𝓝 y) (hm : M.FreeAt (f y) ι) :
    L.FreeAt y ι := by
  obtain ⟨U, hU, hm'⟩ := hm
  exact ⟨W ∩ f ⁻¹' U, inter_mem hy (h.continuousAt y (mem_of_mem_nhds hy) hU),
    (h.mono Set.inter_subset_left).freeOn (fun _ h ↦ h.2) hm'⟩

end IsPullOn

end ModSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Wedge_Basis
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bases for exterior powers

Transfer the Mathlib basis to `Wedge`. Also the volume isomorphism for
a finite free module with chosen basis.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Wedge

open Module Set

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} {n a : ℕ}

lemma volume_smul (b : Basis (Fin n) R M) (x : Wedge R n M) :
    volume b x • wedge R n b = x :=
  (volume b).symm_apply_apply x

end OAI.NumberTheory.Transcendence.Wedge
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_ExteriorTop
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exterior powers on ringed spaces

Regularity and vector bundle criteria.
-/

section

namespace OAI.NumberTheory.Transcendence.ModSh

open Wedge (wedge)
open Set

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {x : X} {U : Set X} {n : ℕ}

lemma regAt_wedge (M : ModSh R) {v : Fin n → M.Raw}
    (hv : ∀ i, M.RegAt x (v i)) :
    (M.exterior n).RegAt x (fun y ↦ wedge (R y) n (fun i ↦ v i y)) :=
  (M.wedgeSh n).regAt hv

end OAI.NumberTheory.Transcendence.ModSh
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Point_AChart
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic affine charts

We use `AChart f` to package an affine open of a scheme together with
coordinates as a closed subscheme of affine space over the base.
We include construction and manipulation via raw coordinates.

`pt.Reads` is a helper for evaluation without assuming the test ring local.
-/

section
noncomputable section

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

namespace Scheme.pt

variable {x : X.pt A} {s t : X.Raw} {a b : A}

lemma Reads.unique (h : x.Reads s a) (h' : x.Reads s b) : a = b :=
  Sp.raw_injective (h.symm.trans h')

lemma reads_pt_iff (x : X.pt A) (f : X ⟶ Y) (s : Y.Raw) (a : A) :
    (f.pt x).Reads s a ↔ x.Reads (f.rawMap s) a := by
  change (x.hom ≫ f).rawMap s = _ ↔ _
  rw [Hom.comp_rawMap]
  rfl

lemma reads_raw (x : (Sp R).pt A) (r : R) :
    x.Reads (Sp.raw r) (x.toRingHom r) := by
  change x.hom.spCoord r = _
  funext y
  rw [Hom.spCoord_apply, Sp.raw_apply]
  nth_rw 1 [← Sp.pt_toRingHom ((Sp A).ptOs y)]
  rw [pt_hom, Sp.toRingHom_map]
  rfl

lemma Reads.map (h : x.Reads s a) (f : A →+* B) :
    (x.map f).Reads s (f a) := by
  rw [← pt_hom, reads_pt_iff]
  rw [show x.hom.rawMap s = _ from h]
  simpa using reads_raw (Sp.pt f) a

lemma Reads.congr (h : x.Reads s a) (he : ∀ y, s (x.hom y) = t (x.hom y)) :
    x.Reads t a := by
  rw [Reads, ← h]
  funext y
  rw [Hom.rawMap_apply, Hom.rawMap_apply, he]

lemma Reads.eval [IsLocalRing A] (h : x.Reads s a) :
    x.eval s = a := by
  have e := eval_pt x.hom (Sp.pt (.id A)) s
  rw [pt_hom_id, h, Sp.eval_raw, Sp.toRingHom_pt] at e
  exact e

lemma exists_reads_of_reg (x : X.pt A)
    (h : ∀ y, X.RegAt (x.hom y) s) : ∃ a, x.Reads s a := by
  obtain ⟨a, ha⟩ := Sp.exists_raw (x.hom.rawMap s)
    fun y _ => (h y).map _ y
  exact ⟨a, ha.symm⟩

lemma reads_of_reg [IsLocalRing A] (x : X.pt A) (h : X.RegAt x.support s) :
    x.Reads s (x.eval s) := by
  obtain ⟨u, hm, hu⟩ := h.exists_regOn
  obtain ⟨a, ha⟩ := x.exists_reads_of_reg
    fun y => hu _ ((x.specializes_support y).mem_open u.isOpen hm)
  rwa [ha.eval]

lemma reads_eval₂ {I : Type*} (f : X ⟶ Sp R) (x : X.pt A)
    (z : I → X.Raw) (v : I → A) (h : ∀ i, x.Reads (z i) (v i))
    (p : MvPolynomial I R) :
    x.Reads (eval₂ f.spCoord z p)
      (eval₂ (f.pt x).toRingHom v p) := by
  unfold Reads
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C, eval₂_C]
    exact (reads_pt_iff ..).mp (reads_raw (f.pt x) a)
  | add _ _ ih jh => rw [eval₂_add, eval₂_add, map_add, map_add, ih, jh]
  | mul_X _ i ih =>
    rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, map_mul, map_mul, ih, h i]

end Scheme.pt

/-! ## Affine point dictionary -/

namespace IsAffineOpen

variable {U : X.Opens} (h : IsAffineOpen U)

lemma generic_mem (y : Sp Γ(X, U)) : h.genericPt.hom y ∈ U :=
  h.range_fromSpec.le ⟨y, rfl⟩

lemma exists_map_generic (x : X.pt A) (hx : ∀ y, x.hom y ∈ U) :
    ∃ f, h.genericPt.map f = x := by
  let z : (Sp Γ(X, U)).pt A :=
    ⟨IsOpenImmersion.lift h.fromSpec x.hom (by rintro _ ⟨y, rfl⟩; exact h.range_fromSpec.ge (hx y))⟩
  refine ⟨z.toRingHom, ?_⟩
  rw [← Scheme.pt.pt_hom, Sp.pt_toRingHom]
  exact Scheme.pt.ext (IsOpenImmersion.lift_fac ..)

set_option backward.isDefEq.respectTransparency false in
lemma generic_reads (a : Γ(X, U)) :
    h.genericPt.Reads (X.rawOf U a) a := by
  -- Compare the germ computation also used in Geo.Smooth.Affine.
  change h.fromSpec.rawMap _ = _
  funext y
  have hy : h.fromSpec y ∈ U := h.generic_mem y
  rw [Scheme.Hom.rawMap_apply, X.rawOf_apply a hy, Scheme.Hom.mapOs_germOs, Sp.raw_eq_germ,
    h.fromSpec_app_self, ConcreteCategory.comp_apply, Scheme.germOs_res]
  rfl

lemma eq_of_reads {s t : X.Raw} {a}
    (hs : h.genericPt.Reads s a) (ht : h.genericPt.Reads t a)
    (x : X) (hx : x ∈ U) : s x = t x := by
  obtain ⟨f, hf⟩ := h.exists_map_generic (X.ptOs x) fun y =>
    ((X.ptOs x).specializes_support y).mem_open U.isOpen (by simpa)
  have s' := (hs.map f).eval
  have t' := (ht.map f).eval
  rw [hf, Scheme.pt.eval_ptOs] at s' t'
  exact s'.trans t'.symm

include h in
lemma pt_ext_reads {x y : X.pt A}
    (hx : ∀ t, x.hom t ∈ U) (hy : ∀ t, y.hom t ∈ U)
    (he : ∀ s, X.RegOn U s → ∀ a b, x.Reads s a → y.Reads s b → a = b) :
    x = y := by
  obtain ⟨f, rfl⟩ := h.exists_map_generic x hx
  obtain ⟨g, rfl⟩ := h.exists_map_generic y hy
  congr 1
  exact RingHom.ext fun a => he _ (X.regOn_rawOf U a) _ _
    ((h.generic_reads a).map f) ((h.generic_reads a).map g)

end IsAffineOpen

namespace AChart

variable {f : X ⟶ Sp R} (c : AChart f)

lemma pt_ext_of_reads {x y : X.pt A} (hx : ∀ t, x.hom t ∈ c.U) (hy : ∀ t, y.hom t ∈ c.U)
    (he : f.pt x = f.pt y) (v : c.I → A)
    (vx : ∀ i, x.Reads (c.z i) (v i)) (vy : ∀ i, y.Reads (c.z i) (v i)) : x = y := by
  apply c.aff.pt_ext_reads hx hy
  intro s hs a b ha hb
  obtain ⟨p, hp⟩ := c.gen s hs
  rw [ha.unique ((x.reads_eval₂ f _ _ vx p).congr fun t => hp _ (hx t)),
      hb.unique ((y.reads_eval₂ f _ _ vy p).congr fun t => hp _ (hy t)), he]

lemma pt_ext [IsLocalRing A] {x y : X.pt A} (hx : x.support ∈ c.U) (hy : y.support ∈ c.U)
    (he : f.pt x = f.pt y) (h : c.ev x = c.ev y) : x = y :=
  c.pt_ext_of_reads
    (fun _ => (x.specializes_support _).mem_open c.U.isOpen hx)
    (fun _ => (y.specializes_support _).mem_open c.U.isOpen hy)
    he (c.ev x) (fun i => x.reads_of_reg (c.reg i _ hx))
    (by rw [h]; exact fun i => y.reads_of_reg (c.reg i _ hy))

end AChart

/-! ## Generation and existence -/

namespace AChart

variable (f : X ⟶ Sp R) {U : X.Opens} (h : IsAffineOpen U)
variable {I : Type*} (z : I → X.Raw)

lemma gen_iff (a : I → Γ(X, U)) (ha : ∀ i, h.genericPt.Reads (z i) (a i)) :
    Gen f z U ↔ Function.Surjective
      (eval₂ (f.pt h.genericPt).toRingHom a) := by
  constructor
  · intro gen b
    obtain ⟨p, hp⟩ := gen _ (X.regOn_rawOf U b)
    exact ⟨p, (h.genericPt.reads_eval₂ f _ _ ha p).unique
      ((h.generic_reads b).congr fun y => (hp _ (h.generic_mem y)).symm)⟩
  · intro gen s hs
    obtain ⟨b, hb⟩ := h.genericPt.exists_reads_of_reg fun y => hs _ (h.generic_mem y)
    obtain ⟨p, rfl⟩ := gen b
    exact ⟨p, h.eq_of_reads (h.genericPt.reads_eval₂ f _ _ ha p) hb⟩

include h in
theorem exists_chart [LocallyOfFiniteType f] : ∃ c : AChart f, c.U = U := by
  classical
  let r := (f.pt h.genericPt).toRingHom
  have hmap : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom r)) := by
    rw [show Spec.map (CommRingCat.ofHom r) = h.fromSpec ≫ f from
      congrArg Scheme.pt.hom (Sp.pt_toRingHom (f.pt h.genericPt))]
    infer_instance
  have hf : RingHom.FiniteType r := HasRingHomProperty.Spec_iff.mp hmap
  let := r.toAlgebra
  obtain ⟨s, F, surj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (show Algebra.FiniteType R Γ(X, U) from hf)
  rw [aeval_unique F] at surj
  let a := F ∘ MvPolynomial.X
  refine ⟨{ U := U, aff := h, I := s, z := fun i => X.rawOf U (a i)
            reg := fun _ => X.regOn_rawOf _ _
            gen := ?_ }, rfl⟩
  exact (gen_iff f h _ a (fun _ => h.generic_reads _)).mpr surj

end AChart

/-! ## Localization -/

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Scheme_Sheaf
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The ringed space of a scheme

* `X.𝒪` : the structure sheaf as a `RingSh`. Thus a sheaf of modules
  on `X` can be presented by `ModSh X.𝒪`.
* `f.map𝒪` : the induced morphism of ringed spaces
* `X.secEquiv` : recovers Mathlib sections via `X.𝒪.Sec`,
  compatibly with restrictions and maps
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{0})

variable {X}

lemma RegAt.smul {M : ModSh X.𝒪} {x : X} {s : X.Raw} {t : M.Raw}
    (h : X.RegAt x s) (ht : M.RegAt x t) :
    M.RegAt x (s • t) := h.to𝒪.smul ht

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Push
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushforward, pullback and coherence

* Preservation wrappers for pullbacks (`Map.IsBC.qc`, etc.).
* Scheme pushforward preserves quasi-coherence for qcqs morphisms;
  coherence for finite morphisms.
* Commuting pullback with pushforward along a closed embedding (a
  pointwise base-change criterion).

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory AlgebraicGeometry

namespace ModSh
namespace Map

section pull
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
variable {M : ModSh R} {N : ModSh S}
variable {f : C(X, Y)} {φ : RingSh.Map (TopSite.map f) S R}
variable {u : Map φ N M}

lemma isPullOn (u : Map φ N M) {W : Set X}
    (hu : ∀ x ∈ W, OAI.NumberTheory.Transcendence.IsBC (φ x) (u x)) :
    N.IsPullOn M W f (fun x => φ x) (fun x => u x) where
  continuousAt _ _ := f.continuous.continuousAt
  map_zero _ := map_zero _
  regAt_ring _ _ hs := φ.regAt hs
  regAt _ _ hs := u.regAt hs
  bc x hx := ⟨φ x, rfl, hu x hx⟩

namespace IsBC

lemma isPullOn (h : u.IsBC) :
    N.IsPullOn M Set.univ f (fun x => φ x) (fun x => u x) :=
  u.isPullOn fun _ _ => h _

end IsBC

end pull

end Map

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smoothness and coordinates on schemes: basics

Local algebra of `FPAt`, `SmoothAt`, `Coord`, `EtaleAt`, `Chart`.
Global smoothness (resp. étaleness) iff smoothness
(resp. étaleness) at all points. See also the `eventually` and
`nhds` lemmas for `SmoothAt` and `EtaleAt`; these identify the
former with the usual Zariski-locally-defined smooth/étale loci.

For composition, the scheme morphisms are taken in diagrammatic
order; the sum-type coordinates are listed as in the ring case,
i.e. coordinates pulled back from the base come first.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

namespace Scheme.Hom

variable {x : X}

variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} {x' : X'}

lemma FPAt.baseChange (sq : IsPullback i f' f j) (hf : f.FPAt (i x')) :
    f'.FPAt x' := by
  obtain ⟨U, hx, hU⟩ := hf
  exact ⟨i ⁻¹ᵁ U, hx, MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
    ((isPullback_morphismRestrict i U).paste_vert sq) hU⟩


variable {ι κ : Type*} {z : ι → X.Os x} {t : κ → Y.Os (f x)}

lemma Chart.comp (hf : f.Chart x z) (hg : g.Chart (f x) t) :
    (f ≫ g).Chart x (Sum.elim (f.mapOs x ∘ t) z) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Lift
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smooth coordinates as a lifting property of local points

`Coord.lift` lifts points along nilpotent thickenings of local rings,
with prescribed values for coordinates. `Chart.ext` gives uniqueness.
The converses use the same universe of test local rings as the schemes.

As an application, stability of both `Coord` and `Chart` under base change.
-/

section
noncomputable section

open CategoryTheory Function

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X} {ι : Type*} {z : ι → X.Raw}

open Scheme.pt
variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

lemma Coord.lift (z : ι → X.Raw) (hf : f.Coord x (fun i ↦ z i x))
    {p : B →+* A} (surj : Function.Surjective p) (nilp : IsNilpotent (RingHom.ker p))
    {r : S.pt B} {a : X.pt A} (hx : a.support = x) (hr : r.map p = f.pt a)
    (v : ι → B) (hv : ∀ i, p (v i) = a.eval (z i)) :
    ∃ b : X.pt B, b.map p = a ∧ f.pt b = r ∧ ∀ i, b.eval (z i) = v i := by
  have := IsLocalHom.of_surjective p surj
  have hs : r.support = f x := by rw [← support_map r p, hr, support_pt, hx]
  have hc : p.comp (r.evalOs' _ hs) = (a.evalOs' x hx).comp (f.mapOs x) := by
    apply ptOs_map_injective
    rw [← ptOs_pt_map, ← map_map, ptOs_map_evalOs', ptOs_map_evalOs', hr]
  obtain ⟨b, hp, hb, hz⟩ := hf.formal.lift surj nilp hc v
    (fun i ↦ (hv i).trans (eval_def' a x hx (z i)))
  have hm : ((X.ptOs x).map b).map p = a := by rw [map_map, hp, ptOs_map_evalOs']
  have hs' : ((X.ptOs x).map b).support = x := by rw [← support_map _ p, hm, hx]
  exact ⟨_, hm, by rw [ptOs_pt_map, hb, ptOs_map_evalOs'],
    fun i ↦ (eval_ptOs_map b hs' (z i)).trans (hz i)⟩

lemma pt_ext_of_unramCoord (z : ι → X.Raw)
    (hf : (f.mapOs x).UnramCoord (fun i ↦ z i x))
    {p : B →+* A} [IsLocalHom p] (nilp : IsNilpotent (RingHom.ker p))
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) (hz : ∀ i, a.eval (z i) = b.eval (z i)) :
    a = b := by
  have hy : b.support = x := by rw [← support_map b p, ← hp, support_map, hx]
  apply eq_of_evalOs' _ _ x hx hy
  apply hf.ext nilp
  · apply ptOs_map_injective
    rw [← map_map, ptOs_map_evalOs', ← map_map, ptOs_map_evalOs', hp]
  · apply ptOs_map_injective
    rw [← ptOs_pt_map, ptOs_map_evalOs', ← ptOs_pt_map, ptOs_map_evalOs', he]
  · intro i
    simpa only [eval_def' a _ hx, eval_def' b _ hy] using hz i

lemma SmoothAt.lift (hf : f.SmoothAt x)
    {p : B →+* A} (surj : Function.Surjective p) (nilp : IsNilpotent (RingHom.ker p))
    {r : S.pt B} {a : X.pt A} (hx : a.support = x) (hr : r.map p = f.pt a) :
    ∃ b : X.pt B, b.map p = a ∧ f.pt b = r := by
  obtain ⟨b, hb, hb', -⟩ := Coord.lift Empty.elim (coord_empty.mpr hf)
    surj nilp hx hr Empty.elim isEmptyElim
  exact ⟨b, hb, hb'⟩

variable {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {i : X' ⟶ X}
  {j : S' ⟶ S} {x' : X'}

omit [IsLocalRing A] in
private lemma pt_sq (sq : IsPullback i f' f j) (a : X'.pt A) :
    f.pt (i.pt a) = j.pt (f'.pt a) := by
  rw [← pt_comp, ← pt_comp, sq.w]

omit [IsLocalRing A] in
private lemma pt_sq_exists (sq : IsPullback i f' f j) {a : X.pt A} {r : S'.pt A}
    (he : f.pt a = j.pt r) : ∃ b, i.pt b = a ∧ f'.pt b = r :=
  ⟨⟨sq.lift a.hom r.hom (congrArg Scheme.pt.hom he)⟩,
    Scheme.pt.ext (sq.lift_fst ..), Scheme.pt.ext (sq.lift_snd ..)⟩

omit [IsLocalRing A] in
private lemma pt_sq_ext (sq : IsPullback i f' f j) {a b : X'.pt A}
    (he : i.pt a = i.pt b) (he' : f'.pt a = f'.pt b) : a = b :=
  Scheme.pt.ext (sq.hom_ext (congrArg Scheme.pt.hom he) (congrArg Scheme.pt.hom he'))

private lemma extend_raw (w : ι → X.Os x) :
    ∃ z : ι → X.Raw, (fun k ↦ z k x) = w := by
  choose z _ hz using (fun k ↦ X.exists_regAt (w k))
  exact ⟨z, funext hz⟩

lemma Coord.baseChange (sq : IsPullback i f' f j) {w : ι → X.Os (i x')}
    (hf : f.Coord (i x') w) :
    f'.Coord x' (i.mapOs x' ∘ w) := by
  obtain ⟨z, rfl⟩ := extend_raw w
  apply of_lift (fun k ↦ i.rawMap (z k)) (hf.fpAt.baseChange sq)
  intro A B _ _ _ _ p _ surj sq0 r a hx hr v hv
  obtain ⟨b, hp, hb, hz⟩ := hf.lift z surj ⟨2, sq0⟩ (a := i.pt a) (r := j.pt r)
    (show i a.support = _ by rw [hx]) (by rw [pt_sq sq, ← pt_map, hr]) v
    (fun k ↦ by rw [hv, eval_pt])
  obtain ⟨c, hc, hc'⟩ := pt_sq_exists sq hb
  refine ⟨c, pt_sq_ext sq (by rw [pt_map, hc, hp]) (by rw [pt_map, hc', hr]), hc',
    fun k ↦ ?_⟩
  rw [← eval_pt, hc, hz]

lemma unramCoord_baseChange (sq : IsPullback i f' f j) {w : ι → X.Os (i x')}
    (hf : (f.mapOs (i x')).UnramCoord w) :
    (f'.mapOs x').UnramCoord (i.mapOs x' ∘ w) := by
  obtain ⟨z, rfl⟩ := extend_raw w
  apply unramCoord_of_pt_ext (fun k ↦ i.rawMap (z k))
  intro A B _ _ _ _ p _ _ sq0 a b hx hp he hz
  refine pt_sq_ext sq (pt_ext_of_unramCoord z hf ⟨2, sq0⟩ ?_ ?_ ?_ ?_) he
  · rw [support_pt, hx]
  · rw [← pt_map, ← pt_map, hp]
  · rw [pt_sq sq, pt_sq sq, he]
  · intro k; rw [eval_pt, eval_pt, hz]

lemma Chart.baseChange (sq : IsPullback i f' f j) {w : ι → X.Os (i x')}
    (hf : f.Chart (i x') w) :
    f'.Chart x' (i.mapOs x' ∘ w) :=
  chart_iff.mpr ⟨hf.coord.baseChange sq, unramCoord_baseChange sq hf.formal.unramCoord⟩

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_TangentDefs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative tangent vectors at points of a scheme

See `RingHom.Tangent` for the underlying derivations. Since we model
at a stalk, application to raw functions (`v.raw`) makes sense on the
nose. This is handy for functoriality and changing the point.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y S T : Scheme.{u}} {k : Type u} [CommRing k] [IsLocalRing k]

variable {f : X ⟶ S} {g : Y ⟶ T} {x : X.pt k} {y : Y.pt k}

namespace Tangent

lemma ext_regAt {v w : f.Tangent x}
    (h : ∀ s, X.RegAt x.support s → v.raw s = w.raw s) : v = w := by
  apply RingHom.Tangent.ext
  intro a
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact h s hs

lemma ext_raw {v w : f.Tangent x} (h : ∀ s, v.raw s = w.raw s) : v = w :=
  ext_regAt fun s _ ↦ h s

end Tangent

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Tangent
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.pt_conj _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tangent vectors and dual-number points of schemes

Also change of coefficients, compatibility with fiber products,
and finite-dimensionality.
-/

section
noncomputable section

open scoped DualNumber

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Scheme.pt DualNumber

universe u

variable {X S : Scheme.{u}} {k ℓ : Type u} [CommRing k] [CommRing ℓ]
    [IsLocalRing k] [IsLocalRing ℓ]
    {f : X ⟶ S} {x : X.pt k} {y : X.pt ℓ}

namespace Tangent

variable (v : f.Tangent x)

lemma pt_dualPt : f.pt v.dualPt = (f.pt x).map (algebraMap k _) := by
  rw [dualPt, pt_map, pt_ptOs, map_map, RingHom.Tangent.dualHom_comp,
    ← map_map, ← map_map, ← pt_ptOs, ← pt_map _ (X.ptOs _), ptOs_map_evalOs]

lemma eval_dualPt (s : X.Raw) :
    v.dualPt.eval s = (⟨x.eval s, v.raw s⟩ : k[ε]) := by
  rw [eval_def' _ _ v.support_dualPt]
  unfold dualPt
  erw [evalOs'_ptOs_map]
  rfl

lemma dualPt_injective : Function.Injective (dualPt : f.Tangent x → _) :=
  fun _ _ h ↦ RingHom.Tangent.dualHom_injective (ptOs_map_injective x.support h)

lemma exists_dualPt (d : X.pt k[ε]) (hd : d.map (red k) = x)
    (hf : f.pt d = (f.pt x).map (algebraMap k _)) :
    ∃ v : f.Tangent x, v.dualPt = d := by
  have hs : d.support = x.support := by rw [← support_map d (red k), hd]
  have h1 : (red k).comp (d.evalOs' _ hs) = x.evalOs := by
    apply ptOs_map_injective
    rw [← map_map, ptOs_map_evalOs', hd, ptOs_map_evalOs]
  have h2 : (d.evalOs' _ hs).comp (f.mapOs x.support) =
      (algebraMap k _).comp (x.evalOs.comp (f.mapOs x.support)) := by
    apply ptOs_map_injective
    rw [← map_map, ← pt_ptOs, ← pt_map, ptOs_map_evalOs', hf,
      ← map_map, ← map_map, ← pt_ptOs, ← pt_map _ (X.ptOs _), ptOs_map_evalOs]
  obtain ⟨v, hv⟩ := RingHom.Tangent.exists_dualHom _ h1 h2
  exact ⟨v, by rw [dualPt, hv, ptOs_map_evalOs']⟩

lemma zero_dualPt : (0 : f.Tangent x).dualPt = x.map (algebraMap k _) := by
  have hd : (0 : f.Tangent x).dualHom = (algebraMap k _).comp x.evalOs := by
    ext <;> simp
  rw [dualPt, hd, ← map_map, ptOs_map_evalOs]

end Tangent

open scoped TensorProduct

section square

variable {Y T : Scheme.{u}} {g : Y ⟶ T} {w : Y.pt k}

lemma dPt_dualPt (a : X ⟶ Y) (b : S ⟶ T) (h : a ≫ g = f ≫ b)
    (e : a.pt x = w) (v : f.Tangent x) :
    (a.dPt b h e v).dualPt = a.pt v.dualPt := by
  subst w
  apply eq_of_eval _ _ (by rw [Tangent.support_dualPt, support_pt, support_pt,
    Tangent.support_dualPt])
  intro s
  rw [Tangent.eval_dualPt, eval_pt, dPt_raw, eval_pt, Tangent.eval_dualPt]

lemma relD_dualPt (a : X ⟶ Y) {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (v : f.Tangent x) :
    (a.relD h hx v).dualPt = a.pt v.dualPt :=
  dPt_dualPt ..

lemma SmoothAt.surjective_relD {a : X ⟶ Y} {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (ha : a.SmoothAt x.support) :
    Function.Surjective (a.relD h hx) := by
  subst w
  intro v
  obtain ⟨d, hd, he⟩ := ha.lift (p := red k) red_surjective red_nilpotent
    (a := x) rfl v.map_red_dualPt
  have hf : f.pt d = (f.pt x).map (algebraMap k _) := by
    rw [← h, pt_comp, he, Tangent.pt_dualPt, pt_comp]
  obtain ⟨u, rfl⟩ := Tangent.exists_dualPt d hd hf
  exact ⟨u, Tangent.dualPt_injective (by rw [relD_dualPt, he])⟩

lemma vertIncl_injective (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (x : X.pt k) : Function.Injective (a.vertIncl g h x) := fun _ _ e ↦
  Tangent.ext_raw fun s ↦ by
    rw [← vertIncl_raw a g h, e, vertIncl_raw]

lemma exact_vertIncl_relD (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (hx : a.pt x = w) :
    Function.Exact (a.vertIncl g h x) (a.relD h hx) := by
  subst w
  intro v
  constructor
  · intro e
    have hd : a.pt v.dualPt = (a.pt x).map (algebraMap k _) := by
      simpa only [relD_dualPt, Tangent.zero_dualPt] using congrArg Tangent.dualPt e
    obtain ⟨t, ht⟩ := Tangent.exists_dualPt v.dualPt v.map_red_dualPt hd
    exact ⟨t, Tangent.dualPt_injective (by rw [vertIncl, dPt_dualPt, pt_id, ht])⟩
  · rintro ⟨t, rfl⟩
    exact Tangent.ext_raw fun s ↦ by simp

end square

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Rdim
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative dimension at smooth points

Here we relate the (differential) definition of `rdim` to
tangent spaces, and use tangent spaces to compute it.
-/

section

open Module
open scoped TensorProduct KaehlerDifferential

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory

universe u

variable {X S T : Scheme.{u}} {f : X ⟶ S} {g : S ⟶ T} {x : X}
variable {A : Type u} [CommRing A] [IsLocalRing A] {a : X.pt A}

lemma SmoothAt.basis_tangent (h : f.SmoothAt a.support) :
    Nonempty (Basis (Fin (f.rdim a.support)) A (f.Tangent a)) :=
  h.formal.basis_tangent h.fpAt.essFiniteType a.evalOs

lemma SmoothAt.finrank_tangent (h : f.SmoothAt a.support) :
    finrank A (f.Tangent a) = f.rdim a.support :=
  h.formal.finrank_tangent h.fpAt.essFiniteType a.evalOs

lemma EtaleAt.rdim (h : f.EtaleAt x) : f.rdim x = 0 := by
  simpa using ((chart_empty (z := Empty.elim)).mpr h).rdim

private lemma rdim_comp_support (hf : f.SmoothAt a.support) (hg : g.SmoothAt (f a.support)) :
    (f ≫ g).rdim a.support = f.rdim a.support + g.rdim (f a.support) := by
  have hg' : g.SmoothAt (f.pt a).support := by rwa [pt.support_pt]
  obtain ⟨b⟩ := hf.basis_tangent
  obtain ⟨c⟩ := hg'.basis_tangent
  have : Module.Free A (g.Tangent (f.pt a)) := Module.Free.of_basis c
  obtain ⟨l, hl⟩ := Module.projective_lifting_property _ LinearMap.id
    (hf.surjective_relD (g := g) rfl rfl)
  obtain ⟨e, _⟩ := (exact_vertIncl_relD f g rfl rfl).splitSurjectiveEquiv
    (vertIncl_injective f g _ _) ⟨l, hl⟩
  rw [← (hf.comp hg).finrank_tangent, e.finrank_eq, finrank_eq_card_basis (b.prod c)]
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pt.support_pt]

lemma SmoothAt.rdim_comp (hf : f.SmoothAt x) (hg : g.SmoothAt (f x)) :
    (f ≫ g).rdim x = f.rdim x + g.rdim (f x) := by
  rw [← pt.support_ptOs x] at hf hg ⊢
  exact rdim_comp_support hf hg

lemma rdim_comp (f : X ⟶ S) (g : S ⟶ T) [Smooth f] [Smooth g] (x : X) :
    (f ≫ g).rdim x = f.rdim x + g.rdim (f x) :=
  (f.smoothAt x).rdim_comp (g.smoothAt _)

lemma rdim_of_etale (f : X ⟶ S) [Etale f] (x : X) : f.rdim x = 0 :=
  (f.etaleAt x).rdim

end AlgebraicGeometry.Scheme.Hom
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Criterion
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smooth coordinates, charts and the tangent criterion

* Every partial coordinate system is finite and can be extended to a chart:
  `Coord.finite`, `Coord.exists_chart`. In particular a smooth morphism
  has étale coordinates locally: `SmoothAt.exists_chart`, `SmoothAt.exists_affineSpace`.
  Relative dimension is locally constant.
* At a smooth point, the coordinate property is equivalent to surjectivity
  on tangent spaces, the chart property to bijectivity. Similarly for
  smoothness and étaleness of any morphism between smooth schemes,
  `smoothAt_iff_surjective_relD`, `etaleAt_iff_bijective_relD`.
  These tests work even with points valued in a local ring.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S Y : Scheme.{u}} {f : X ⟶ S} {x : X}
  {ι : Type*} {z : ι → X.Os x}

lemma SmoothAt.eventually_rdim (h : f.SmoothAt x) :
    ∀ᶠ y in 𝓝 x, f.rdim y = f.rdim x := by
  obtain ⟨z, hz, hc⟩ := h.exists_chart_raw
  exact (hc.eventually z hz).mono fun y hy => hy.rdim.trans (Nat.card_fin _)

lemma isLocallyConstant_rdim (f : X ⟶ S) [Smooth f] :
    IsLocallyConstant f.rdim :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x => (f.smoothAt x).eventually_rdim

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MatrixApprox_PiKronecker
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite Kronecker products

Basic API for Kronecker products indexed by a finite type.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix Function

variable {ι : Type*} [Fintype ι] {μ ν κ : ι → Type*} {R S : Type*}

section
variable [CommMonoid R]

theorem piKronecker_smul (c : ι → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c i • A i) = (∏ i, c i) • piKronecker A := by
  ext
  exact Finset.prod_mul_distrib

theorem piKronecker_smul_const (c : R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c • A i) = (c ^ Fintype.card ι) • piKronecker A := by
  rw [piKronecker_smul, Finset.prod_const, Finset.card_univ]

theorem piKronecker_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : ∀ i, Matrix (μ i) (ν i) R) (f : F) :
    piKronecker (fun i => (A i).map f) = (piKronecker A).map f := by
  ext
  exact (map_prod f _ _).symm

end

section
variable [CommMonoidWithZero R]

theorem piKronecker_diagonal [∀ i, DecidableEq (μ i)] (v : ∀ i, μ i → R) :
    piKronecker (fun i => diagonal (v i)) = diagonal (piKVec v) := by
  ext
  simp only [piKronecker_apply, diagonal_apply, Fintype.prod_ite_zero, ← funext_iff,
    piKVec_apply]

end

section
variable [CommSemiring R]

variable [DecidableEq ι]

theorem piKronecker_vecMul [∀ i, Fintype (μ i)]
    (v : ∀ i, μ i → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKVec v ᵥ* piKronecker A = piKVec (fun i => v i ᵥ* A i) := by
  funext x
  exact piKVec_dotProduct v (fun i j => A i j (x i))

end

/-! ## Tensor coordinates -/

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_TensorPower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concrete tensor powers

API specializes `MatrixApprox.piKronecker` to all factors the same.

* `tmat d A`: tensor-power matrix for slots indexed by `d`.
* `tspace d V`: submodule generated by pure tensors from `V`.
* `tLie d A`: infinitesimal action as a sum of slot terms.
* `flatten`: equivalence from tensors of tensors to tensors.

See `Shared.TensorWedge` for alternating tensors, `Shared.TensorAnalysis` for calculus.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TPower

open Matrix Function MatrixApprox
export MatrixApprox (piKVec piKVec_apply)

variable {R S d β ι κ μ : Type*}

section
variable (d) [Fintype d] [CommMonoid R]

theorem tmat_transpose (A : Matrix ι κ R) :
    tmat d (Aᵀ) = (tmat d A)ᵀ := rfl

theorem tmat_smul (a : R) (A : Matrix ι κ R) :
    tmat d (a • A) = a ^ Fintype.card d • tmat d A :=
  piKronecker_smul_const a (fun _ => A)

theorem tmat_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : Matrix ι κ R) (f : F) :
    tmat d (A.map f) = (tmat d A).map f :=
  piKronecker_map (fun _ => A) f

end

variable [Fintype d]

section
variable [CommSemiring R]

theorem tmat_diagonal [DecidableEq ι] (x : ι → R) :
    tmat d (diagonal x) = diagonal (piKVec (fun _ => x)) :=
  piKronecker_diagonal _

end

end OAI.NumberTheory.Transcendence.TPower
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LogDifferential_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Logarithmic differentials over a valued field

Definitions and statement of the isometry and residue lemmas. Used to
control loss in local Jacobian inequalities when passing between fields
in the proof of Theorem A.

All valuations here may have arbitrary rank and value group; we only need
that they are trivial on the ground field of characteristic zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

lemma dlog_mem (O : ValuationSubring K) (x : K) : dlog k x ∈ logLattice k O :=
  Submodule.subset_span ⟨_, rfl⟩

lemma dlog_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlog k (x * y) = dlog k x + dlog k y := by
  rw [add_comm]
  unfold dlog
  rw [Derivation.leibniz, smul_add, smul_smul, smul_smul]
  rw [show (x * y)⁻¹ * x = y⁻¹ by rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hx, mul_one]]
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hy, mul_one]

lemma dlog_inv (x : K) : dlog k x⁻¹ = - dlog k x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [eq_neg_iff_add_eq_zero, ← dlog_mul _ (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, dlog_one]

lemma dlog_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlog k (x / y) = dlog k x - dlog k y := by
  rw [div_eq_mul_inv, dlog_mul _ hx (inv_ne_zero hy), dlog_inv, sub_eq_add_neg]

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LogDifferential_TangentExtension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extension of tangent vectors (duals to differentials)
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry

variable (k K N : Type*) [Field k] [Field K] [Field N]
    [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N]
    [Algebra.IsAlgebraic K N] [CharZero N]

open Module

lemma extendDual_dlog (f : Dual K Ω[K⁄k]) (x : K) :
    extendDual k K N f (dlog k (algebraMap K N x)) = algebraMap K N (f (dlog k x)) :=
  (exists_dual k K N f).choose_spec x

lemma extendDual_D (f : Dual K Ω[K⁄k]) (x : K) :
    extendDual k K N f (KaehlerDifferential.D k N (algebraMap K N x)) =
      algebraMap K N (f (KaehlerDifferential.D k K x)) := by
  simp only [← self_smul_dlog, map_smul, extendDual_dlog, smul_eq_mul, map_mul]

variable {k K N} {L : Type*} [Field L] [CharZero L]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L]

lemma extendDual_natural (σ : N →ₐ[K] L) (f : Dual K Ω[K⁄k]) (x : N) :
    extendDual k K L f (dlog k (σ x)) = σ (extendDual k K N f (dlog k x)) := by
  let : Algebra N L := σ.toRingHom.toAlgebra
  have : IsScalarTower K N L := .of_algebraMap_eq fun x => (σ.commutes x).symm
  have : IsScalarTower k N L := .of_algebraMap_eq fun y => by
    rw [IsScalarTower.algebraMap_apply k K N, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
  have h : ((extendDual k K L f).restrictScalars N).comp (KaehlerDifferential.map k k N L) =
      (Algebra.linearMap N L).comp (extendDual k K N f) := by
    apply dual_ext k K N
    intro y
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Algebra.linearMap_apply,
      map_dlog, ← IsScalarTower.algebraMap_apply, extendDual_dlog]
  change extendDual k K L f (dlog k (algebraMap N L x)) = _
  rw [← map_dlog]
  exact DFunLike.congr_fun h (dlog k x)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_ConjugateTensor
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor norm over conjugates

A basis of Ω on a copy of K gives a nonzero alternating form `s`
on derivations (extend them and take the determinant of values on
the basis). Tensor norm down to the invariant field by multiplying
conjugate forms, and symmetrize by summing over the group so the
result takes values in the invariant field.

The output `exists_tensor` gives a nonzero multilinear map compatible
with all bounds from log charts, allowing a different chart on each
conjugate copy for local estimates. It takes as input any data of
fields and group action; applications to arithmetic limits follow later.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Module

variable {L E I : Type} [Field L] [CharZero L] [Field E] [CharZero E]
  [Algebra L E] [FiniteDimensional L E] [Fintype I] [DecidableEq I]

local notation "T" => Derivation ℚ L L

section
open KaehlerDifferential

variable (E)

lemma extend_D (d : T) (x : L) :
    extend E d (D ℚ E (algebraMap L E x)) = algebraMap L E (d x) := by
  refine (extendDual_D ℚ _ _ d.liftKaehlerDifferential x).trans ?_
  rw [Derivation.liftKaehlerDifferential_comp_D]

lemma extend_dlog (d : T) (x : L) :
    extend E d (dlog ℚ (algebraMap L E x)) = algebraMap L E (d x / x) := by
  rw [dlog, map_smul, smul_eq_mul, extend_D, div_eq_inv_mul, map_mul, map_inv₀]

variable {E}

lemma logdet_map (σ : E →ₐ[L] E) (d : I → T) (x : I → E) :
    σ (logdet d x) = logdet d (fun j => σ (x j)) := by
  rw [logdet, σ.map_det, logdet]
  apply congrArg Matrix.det
  ext i j
  exact (extendDual_natural σ (d i).liftKaehlerDifferential (x j)).symm

end

section Determinant

variable {K : Type} [Field K] [CharZero K]

private lemma dual_expand {J : Type} [Fintype J] (b : Basis J L E) (f : Dual E Ω[E⁄ℚ]) :
    ∃ d : J → T, (∑ j, b j • extend E (d j)) = f := by
  let u := KaehlerDifferential.map ℚ ℚ L E
  let g (j : J) : Dual L Ω[L⁄ℚ] :=
    (b.coord j).comp ((f.restrictScalars L).comp u)
  let D := KaehlerDifferential.linearMapEquivDerivation ℚ L (M := L)
  refine ⟨fun j => D (g j), dual_ext ℚ L E fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (b.sum_repr _)
  rw [LinearMap.smul_apply]
  change b j * (extendDual ℚ L E (D.symm (D (g j)))) _ = _
  rw [D.symm_apply_apply, extendDual_dlog]
  rw [Algebra.smul_def, mul_comm _ (b j)]
  rw [← map_dlog]
  rfl

private lemma detect (m : MultilinearMap E (fun _ : I => Dual E Ω[E⁄ℚ]) E)
    (f : I → Dual E Ω[E⁄ℚ]) (hf : m f ≠ 0) :
    ∃ d : I → T, m (fun i => extend E (d i)) ≠ 0 := by
  by_contra! h
  let b := Module.finBasis L E
  choose d hd using fun i => dual_expand b (f i)
  apply hf
  rw [← funext hd, m.map_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [m.map_smul_univ, h (fun i => d i (r i)), smul_zero]

variable [Algebra K E]

omit [CharZero E] in
private lemma eval_det (b : Basis I K Ω[K⁄ℚ]) (P : I → Ω[K⁄ℚ] →ₗ[K] E)
    (x : I → Ω[K⁄ℚ]) :
    (Matrix.of fun i j => P i (b j)).det * algebraMap K E (b.det x) =
      (Matrix.of fun i j => P i (x j)).det := by
  rw [Basis.det_apply, (algebraMap K E).map_det, ← Matrix.det_mul]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply]
  conv_rhs => rw [← b.sum_repr (x j), map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.of_apply, map_smul, Algebra.smul_def, mul_comm]
  rfl

end Determinant

variable {K : Type} [Field K] [CharZero K]

private lemma reference (θ : K →+* E) (b : Basis I K Ω[K⁄ℚ]) :
    ∃ s : MultilinearMap L (fun _ : I => T) E, (∃ d, s d ≠ 0) ∧
      ∀ d (x : I → K), s d * θ (b.det (fun j => dlog ℚ (x j))) =
        logdet d (fun j => θ (x j)) := by
  let := θ.toAlgebra
  let u := KaehlerDifferential.map ℚ ℚ K E
  let m : MultilinearMap E (fun _ : I => Dual E Ω[E⁄ℚ]) E :=
    Matrix.detRowAlternating.toMultilinearMap.compLinearMap (fun _ =>
      LinearMap.pi fun j => LinearMap.applyₗ (u (b j)))
  refine ⟨(m.restrictScalars L).compLinearMap (fun _ => extend E), ?_, ?_⟩
  · choose f hf using fun i =>
      exists_extend_dual E ((Algebra.linearMap K E).comp (b.coord i))
    refine detect m f ?_
    change (Matrix.of fun i j => f i (u (b j))).det ≠ 0
    have : Matrix.of (fun i j => f i (u (b j))) = 1 := by
      ext i j
      rw [Matrix.of_apply, hf, LinearMap.comp_apply, Algebra.linearMap_apply]
      simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [this, Matrix.det_one]
    exact one_ne_zero
  · intro d x
    let P i := ((extend E (d i)).restrictScalars K).comp u
    refine (eval_det b P (fun j => dlog ℚ (x j))).trans (congrArg Matrix.det ?_)
    ext i j
    exact congrArg (extend E (d i)) (map_dlog ..)

variable {G : Type} [Group G] [Fintype G] [MulSemiringAction G E]

section Trace

variable (fixed : ∀ z : E, (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E))

include fixed in
omit [CharZero L] [CharZero E] [FiniteDimensional L E] in
private lemma trace : ∃ t : E →ₗ[L] L, ∀ z, algebraMap L E (t z) = ∑ g : G, g • z := by
  let f : E →ₗ[L] E := ∑ g : G, (conjugate fixed g).toLinearMap
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L E)
    (LinearMap.ker_eq_bot.mpr (algebraMap L E).injective)
  refine ⟨p.comp f, fun z => ?_⟩
  have hf : f z = ∑ g : G, g • z := LinearMap.sum_apply _ _ _
  rw [LinearMap.comp_apply, ← hf]
  have hfix (g : G) : g • f z = f z := by
    rw [hf, Finset.smul_sum]
    simp only [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => h • z)
  obtain ⟨x, hx⟩ := (fixed _).mp hfix
  rw [← hx]
  exact congrArg _ (DFunLike.congr_fun hp x)

include fixed in
omit [CharZero L] [FiniteDimensional L E] [Fintype I] [DecidableEq I] in
private lemma tensor_norm {P : Type} [AddCommGroup P] [Module L P]
    (s : MultilinearMap L (fun _ : I => P) E) (hs : ∃ d, s d ≠ 0) :
    ∃ m : MultilinearMap L (fun _ : Σ _ : G, I => P) L, m ≠ 0 ∧
      ∀ d, algebraMap L E (m d) =
        ∑ h : G, ∏ g : G, (h * g) • s (fun i => d ⟨g, i⟩) := by
  obtain ⟨t, ht⟩ := trace fixed
  let m : MultilinearMap L (fun _ : Σ _ : G, I => P) L :=
    t.compMultilinearMap ((MultilinearMap.mkPiAlgebra L G E).compMultilinearMap
      fun g => (conjugate fixed g).toLinearMap.compMultilinearMap s)
  have hm d : algebraMap L E (m d) =
      ∑ h : G, ∏ g : G, (h * g) • s (fun i => d ⟨g, i⟩) := by
    change algebraMap L E (t (∏ g : G, g • s (fun i => d ⟨g, i⟩))) = _
    rw [ht]
    simp only [Finset.smul_prod', mul_smul]
  refine ⟨m, ?_, hm⟩
  intro h
  obtain ⟨d, hd⟩ := hs
  have eq (h : G) : (∏ g : G, (h * g) • s d) = ∏ g : G, g • s d :=
    Equiv.prod_comp (Equiv.mulLeft h) (fun g => g • s d)
  have hm' := hm (fun p => d p.2)
  simp only [h, zero_apply, map_zero, eq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hm'
  refine mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Finset.prod_ne_zero_iff.mpr ?_) hm'.symm
  exact fun g _ => (map_ne_zero (conjugate fixed g)).mpr hd

end Trace

/-- Nonzero tensor on derivations over the invariant field.
For bounding its values locally, one chart suffices for each conjugate
of K, evaluated on derivations from a specified set `ball`. -/
lemma exists_tensor
    (fixed : ∀ z : E, (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E))
    (θ : G → K →+* E)
    (heq : ∀ g h x, g • θ h x = θ (g * h) x)
    (b : Basis I K Ω[K⁄ℚ])
    {A : Type} (f : A → I → K) (J : A → K)
    (hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j))) (hne : ∀ a, J a ≠ 0) :
    ∃ m : MultilinearMap L (fun _ : Σ _ : G, I => T) L, m ≠ 0 ∧
      ∀ (w : AbsoluteValue E ℝ), IsNonarchimedean w →
        ∀ (ball : Set T) (C : G → ℝ),
        (∀ g, ∃ a, ∀ d : I → T, (∀ i, d i ∈ ball) →
          w (logdet d (fun j => θ g (f a j))) ≤ Real.exp (C g) * w (θ g (J a))) →
        ∀ d, (∀ p, d p ∈ ball) → w (algebraMap L E (m d)) ≤ Real.exp (∑ g, C g) := by
  obtain ⟨s, hs, hdet⟩ := reference (L := L) (θ 1) b
  obtain ⟨m, hm, hm'⟩ := tensor_norm fixed s hs
  refine ⟨m, hm, ?_⟩
  intro w hw ball C hc d hd
  have bound (g : G) (d : I → T) (hd : ∀ i, d i ∈ ball) :
      w (g • s d) ≤ Real.exp (C g) := by
    obtain ⟨a, ha⟩ := hc g
    have heq' x : conjugate fixed g (θ 1 x) = θ g x := by
      change g • θ 1 x = _
      rw [heq, mul_one]
    have hd' := congrArg (conjugate fixed g) (hdet d (f a))
    rw [← hJ, map_mul, logdet_map] at hd'
    simp only [heq'] at hd'
    apply le_of_mul_le_mul_right _ (w.pos ((map_ne_zero (θ g)).mpr (hne a)))
    rw [← map_mul]
    exact (congrArg w hd').le.trans (ha d hd)
  rw [hm']
  refine (hw.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun h _ => ?_)
  rw [map_prod, ← Equiv.sum_comp (Equiv.mulLeft h) C, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => w.nonneg _) fun _ _ =>
    bound _ _ (fun _ => hd _)

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_EtaleOrbits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Unit orbit criterion for étale reduction
-/

section

namespace OAI.NumberTheory.Vojta.Geometry.DlogIsometry

open MulAction Polynomial

/-- If all conjugates are integral and distinct from the distinguished
root after reduction (except actual equalities), then the orbit polynomial
gives an integral relation with unit derivative. -/
theorem orbit_etale {N : Type*} [Field N] (w : AbsoluteValue N ℝ)
    (hw : IsNonarchimedean w) (K : Type*) [Field K] [Algebra K N]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G N]
    (hfix : ∀ x, (∀ g : G, g • x = x) → x ∈ Set.range (algebraMap K N))
    (a : N) (ha : ∀ g : G, w (g • a) ≤ 1)
    (hunit : ∀ g : G, a ≠ g • a → w (a - g • a) = 1) :
    ∃ p : K[X], aeval a p = 0 ∧
      (∀ i, w (algebraMap K N (p.coeff i)) ≤ 1) ∧ w (aeval a (derivative p)) = 1 := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨p, hp : p.map _ = prodXSubSMul G N a⟩ :=
    (mem_map_range (p := prodXSubSMul G N a) (algebraMap K N)).mpr (fun n =>
      hfix _ (fun g => prodXSubSMul.coeff G N a g n))
  let x := ofQuotientStabilizer G a
  have eq : prodXSubSMul G N a = ∏ g, (X - C (x g)) := rfl
  refine ⟨p, by rw [aeval_def, ← eval_map, hp, prodXSubSMul.eval], ?_, ?_⟩
  · let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
    have hx (g) : x g ∈ O := QuotientGroup.induction_on g ha
    let q : O[X] := ∏ g, (X - C (⟨x g, hx g⟩ : O))
    have hq : q.map (algebraMap O N) = prodXSubSMul G N a := by
      simp only [q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eq]
      rfl
    intro n
    rw [← coeff_map, hp, ← hq, coeff_map]
    exact (q.coeff n).property
  · rw [aeval_def, ← eval_map, ← derivative_map, hp, eq]
    let e : G ⧸ stabilizer G a := QuotientGroup.mk (1 : G)
    have he : x e = a := one_smul G a
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), he]
    simp only [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod, map_prod]
    apply Finset.prod_eq_one
    intro g hg
    have hn : g ≠ e := (Finset.mem_erase.mp hg).1
    have hn' : a ≠ x g := he ▸ ((injective_ofQuotientStabilizer G a).ne hn.symm)
    obtain ⟨h, hh : h • a = x g⟩ := ofQuotientStabilizer_mem_orbit G a g
    rw [← hh] at hn' ⊢
    exact hunit h hn'

end OAI.NumberTheory.Vojta.Geometry.DlogIsometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_MarkedPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Marking primes

For any finite list of tests, mark all finite places where their
(nonzero) values might fail to be units. Marking is done by an
ordinary squarefree integer of bounded height, hence at marked
places it has valuation exactly one in rational steps.

This lemma is used to plant a variable-uniformizer function
in a limit field, so we can read the cost in the localized
determinant estimate at limit places.
-/

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Module

variable {K : Type} [Field K] [NumberField K]
variable {I : Type}

private lemma abv_one (v : FinPlace K) {n : ℕ} (h : ¬ v.resPrime.val ∣ n) :
    v.abv n = 1 := by
  refine le_antisymm (v.isNonarchimedean.apply_natCast_le_one)
    (le_of_not_gt fun hv => h ?_)
  rw [← v.natCast_mem, ← v.abv_lt_one_iff, NumberField.RingOfIntegers.coe_eq_algebraMap,
    map_natCast]
  exact hv

private lemma marks_of_denom {x : I → K} {D : ℕ} (hd : 0 < D)
    (h : ∀ j, IsIntegral ℤ (D * Sum.elim x (fun i => (x i)⁻¹) j)) :
    Marks (∏ p ∈ D.primeFactors, p) x := by
  intro v
  by_cases hv : v.resPrime.val ∣ D
  · right
    rw [Nat.cast_prod, map_prod]
    rw [Finset.prod_eq_single_of_mem _ (Nat.mem_primeFactors.mpr
      ⟨v.resPrime.property, hv, hd.ne'⟩)]
    · exact v.abv_resPrime
    · intro q hq hne
      exact abv_one v fun e => hne ((Nat.prime_dvd_prime_iff_eq v.resPrime.property
        (Nat.prime_of_mem_primeFactors hq)).mp e).symm
  left
  refine ⟨abv_one v (fun e => hv (dvd_trans e (Nat.prod_primeFactors_dvd D))), ?_⟩
  intro i hi
  have h' j := (FinPlace.isIntegral_iff _).mp (h j) v
  simp only [map_mul, abv_one v hv, one_mul] at h'
  refine le_antisymm (h' (.inl i)) ?_
  have h'' : v.abv ((x i)⁻¹) ≤ 1 := h' (.inr i)
  rwa [map_inv₀, inv_le_one_iff₀, or_iff_right (v.abv.pos hi).not_ge] at h''

lemma exists_marker [Fintype I] (x : I → K) :
    ∃ r, 0 < r ∧ Marks r x ∧
      height (r : K) ≤ finrank ℚ K * (2 * ∑ i, height (x i)) := by
  let y := Sum.elim x (fun i => (x i)⁻¹)
  obtain ⟨D, hd, hd₁, hd₂⟩ := Place.exists_denominator y (Set.finite_range _)
  let r := ∏ p ∈ D.primeFactors, p
  have hr : 0 < r := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd D) hd
  refine ⟨r, hr, marks_of_denom hd hd₂, ?_⟩
  have hr₁ : 1 ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
  have hr₂ : (r : ℝ) ≤ D :=
    Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd D))
  rw [← Int.cast_natCast r, height_intCast, Int.norm_natCast, max_eq_right hr₁]
  refine ((Real.log_le_iff_le_exp (zero_lt_one.trans_le hr₁)).mpr (hr₂.trans hd₁)).trans ?_
  rw [← div_le_iff₀' (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := K))),
    ← affineHeight_eq (Set.finite_range _)]
  refine (affineHeight_le_sum y).trans_eq ?_
  rw [Fintype.sum_sum_type, two_mul]
  simp only [y, Sum.elim_inl, Sum.elim_inr, height_inv]

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Ultrafield_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ultraproduct of varying fields

The arithmetic stages use limits of sequences of points. This file only packages
their fields (and the fields of models/conjugates) into ultraproducts. Equality
is literal eventual equality; this is not a metric ultraproduct.
The ultraproduct machinery is available more generally for commutative rings.

For a constant field one could equally use mathlib's `Filter.Germ`; the explicit
bridge is `Ultrafield.germEquiv` below.
-/

noncomputable section
open Filter
namespace OAI.NumberTheory.Vojta.Geometry
variable {ι : Type*} (u : Ultrafilter ι) (F : ι → Type*) [∀ i, CommRing (F i)]

section

namespace Ultrafield

variable {u F}

lemma mk_eq_iff {x : ∀ i, F i} {y : Ultrafield u F} :
    mk x = y ↔ ∀ᶠ i in u, x i = rep y i := by
  rw [← mk_eq_mk, mk_rep]

end Ultrafield

end

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_Ramification
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two finite-place costs

* `penalty` counts at most one step when coordinates aren't all units.
* `ram` counts (ramification index minus one) steps. Summed with
  local weights, it fits under the log root discriminant.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Filter Function Module

variable {K : Type} [Field K] [NumberField K]

section

lemma step_fin (v : FinPlace K) :
    step v.place = Real.log (v.resPrime.val : ℝ) / v.e := rfl

lemma step_eq_log (v : FinPlace K) :
    step v.place = Real.log v.step := by
  rw [step_fin, ← v.step_pow_e, Real.log_pow]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast v.e_pos.ne')

lemma step_fin_pos (v : FinPlace K) : 0 < step v.place := by
  rw [step_eq_log]
  exact Real.log_pos v.one_lt_step

lemma step_nonneg : ∀ v : Place K, 0 ≤ step v
  | .fin v => (step_fin_pos v).le
  | .inf _ => le_rfl

section Penalty

variable {I A : Type}

lemma penalty_nonneg (v : Place K) (f : I → K) : 0 ≤ penalty v f := by
  unfold penalty
  split
  · exact le_rfl
  · exact step_nonneg v

lemma penalty_le (v : Place K) (f : I → K) : penalty v f ≤ step v := by
  unfold penalty
  split
  · exact step_nonneg v
  · exact le_rfl

lemma penalty_of_unit {v : Place K} {f : I → K} (h : ∀ i, v.abv (f i) = 1) :
    penalty v f = 0 := ite_eq_left h

lemma penalty_of_nonunit {v : Place K} {f : I → K} (h : ¬ ∀ i, v.abv (f i) = 1) :
    penalty v f = step v := ite_eq_right h

lemma finiteSupport_penalty [Finite I] [Finite A] {f : A → I → K}
    (hf : ∀ a i, f a i ≠ 0) (sel : Place K → A) :
    HasFiniteSupport (fun v => penalty v (f (sel v))) := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ a i, v.abv (f a i) = 1 :=
    eventually_all.2 fun a => eventually_all.2 fun i => Place.eventually_one (hf a i)
  exact eventually_cofinite.mp (h.mono fun v hv => penalty_of_unit (hv (sel v)))

lemma finiteSupport_log [Finite A] (f : A → K) (sel : Place K → A) :
    HasFiniteSupport (fun v : Place K => Real.log (v.abv (f (sel v)))) := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ a, Real.log (v.abv (f a)) = 0 :=
    eventually_all.2 fun a => Place.eventually_log (f a)
  exact eventually_cofinite.mp (h.mono fun v hv => hv (sel v))

end Penalty

lemma ram_nonneg : ∀ v : Place K, 0 ≤ ram v
  | .inf _ => le_rfl
  | .fin v => mul_nonneg (Nat.cast_nonneg _) (step_nonneg v.place)

lemma ram_add_step (v : FinPlace K) :
    ram v.place + step v.place = Real.log (v.resPrime.val : ℝ) := by
  change (v.e - 1 : ℕ) * step v.place + _ = _
  rw [← add_one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel v.e_pos, step_eq_log,
    ← Real.log_pow, v.step_pow_e]

end -- public

section Different

open NumberField FractionalIdeal

local notation "δ" => differentIdeal ℤ (𝓞 K)

private lemma diff_ne : (δ : FracIdeal K) ≠ 0 :=
  coeIdeal_ne_zero.2 differentIdeal_ne_bot

private lemma diff_le (v : FinPlace K) : δ ≤ v.asIdeal ^ (v.e - 1) := by
  have hp := Ideal.under_ne_bot ℤ v.ne_bot
  apply Ideal.dvd_iff_le.1
  apply pow_sub_one_dvd_differentIdeal ℤ _ _ hp
  rw [Ideal.dvd_iff_le, FinPlace.e, ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ hp]
  exact Ideal.le_pow_ramificationIdx'

private lemma ram_le (v : FinPlace K) : ram v.place ≤ -Real.log (v.radius δ) := by
  have hd := Real.log_le_log (v.radius_pos diff_ne)
    (v.radius_mono ((coeIdeal_le_coeIdeal K).mpr (diff_le v)))
  have hn : (v.asIdeal : FracIdeal K) ≠ 0 := coeIdeal_ne_zero.2 v.ne_bot
  rw [coeIdeal_pow, map_pow, Real.log_pow, v.radius_eq hn, count_self, zpow_neg, zpow_one,
    Real.log_inv, mul_neg, ← step_eq_log] at hd
  exact (neg_neg _).symm.le.trans (neg_le_neg hd)

private lemma ram_zero_cofinite :
    ∀ᶠ v : FinPlace K in cofinite, ram v.place = 0 := by
  filter_upwards [FinPlace.eventually_radius (diff_ne (K := K))] with v hv
  exact le_antisymm (by simpa only [hv, Real.log_one, neg_zero] using ram_le v)
    (ram_nonneg _)

lemma finiteSupport_ram : HasFiniteSupport (ram (K := K)) :=
  eventually_cofinite.mp (Place.eventually_iff_fin.mpr ram_zero_cofinite)

lemma ram_sum_le :
    ∑ᶠ v : Place K, v.weight * ram v ≤ Real.log |discr K| / finrank ℚ K := by
  have hf : HasFiniteSupport (fun v : Place K => v.weight * ram v) :=
    finiteSupport_ram.mul_right _
  rw [Place.finsum_split hf, Finset.sum_eq_zero (fun _ _ => mul_zero _), zero_add]
  have hd := FinPlace.log_absNorm (diff_ne (K := K))
  rw [coeIdeal_absNorm, absNorm_differentIdeal K, Rat.cast_natCast, Nat.cast_natAbs,
    Int.cast_abs] at hd
  rw [hd, div_eq_mul_inv, finsum_mul]
  apply finsum_le_finsum'
  · exact eventually_cofinite.mp <| ram_zero_cofinite.mono fun v hv => mul_eq_zero_of_right _ hv
  · apply eventually_cofinite.mp
    filter_upwards [FinPlace.eventually_radius (diff_ne (K := K))] with v hv
    simp only [hv, Real.log_one, mul_zero, neg_zero, zero_mul]
  · intro v
    refine (mul_le_mul_of_nonneg_left (ram_le v) v.place.weight_pos.le).trans_eq ?_
    rw [Place.weight, div_mul_eq_mul_div, mul_neg, div_eq_mul_inv]
    rfl

end Different

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticLimit_Density
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.ExtensionDatum.mk_red
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic limit API: density and step prices
-/

section
noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

variable {ι : Type} {u : Ultrafilter ι}

namespace Controlled
variable {α : ι → Type} {ρ c d : (Σ i, α i) → ℝ}

lemma mono (hc : Controlled u ρ c)
    (h : ∀ᶠ i in u, ∀ x, |d ⟨i, x⟩| ≤ |c ⟨i, x⟩|) :
    Controlled u ρ d := by
  obtain ⟨C, nC, hC⟩ := hc
  exact ⟨C, nC, (h.and hC).mono fun _ hi x ↦ (hi.1 x).trans (hi.2 x)⟩

lemma abs (hc : Controlled u ρ c) : Controlled u ρ (fun z ↦ |c z|) :=
  hc.mono (by simp)

lemma neg (hc : Controlled u ρ c) : Controlled u ρ (fun z ↦ - c z) :=
  hc.mono (by simp)

lemma add (hc : Controlled u ρ c) (hd : Controlled u ρ d) :
    Controlled u ρ (fun z ↦ c z + d z) := by
  obtain ⟨C, nC, hC⟩ := hc
  obtain ⟨D, nD, hD⟩ := hd
  refine ⟨C + D, add_nonneg nC nD, ?_⟩
  filter_upwards [hC, hD] with i hc hd x
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (hc _) (hd _))

lemma sub (hc : Controlled u ρ c) (hd : Controlled u ρ d) :
    Controlled u ρ (fun z ↦ c z - d z) := by
  simpa only [sub_eq_add_neg] using hc.add hd.neg

variable {J : Type*} [Fintype J] {f : J → (Σ i, α i) → ℝ}

lemma sum (hf : ∀ j, Controlled u ρ (f j)) : Controlled u ρ (fun z ↦ ∑ j, f j z) := by
  choose C nC hC using hf
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ ↦ nC j), ?_⟩
  filter_upwards [eventually_all.mpr hC] with i hi x
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ ↦ hi j x)

/-- Domination by any one of a finite family at each point. -/
lemma cases (hf : ∀ j, Controlled u ρ (f j))
    (h : ∀ᶠ i in u, ∀ x, d ⟨i, x⟩ = 0 ∨ ∃ j, |d ⟨i, x⟩| ≤ |f j ⟨i, x⟩|) :
    Controlled u ρ d := by
  apply (sum fun j ↦ (hf j).abs).mono
  filter_upwards [h] with i hi x
  rcases hi x with hz|⟨j, hj⟩
  · rw [hz, abs_zero]
    exact abs_nonneg _
  · exact hj.trans ((Finset.single_le_sum (f := fun j ↦ |f j ⟨i, x⟩|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (le_abs_self _))

lemma select (hf : ∀ j, Controlled u ρ (f j)) (g : (Σ i, α i) → J) :
    Controlled u ρ (fun z ↦ f (g z) z) :=
  cases hf (Eventually.of_forall fun _ _ ↦ Or.inr ⟨_, le_rfl⟩)

lemma iSup [Nonempty J] (hf : ∀ j, Controlled u ρ (f j)) :
    Controlled u ρ (fun z ↦ ⨆ j, f j z) := by
  apply cases hf
  exact Eventually.of_forall fun i x ↦ Or.inr
    ((exists_eq_ciSup_of_finite (f := fun j ↦ f j ⟨i, x⟩)).imp fun j hj ↦ by rw [hj])

end Controlled

namespace Ticks

variable {d x : ℝ}

lemma le_abs_log (h : Ticks d x) (hx : 0 < x) (hne : x ≠ 1) : d ≤ |Real.log x| := by
  by_cases hd : 0 < d
  · obtain ⟨n, hn⟩ := h hd
    have h0 : n ≠ 0 := by
      rintro rfl
      exact hne (by rw [← Real.exp_log hx, hn]; simp)
    rw [hn, abs_mul, abs_of_pos hd]
    refine le_mul_of_one_le_left hd.le ?_
    exact_mod_cast show (1 : ℤ) ≤ |n| from Int.add_one_le_iff.mpr (abs_pos.mpr h0)
  · exact (le_of_not_gt hd).trans (abs_nonneg _)

end Ticks

section NumberField
variable {K : Type} [Field K] [NumberField K]

lemma step_nonneg (w : Place K) : 0 ≤ step w := by
  cases w with
  | inf _ => exact le_rfl
  | fin v => exact Real.log_nonneg (by exact_mod_cast v.resPrime.prop.one_lt.le)

lemma step_comap {L : Type} [Field L] [NumberField L] (f : K →+* L) (w : Place L) :
    step (w.comap f) = step w := by simp [step]

lemma ticks_fin (w : FinPlace K) (x : K) :
    Ticks (Real.log w.resPrime.val / w.e) (w.abv x) := by
  intro _
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have hp : 0 < (w.resPrime.val : ℝ) := by exact_mod_cast w.resPrime.prop.pos
  rw [w.abv_eq_step hx, Real.log_zpow, FinPlace.step, Real.log_rpow hp,
    mul_comm ((w.e : ℝ)⁻¹), ← div_eq_mul_inv]
  exact ⟨_, rfl⟩

lemma ticks_rat (w : Place ℚ) (x : ℚ) : Ticks (step w) (w.abv x) := by
  cases w with
  | inf _ => exact fun h ↦ (lt_irrefl (0 : ℝ) h).elim
  | fin v =>
    have he : v.e = 1 := (mul_eq_one.mp (Place.fin v).rat_deg).1
    exact (show Real.log v.resPrime.val / v.e = step (.fin v) by rw [he]; simp [step]) ▸
      ticks_fin v x

lemma ticks_ratCast (w : Place K) (x : ℚ) : Ticks (step w) (w.abv (x : K)) := by
  have h := ticks_rat (w.comap (algebraMap ℚ K)) x
  rw [step_comap, Place.abv_comap] at h
  exact h

end NumberField

variable {F : Type} [Field F] {h : ι → ℝ} {N : ι → Type}
    [∀ i, Field (N i)] [∀ i, NumberField (N i)] {φ : F →+* Ultrafield u N}
    (L : ArithmeticLimit u h N φ)

local notation "Z" => Σ i, Place (N i)

lemma step_lim {v : L.V} (hv : 0 < L.τ v) :
    Tendsto (fun z ↦ step z.2 / L.scl z) (L.spot v) (𝓝 (L.τ v)) :=
  (L.τ_lim v).resolve_right (fun h ↦ hv.ne' h.1)

lemma eventual_fin {v : L.V} (hv : 0 < L.τ v) :
    ∀ᶠ z : (Z) in L.spot v, ¬ z.2.IsInf := by
  filter_upwards [(L.step_lim hv).eventually (lt_mem_nhds hv)] with z hz h
  simp [step, show z.2.base = none from h] at hz

lemma ticks_of_limit (v : L.V) {x X} (hX : Ultrafield.mk X = φ x)
    {d : (Z) → ℝ} {t : ℝ}
    (hd : Tendsto (fun z ↦ d z / L.scl z) (L.spot v) (𝓝 t))
    (htick : ∀ᶠ z : (Z) in L.spot v, Ticks (d z) (z.2.abv (X z.1))) :
    Ticks t (L.G.abs v x) := by
  intro ht
  obtain ⟨n, hn⟩ := Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto
    ((L.val_lim v hX).div hd ht.ne') (by
      filter_upwards [hd.eventually (lt_mem_nhds ht), htick] with z hz hi
      obtain ⟨n, hn⟩ := hi ((div_pos_iff_of_pos_right (L.scl_pos z)).mp hz)
      exact ⟨n, (eq_div_iff hz.ne').mpr (by dsimp only; rw [hn, mul_div_assoc])⟩)
  exact ⟨n, (div_eq_iff ht.ne').mp hn.symm⟩

lemma ticks_rational {K : Type} [Field K] {σ : K →+* F}
    (hσ : RationalImage u φ σ) (v : L.V) (x : K) :
    Ticks (L.τ v) (L.G.abs v (σ x)) := by
  obtain ⟨X, hX⟩ := hσ x
  exact fun ht ↦ L.ticks_of_limit v hX (d := fun z ↦ step z.2) (L.step_lim ht)
    (Eventually.of_forall fun _ ↦ ticks_ratCast _ _) ht

lemma eventual_pos (v : L.V) {x X} (hX : Ultrafield.mk X = φ x) (hx : x ≠ 0) :
    ∀ᶠ z : (Z) in L.spot v, 0 < z.2.abv (X z.1) :=
  ((L.proj v).eventually (Ultrafield.mk_ne_zero.mp
    (hX ▸ (map_ne_zero φ).mpr hx))).mono fun z hz ↦ z.2.abv.pos hz

lemma eventual_unit_of_lt (v : L.V) {x X} (hX : Ultrafield.mk X = φ x) (hx : x ≠ 0)
    {d : (Z) → ℝ} {t : ℝ}
    (ht : |Real.log (L.G.abs v x)| < t)
    (hd : ∀ᶠ z in L.spot v, t ≤ d z / L.scl z)
    (htick : ∀ᶠ z in L.spot v, Ticks (d z) (z.2.abv (X z.1))) :
    ∀ᶠ z : (Z) in L.spot v, z.2.abv (X z.1) = 1 := by
  filter_upwards [L.eventual_pos v hX hx, hd, htick,
    (L.val_lim v hX).abs.eventually (gt_mem_nhds ht)] with z hp hz hi h
  rw [abs_div, abs_of_pos (L.scl_pos z)] at h
  exact not_not.mp fun hn ↦ ((div_lt_div_iff_of_pos_right (L.scl_pos z)).mp
    (h.trans_le hz)).not_ge (hi.le_abs_log hp hn)

lemma eventual_nonunit (v : L.V) {x X} (hX : Ultrafield.mk X = φ x)
    (hne : L.G.abs v x ≠ 1) :
    ∀ᶠ z : (Z) in L.spot v, z.2.abv (X z.1) ≠ 1 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, Ultrafield.mk_eq_zero] at hX
    filter_upwards [(L.proj v).eventually hX] with z hz
    simp [hz]
  have hl : Real.log (L.G.abs v x) ≠ 0 :=
    fun e ↦ hne (by rw [← Real.exp_log ((L.G.abs v).pos hx), e, Real.exp_zero])
  filter_upwards [(L.val_lim v hX).eventually (compl_singleton_mem_nhds hl)] with z hz h
  exact hz (by simp [h])

lemma eventual_unit_iff (v : L.V) {x X} (hX : Ultrafield.mk X = φ x)
    {d : (Z) → ℝ} {t : ℝ}
    (hd : Tendsto (fun z ↦ d z / L.scl z) (L.spot v) (𝓝 t)) (ht : 0 < t)
    (htick : ∀ᶠ z in L.spot v, Ticks (d z) (z.2.abv (X z.1))) :
    ∀ᶠ z : (Z) in L.spot v, z.2.abv (X z.1) = 1 ↔ L.G.abs v x = 1 := by
  by_cases he : L.G.abs v x = 1
  · have hx : x ≠ 0 := by rintro rfl; simp at he
    simp only [he, iff_true]
    obtain ⟨r, rp, hr⟩ := exists_between ht
    exact L.eventual_unit_of_lt v hX hx (by simpa [he] using rp)
      (hd.eventually (le_mem_nhds hr)) htick
  · simpa only [he, iff_false] using L.eventual_nonunit v hX he

lemma total_limit {c} (hc : Controlled u L.ρ c) {g : L.V → ℝ}
    (hg : ∀ v, Tendsto (fun z ↦ c z / L.scl z) (L.spot v) (𝓝 (g v))) :
    Integrable g L.G.μ ∧
    Tendsto (fun i ↦ (∑ᶠ w : Place (N i), w.weight * c ⟨i, w⟩) / h i) u
      (𝓝 (∫ v, g v ∂L.G.μ)) := by
  obtain ⟨g', hint, hg', ht⟩ := L.integral hc
  have he : g = g' := funext fun v ↦ tendsto_nhds_unique (hg v) (hg' v)
  exact he.symm ▸ And.intro hint ht

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_GlobalCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Global cost computation

Assume failure of the arithmetic inequality, and choose bad selectors
of charts. To each conjugate copy of the function field we associate
a cost function on spots, with *negative* integral.

The cost is minus log of the Jacobian, plus a price which accounts
for ramification and nonunit coordinates, truncated at primes not
marked. The truncation ensures density domination for transfer to the
measure on spots. The local computation will show that these very costs
work at every spot.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter Module Function OAI.NumberTheory.Transcendence.Arith

section Stage

variable {K I A : Type} [Field K] [NumberField K]

lemma price_nonneg (v : Place K) (r : ℕ) (x : I → K) : 0 ≤ price v r x :=
  le_min (add_nonneg (ram_nonneg _) (penalty_nonneg _ _)) (abs_nonneg _)

private lemma price_support (r : ℕ) (x : Place K → I → K) :
    HasFiniteSupport (fun v => price v r (x v)) :=
  eventually_cofinite.mp <| (Place.eventually_log (r : K)).mono fun v hv =>
    le_antisymm ((min_le_right _ _).trans_eq (by rw [hv, abs_zero])) (price_nonneg _ _ _)

private lemma cost_le [Finite A] [Finite I] {N : Type} [Field N] [NumberField N]
    (e : K →+* N) (r : ℕ) (f : A → I → K) (hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (sel : Place K → A) :
    (∑ᶠ v : Place N, v.weight * cost r f J sel (v.comap e)) + income f J sel ≤
      Real.log |NumberField.discr K| / finrank ℚ K := by
  have hs : HasFiniteSupport (cost r f J sel) :=
    (price_support r (fun v => f (sel v))).sub (finiteSupport_log J sel)
  have hc : HasFiniteSupport (fun v : Place K => v.weight * cost r f J sel v) :=
    hs.mul_right _
  have hi : HasFiniteSupport (fun v : Place K =>
      v.weight * (Real.log (v.abv (J (sel v))) - penalty v (f (sel v)))) :=
    ((finiteSupport_log J sel).sub (finiteSupport_penalty hf sel)).mul_right _
  rw [Place.weighted_comap e hs, income, ← finsum_add_distrib hc hi]
  refine le_trans ?_ ram_sum_le
  refine finsum_le_finsum' (hc.add hi) (finiteSupport_ram.mul_right _) ?_
  intro v
  dsimp only
  rw [← mul_add, cost, sub_add_sub_cancel]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (min_le_left _ _)) v.weight_pos.le

end Stage

namespace Witness

open _root_.MeasureTheory Topology
open ArithmeticLimit (Controlled)

variable {ι K I A : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  (W : Witness u eval H x)

include W in
lemma eventual_eval_ne {y : K} (hy : y ≠ 0) :
    ∀ᶠ i in u, eval y i ≠ 0 := by
  have h : W.φ (W.θ 1 y) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero _).mpr hy)
  rw [← W.rep_θ, Ultrafield.mk_ne_zero] at h
  exact h.mono fun _ hi => (map_ne_zero _).mp hi

variable [∀ i, NumberField (F i)]

lemma abv_base (g : W.G) (z : W.Site) (y : F z.1) :
    (W.base g z).abv y = z.2.abv (W.emb g z.1 y) :=
  Place.abv_comap ..

variable {D : Type} (ℓ : ArithmeticLimit u H W.N W.φ)

variable (f : A → D → K) (J : A → K) (sel : ∀ i, Place (F i) → A)
  (g : W.G)

private lemma control [Fintype A] : Controlled u ℓ.ρ (W.charge f J sel g) := by
  unfold charge cost
  apply Controlled.sub
  · apply (ℓ.ctrl W.marker).mono
    refine .of_forall fun i v => ?_
    rw [abs_of_nonneg (price_nonneg _ _ _)]
    refine (min_le_right _ _).trans_eq ?_
    rw [abv_base, map_natCast]
  · simp_rw [abv_base]
    exact Controlled.select (fun a => ℓ.ctrl (W.rep_θ g (J a)))
      (fun z => sel z.1 (W.base g z))

private lemma charge_lim [Finite A] (v : ℓ.V) {c : ℝ}
    (hc : Tendsto (fun z => W.charge f J sel g z / ℓ.scl z) (ℓ.spot v) (𝓝 c)) :
    ∃ a, W.Pays ℓ v g (f a) (c + Real.log (ℓ.G.abs v (W.θ g (J a)))) := by
  have ha : ∃ a, ∀ᶠ z : W.Site in ℓ.spot v, sel z.1 (W.base g z) = a :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨a, ha⟩ := ha
  refine ⟨a, (hc.add (ℓ.val_lim v (W.rep_θ g (J a)))).congr' ?_⟩
  filter_upwards [ha] with z hz
  rw [charge, cost, hz, abv_base, sub_div, sub_add_cancel]

variable [Fintype A] [Finite D]

lemma negative (hf : ∀ a j, f a j ≠ 0)
    (h : Tendsto H u atTop) {ε : ℝ} (hε : 0 < ε)
    (bad : ∀ᶠ i in u, Real.log |NumberField.discr (F i)| / finrank ℚ (F i) + ε * H i <
      income (fun a j => eval (f a j) i) (fun a => eval (J a) i) (sel i)) :
    ∃ C, Integrable C ℓ.G.μ ∧ (∫ v, C v ∂ℓ.G.μ) < 0 ∧
      ∀ v, ∃ a, W.Pays ℓ v g (f a) (C v + Real.log (ℓ.G.abs v (W.θ g (J a)))) := by
  obtain ⟨C, hint, hspot, hglobal⟩ := ℓ.integral (W.control ℓ f J sel g)
  refine ⟨C, hint, ?_, fun v => W.charge_lim ℓ f J sel g v (hspot v)⟩
  have hne : ∀ᶠ i in u, ∀ a j, eval (f a j) i ≠ 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun j => W.eventual_eval_ne (hf a j)
  refine lt_of_le_of_lt ?_ (neg_lt_zero.mpr hε)
  apply le_of_tendsto hglobal
  filter_upwards [hne, bad, h.eventually (eventually_gt_atTop 0)] with i hi hb hpos
  rw [div_le_iff₀ hpos, neg_mul]
  have hcost := cost_le (W.emb g i) (W.r i) (fun a j => eval (f a j) i)
    hi (fun a => eval (J a) i) (sel i)
  exact (le_sub_iff_add_le.mpr hcost).trans <| by linarith only [hb]

end Witness

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LogDifferential_UnitCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The unit test

Consequence of the valuative residues principle: dlog of a nonzero non-unit
is not spanned integrally by dlogs of units. We choose an additive map on the
value group detecting this non-unit, by divisibility (the residue field has
characteristic zero).
-/

section

namespace OAI.NumberTheory.Vojta.Geometry

namespace Dlog

variable {K κ : Type} [Field K] [Field κ] {O : ValuationSubring K}

lemma val_eq_one_iff (x : K) (hx : x ≠ 0) :
    O.valuation x = 1 ↔ x ∈ O ∧ x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀]
  have h : 0 < O.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  rw [inv_le_one₀ h, le_antisymm_iff.symm]

private lemma factor {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [CharZero κ] (f : A →+ B) (g : A →+ κ) (h : ∀ a, f a = 0 → g a = 0) :
    ∃ e : B →+ κ, ∀ a, e (f a) = g a := by
  let p := f.toIntLinearMap
  let q := p.ker.liftQ g.toIntLinearMap (fun a ha => h a ha)
  have : Module.Injective ℤ κ := (Module.Baer.of_divisible κ).injective
  obtain ⟨e, he⟩ := Module.Injective.out
    (p.range.subtype ∘ₗ p.quotKerEquivRange.toLinearMap)
    (p.range.subtype_injective.comp p.quotKerEquivRange.injective) q
  refine ⟨e.toAddMonoidHom, fun a => ?_⟩
  exact he (p.ker.mkQ a)

open Additive in
lemma order_extend {A : Type} [AddCommGroup A] [CharZero κ]
    (f : A →+ Additive Kˣ) (g : A →+ κ)
    (h : ∀ a, O.valuation ((toMul (f a) : Kˣ) : K) = 1 → g a = 0) :
    ∃ ord, OrderMap O ord ∧ ∀ a, ord ↑(toMul (f a)) = g a := by
  classical
  let v := MonoidHom.toAdditive (Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom)
  obtain ⟨e, he⟩ := factor (v.comp f) g (by
    intro a ha
    exact h a (congrArg (fun x => ((toMul x : O.ValueGroupˣ) : O.ValueGroup)) ha))
  let ord (x : K) := if hx : x = 0 then (0 : κ) else e (v (ofMul (Units.mk0 x hx)))
  refine ⟨ord, ⟨?_, ?_⟩, ?_⟩
  · intro x hx hx'
    unfold ord
    split
    · rfl
    · rename_i hx0
      have h0 : v (ofMul (Units.mk0 x hx0)) = 0 :=
        toMul.injective <| Units.ext <| (val_eq_one_iff x hx0).mpr ⟨hx, hx'⟩
      rw [h0, map_zero]
  · intro x y hx hy
    unfold ord
    rw [dite_eq_right (mul_ne_zero hx hy), dite_eq_right hx, dite_eq_right hy,
      Units.mk0_mul, ofMul_mul, map_add, map_add]
  · intro a
    unfold ord
    rw [dite_eq_right (Units.ne_zero _), Units.mk0_val]
    exact he a

open Additive in
lemma exists_order_one (κ : Type) [Field κ] [CharZero κ] (x : K)
    (hn : ¬ (x ∈ O ∧ x⁻¹ ∈ O)) :
    ∃ ord : K → κ, OrderMap O ord ∧ ord x = 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, inv_zero] at hn
    exact hn ⟨O.zero_mem, O.zero_mem⟩
  let u := Units.mk0 x hx
  let f : ℤ →+ Additive Kˣ :=
    { toFun := fun n => ofMul (u ^ n)
      map_zero' := by simp
      map_add' := by simp [zpow_add] }
  have hpos : 0 < O.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  have hinj : Function.Injective (fun n : ℤ => O.valuation x ^ n) := by
    rcases lt_or_gt_of_ne (mt ((val_eq_one_iff x hx).mp) hn) with h|h
    · exact (zpow_right_strictAnti₀ hpos h).injective
    · exact (zpow_right_strictMono₀ h).injective
  obtain ⟨ord, hm, ho⟩ := order_extend (O := O) f (Int.castAddHom κ) (by
    intro n hn
    change O.valuation ↑(u ^ n) = 1 at hn
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀] at hn
    have he : n = 0 := hinj (hn.trans (zpow_zero _).symm)
    rw [he, map_zero])
  refine ⟨ord, hm, ?_⟩
  have : ord ↑(u ^ (1 : ℤ)) = (1 : ℤ) := ho 1
  rwa [zpow_one, Int.cast_one] at this

lemma residue_char_zero (k : Type) [Field k] [CharZero k] [Algebra k K]
    (hk : ∀ x, algebraMap k K x ∈ O) (red : O →+* κ) : CharZero κ := by
  let f := red.comp ((algebraMap k K).codRestrict O hk)
  constructor
  intro a b h
  exact Nat.cast_injective (R := k) (f.injective (by rwa [map_natCast, map_natCast]))

end Dlog

lemma DlogIsometry.unit (h : DlogIsometry) (k : Type) {K : Type}
    [Field k] [CharZero k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O) (x : K)
    (hx : dlog k x ∈ Submodule.span O (dlog k '' {y : K | y ∈ O ∧ y⁻¹ ∈ O})) :
    x ∈ O ∧ x⁻¹ ∈ O := by
  by_contra hn
  let red := IsLocalRing.residue O
  have := Dlog.residue_char_zero k hk red
  obtain ⟨ord, hm, ho⟩ := Dlog.exists_order_one (IsLocalRing.ResidueField O) x hn
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp hx
  have he := h.residue k O hk red ord hm.vanishes hm.mul
    (ι := Option t) Finset.univ (Option.elim · (-1) c) (Option.elim · x Subtype.val) (by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, neg_smul, one_smul,
        hc, neg_add_cancel])
  have hz (i : t) : ord i = 0 :=
    hm.vanishes _ (ht i.property).1 (ht i.property).2
  simp [Fintype.sum_option, hz, ho] at he

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_LocalDeterminant
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local determinant bound under algebraic extension

When applying the tangent slope bound to points over extensions of the
base field we encounter a loss from ramification. This is at most a
rank-one loss on the matrix of log derivatives, controlled by the value
of a base uniformizer in the GloballyValuedField limit. If the functions evaluated are
units, we save strictly: afterwards the value-group step gives the
correct discriminant cost with coefficient **one**.
-/

section

open KaehlerDifferential

namespace OAI.NumberTheory.Vojta.Geometry.DlogIsometry

variable {N : Type} [Field N] {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : AbsoluteValue N ℝ) (hw : IsNonarchimedean w)

include hw

private theorem det_integral (M : Matrix ι ι N) (h : ∀ i j, w (M i j) ≤ 1) :
    w M.det ≤ 1 ∧ (∀ i, (∀ j, w (M i j) < 1) → w M.det < 1) := by
  let v := OAI.NumberTheory.Transcendence.Gauss.toValuation w hw
  let O := v.valuationSubring
  let A : Matrix ι ι O := Matrix.of fun i j => ⟨M i j, h i j⟩
  let red := IsLocalRing.residue O
  have zero (x : O) : red x = 0 ↔ w x < 1 :=
    (IsLocalRing.residue_eq_zero_iff x).trans (Valuation.mem_maximalIdeal_iff N v)
  have he : (A.det : N) = M.det := (algebraMap O N).map_det A
  rw [← he]
  refine ⟨A.det.property, fun i hi => ?_⟩
  rw [← zero, red.map_det]
  exact Matrix.det_eq_zero_of_row_eq_zero i (fun j => (zero (A i j)).mpr (hi j))

private theorem det_rank_one
    (M : Matrix ι ι N) (d c : ι → N) (t : N) (ht : 0 < w t) (hlt : w t < 1)
    (hd : ∀ i, w (d i) ≤ 1) (hc : ∀ j, w (c j) ≤ 1)
    (hM : ∀ i j, w (M i j - c j * (t⁻¹ * d i)) ≤ 1) :
    w M.det ≤ (w t)⁻¹ ∧ ((∀ j, w (c j) < 1) → w M.det < (w t)⁻¹) := by
  have ht0 : t ≠ 0 := fun h => (ne_of_gt ht) (by rw [h, map_zero])
  let A := Matrix.of fun i j => M i j - c j * (t⁻¹ * d i)
  let B := Matrix.of fun i (_ : Unit) => -d i
  let C := Matrix.of fun (_ : Unit) j => c j
  let T := Matrix.of fun (_ _ : Unit) => t
  let : Invertible T := {
    invOf := Matrix.of fun _ _ => t⁻¹
    invOf_mul_self := by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, T, ht0]
    mul_invOf_self := by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, T, ht0]
  }
  have he : A - B * ⅟ T * C = M := by
    rw [show ⅟ T = Matrix.of (fun _ _ => t⁻¹) from rfl]
    ext i j
    simp [Matrix.mul_apply, A, B, C, mul_comm]
  have h := det_integral w hw (Matrix.fromBlocks A B C T) (by
    rintro (i|i) (j|j)
    · exact hM i j
    · change w (-d i) ≤ _
      rw [w.map_neg]
      exact hd _
    · exact hc _
    · exact hlt.le)
  have ht' : T.det = t := Matrix.det_unique T
  rw [Matrix.det_fromBlocks₂₂, ht', he, map_mul] at h
  rw [← one_div, le_div_iff₀' ht, lt_div_iff₀' ht]
  refine ⟨h.1, fun hstrict => h.2 (.inr ()) ?_⟩
  rintro (j|j)
  · exact hstrict _
  · exact hlt

variable {k : Type} [Field k] [Algebra k N]

private theorem bound_span (f : Ω[N⁄k] →ₗ[N] N) (S : Set Ω[N⁄k])
    (hf : ∀ v ∈ S, w (f v) ≤ 1) {v : Ω[N⁄k]}
    (hv : v ∈ Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring S) :
    w (f v) ≤ 1 := by
  induction hv using Submodule.span_induction with
  | mem x h => exact hf x h
  | zero => simp
  | add _ _ _ _ ha hb =>
    rw [map_add]
    exact (hw _ _).trans (max_le ha hb)
  | smul a _ _ hx =>
    rw [← IsScalarTower.algebraMap_smul N, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (w.nonneg _) a.property).trans hx

variable (K : Type) [Field K] [Algebra k K] [Algebra K N] [IsScalarTower k K N]
    [CharZero N] [Algebra.IsAlgebraic K N]

private theorem mem_span (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1) (y : N) :
    dlog k y ∈ Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
      (Set.range (fun x => dlog k (algebraMap K N x))) := by
  have : CharZero k := CharZero.of_module N
  exact h.restrict k K _ hk _ (dlog_mem k _ _) (by rw [span_dlog_of_algebraic]; trivial)

/-- If the restrictions respect the dlog bound, so do the extensions. -/
theorem det_log (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (f i (dlog k (algebraMap K N x))) ≤ 1)
    (a : ι → N) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ 1 := by
  exact (det_integral w hw _ fun i j =>
    bound_span w hw _ _
      (by rintro _ ⟨x, rfl⟩; exact hf _ _) (mem_span w hw K h hk (a j))).1

omit hw [CharZero N] in
private theorem dlog_zpow_aux {x : N} (hx : x ≠ 0) (n : ℤ) :
    dlog k (x ^ n) = n • dlog k x := by
  unfold dlog
  rw [Derivation.leibniz_zpow, smul_comm _ n, smul_smul, zpow_sub₀ hx, zpow_one,
    div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hx), one_mul]

private theorem split_pole (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (π : K) (hπ : 0 < w (algebraMap K N π)) (hlt : w (algebraMap K N π) < 1)
    (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, w (algebraMap K N x) = w (algebraMap K N π) ^ n)
    (y : N) :
    ∃ c : N, w c ≤ 1 ∧ (w y = 1 → w c < 1) ∧
      dlog k y - c • dlog k (algebraMap K N π) ∈
        Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
          ((fun x => dlog k (algebraMap K N x)) '' {x | w (algebraMap K N x) = 1}) := by
  let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
  let e := algebraMap K N
  let S := Submodule.span O ((fun x => dlog k (e x)) '' {x | w (e x) = 1})
  have h0 : e π ≠ 0 := (map_ne_zero w).mp hπ.ne'
  have hy : dlog k y ∈ S ⊔ Submodule.span O {dlog k (e π)} := by
    refine Submodule.span_le.mpr ?_ (mem_span w hw K h hk y)
    rintro _ ⟨x, rfl⟩
    change dlog k (e x) ∈ _
    by_cases hx : x = 0
    · rw [hx, map_zero, dlog_zero]; exact zero_mem _
    obtain ⟨n, hn : w (e x) = w (e π) ^ _⟩ := hd x hx
    refine Submodule.mem_sup.mpr ⟨dlog k (e (x / π ^ n)),
      Submodule.subset_span ⟨_, ?_, rfl⟩, dlog k (e π ^ n), ?_, ?_⟩
    · change w (e _) = 1
      rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, hn, div_self (zpow_ne_zero _ hπ.ne')]
    · rw [dlog_zpow_aux h0]
      exact zsmul_mem (Submodule.subset_span (Set.mem_singleton _)) _
    · rw [map_div₀, map_zpow₀, dlog_div _ ((map_ne_zero e).mpr hx) (zpow_ne_zero _ h0),
        sub_add_cancel]
  obtain ⟨z, hz, u, hu, he⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hdif : dlog k y - (c : N) • dlog k (e π) ∈ S := by
    rw [← he, show (c : N) = algebraMap O N c from rfl, IsScalarTower.algebraMap_smul,
      add_sub_cancel_right]
    exact hz
  refine ⟨c, c.property, fun hy1 => ?_, hdif⟩
  by_contra! hge
  have hc : w (c : N) = 1 := le_antisymm c.property hge
  have hc0 : (c : N) ≠ 0 := (map_ne_zero w).mp (hc ▸ one_ne_zero)
  let U := Submodule.span O (dlog k '' {y : N | y ∈ O ∧ y⁻¹ ∈ O})
  have hgen {x : N} (hx : w x = 1) : dlog k x ∈ U :=
    Submodule.subset_span ⟨_, ⟨hx.le, (show w x⁻¹ ≤ 1 by rw [map_inv₀, hx, inv_one])⟩, rfl⟩
  have hs : S ≤ U := Submodule.span_le.mpr (by rintro _ ⟨_, ha, rfl⟩; exact hgen ha)
  have hpi : dlog k (e π) ∈ U := by
    have hm := U.sub_mem (hgen hy1) (hs hdif)
    rw [sub_sub_cancel] at hm
    let b : O := ⟨(c : N)⁻¹, show w _ ≤ 1 by rw [map_inv₀, hc, inv_one]⟩
    have hm' := U.smul_mem b hm
    rw [← IsScalarTower.algebraMap_smul N, smul_smul, show algebraMap O N b = (c : N)⁻¹ from rfl,
      inv_mul_cancel₀ hc0, one_smul] at hm'
    exact hm'
  have : CharZero k := CharZero.of_module N
  have hh : w ((algebraMap K N π)⁻¹) ≤ 1 := (h.unit k O hk _ hpi).2
  rw [map_inv₀, inv_le_one₀ hπ] at hh
  exact hlt.not_ge hh

/-- For a discrete restriction, there is a potential loss, but only in
a single direction. The inequality is strict for units. -/
theorem det_discrete (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (π : K) (hπ : 0 < w (algebraMap K N π)) (hlt : w (algebraMap K N π) < 1)
    (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, w (algebraMap K N x) = w (algebraMap K N π) ^ n)
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (algebraMap K N x) ≤ 1 → w (f i (D k N (algebraMap K N x))) ≤ 1)
    (a : ι → N) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ (w (algebraMap K N π))⁻¹ ∧
    ((∀ j, w (a j) = 1) →
      w (Matrix.of fun i j => f i (dlog k (a j))).det < (w (algebraMap K N π))⁻¹) := by
  choose c hc using (fun j => split_pole w hw K h hk π hπ hlt hd (a j))
  have hh := det_rank_one w hw (Matrix.of fun i j => f i (dlog k (a j)))
    (fun i => f i (D k N (algebraMap K N π))) c _ hπ hlt
    (fun i => hf i _ hlt.le) (fun j => (hc j).1) (by
      intro i j
      have hb := bound_span w hw (f i) _ (by
        rintro _ ⟨x, hx, rfl⟩
        change w (f i (dlog k (algebraMap K N x))) ≤ _
        change w (algebraMap K N x) = 1 at hx
        rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, hx, inv_one, one_mul]
        exact hf i x hx.le) (hc j).2.2
      simpa only [Matrix.of_apply, dlog, map_sub, map_smul, smul_eq_mul] using hb)
  exact ⟨hh.1, fun hu => hh.2 fun j => (hc j).2.1 (hu j)⟩

open Polynomial in
omit [CharZero N] [Algebra.IsAlgebraic K N] in
/-- For units that are étale over the smaller valuation ring in a
polynomial chart, there is no loss. -/
theorem det_etale
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (algebraMap K N x) ≤ 1 → w (f i (D k N (algebraMap K N x))) ≤ 1)
    (a : ι → N)
    (ha : ∀ j, w (a j) = 1)
    (het : ∀ j, ∃ p : K[X], aeval (a j) p = 0 ∧
      (∀ i, w (algebraMap K N (p.coeff i)) ≤ 1) ∧
      w (aeval (a j) (derivative p)) = 1) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ 1 := by
  refine (det_integral w hw _ ?_).1
  intro i j
  rw [Matrix.of_apply, dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, ha, inv_one, one_mul]
  obtain ⟨p, hp, hc, hd⟩ := het j
  let d := (f i).compDer (D k N)
  have h := d.apply_aeval_eq (a j) p
  rw [hp, map_zero, smul_eq_mul] at h
  change w (d (a j)) ≤ 1
  rw [← one_mul (w _), ← hd, ← map_mul, eq_neg_of_add_eq_zero_right h.symm, w.map_neg, hd]
  rw [p.as_sum_support, map_sum, map_sum, map_sum]
  let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
  change (∑ _ ∈ _, _) ∈ O
  apply sum_mem
  intro n _
  rw [Derivation.mapCoeffs_monomial, PolynomialModule.map_single, PolynomialModule.eval_single,
    smul_eq_mul]
  exact mul_mem (pow_mem (show a j ∈ O from (ha j).le) _) (hf _ _ (hc n))

end OAI.NumberTheory.Vojta.Geometry.DlogIsometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_LocalCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local computation at a spot

Apply the local dlog determinant estimates to conjugate copies
in a GloballyValuedField limit. Crucially, we use the *actual* step at an arithmetic
place to upgrade a strict determinant estimate for units to a
ramification bound; and invariance of the determinant is used to
round on the right value group (of F rather than N).

* When `τ = 0` this is the fully logarithmic case.
* When `τ > 0` and we are over unmarked primes, use étaleness
  (via unit tests).
* When `τ > 0` and we are over marked primes, there is an
  invariant uniformizer (given by the marker). This is where
  `det_discrete` applies.

In all cases we get the bound charged by the limit price;
see `Witness.spot_bound`.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter Topology OAI.NumberTheory.Transcendence.Arith

local notation "primeStep" => ArithmeticLimit.step

section Stage

variable {K I : Type} [Field K] [NumberField K]

private lemma ram_step : ∀ v : Place K, ram v + step v = primeStep v
  | .inf _ => add_zero _
  | .fin v => ram_add_step v

private lemma price_eq {v : Place K} {r : ℕ} (hm : Real.log (v.abv r) = -primeStep v)
    (x : I → K) :
    price v r x = ram v + penalty v x := by
  apply min_eq_left
  rw [hm, abs_neg, abs_of_nonneg (ArithmeticLimit.step_nonneg v), ← ram_step]
  exact add_le_add le_rfl (penalty_le _ _)

private lemma round_ram {v : Place K} {x : K} (h : Real.log (v.abv x) < primeStep v) :
    Real.log (v.abv x) ≤ ram v := by
  cases v with
  | inf _ => exact h.le
  | fin v =>
    obtain ⟨n, hn : Real.log (v.place.abv x) = n * step v.place⟩ :=
      ArithmeticLimit.ticks_fin v x (step_fin_pos v)
    rw [← ram_step, hn] at h
    rw [hn]
    let m := v.e - 1
    change (n : ℝ) * step v.place < m * step v.place + step v.place at h
    rw [← add_one_mul, mul_lt_mul_iff_left₀ (step_fin_pos v)] at h
    have : n < m + 1 := by exact_mod_cast h
    apply mul_le_mul_of_nonneg_right _ (step_nonneg _)
    exact_mod_cast Int.le_of_lt_add_one this

end Stage

namespace Witness

variable {ι K I : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  (W : Witness u eval H x)
  (ℓ : ArithmeticLimit u H W.N W.φ)
  (v : ℓ.V)

local notation "w" => GloballyValuedField.abs (ArithmeticLimit.G ℓ) v
local notation "τv" => ArithmeticLimit.τ ℓ v
local notation "embL" => algebraMap (Witness.L W) (Witness.E W)

lemma trivial_rat (q : ℚ) : w (algebraMap ℚ W.E q) ≤ 1 := by
  change w (q : W.E) ≤ 1
  rw [Rat.cast_def, map_div₀, ℓ.trivial_nat _ _ q.den_ne_zero, div_one]
  exact (ℓ.G.nonarch v).apply_intCast_le_one

private lemma ball_integral {d} (hd : d ∈ W.ball ℓ v)
    (z) (hz : w (embL z) ≤ 1) :
    w (extend W.E d (KaehlerDifferential.D ℚ W.E (embL z))) ≤ 1 := by
  rw [extend_D]
  have unit y (hy : w (embL y) = 1) : w (embL (d y)) ≤ 1 := by
    have h := hd y (Or.inr hy)
    rwa [map_div₀, map_div₀, hy, div_one] at h
  rcases hz.eq_or_lt with h|h
  · exact unit z h
  have h1 : w (embL (z + 1)) = 1 := by
    rw [map_add, map_one, (ℓ.G.nonarch v).add_eq_right_of_lt, map_one]
    rwa [map_one]
  simpa only [map_add, d.map_one_eq_zero, add_zero] using unit _ h1

private lemma test_rep (a : W.G × I ⊕ W.G × W.G × I) :
    Ultrafield.mk (fun i => tests (fun g j => W.emb g i (eval (x j) i)) a) =
      W.φ (tests (fun g j => W.θ g (x j)) a) := by
  rcases a with (⟨g, j⟩ | ⟨g, h, j⟩)
  · exact W.rep_θ _ _
  · simp only [tests, map_sub W.φ, ← W.rep_θ, ← map_sub Ultrafield.mk]
    rfl

private lemma dichotomy (hv : 0 < τv) : W.Clean ℓ v ∨ W.Marked ℓ v := by
  refine or_iff_not_imp_left.mpr ?_
  intro h
  unfold Clean at h
  push Not at h
  obtain ⟨a, hne, hbad⟩ := h
  filter_upwards [ℓ.eventual_fin hv, ℓ.eventual_pos v (W.test_rep a) hne,
    ℓ.eventual_nonunit v (W.test_rep a) hbad]
  rintro ⟨i, u⟩ hu hpos hfail
  cases u with
  | inf _ => exact False.elim (hu rfl)
  | fin u =>
    rcases W.marks i u with hm | hm
    · exact False.elim (hfail (hm.2 a ((map_ne_zero _).mp hpos.ne')))
    · rw [Place.abv_fin, hm, Real.log_inv]
      rfl

private lemma uniformizer (hv : 0 < τv) (hm : W.Marked ℓ v) :
    w (embL W.t) = Real.exp (-τv) := by
  have he : Real.log (w (embL W.t)) = -τv := by
    refine tendsto_nhds_unique (ℓ.val_lim v W.marker) ((ℓ.step_lim hv).neg.congr' ?_)
    filter_upwards [hm] with z hz
    simp only [hz, neg_div]
  have hpos : 0 < w (embL W.t) := by
    refine lt_of_le_of_ne ((w).nonneg _) (fun hw => ?_)
    rw [← hw, Real.log_zero] at he
    exact (neg_neg_of_pos hv).ne he.symm
  rw [← he, Real.exp_log hpos]

private lemma powers (hv : 0 < τv) (hm : W.Marked ℓ v)
    (z : W.L) (hz : z ≠ 0) :
    ∃ n : ℤ, w (embL z) = w (embL W.t) ^ n := by
  obtain ⟨n, hn⟩ := ℓ.ticks_rational W.rat v z hv
  refine ⟨-n, ?_⟩
  rw [W.uniformizer ℓ v hv hm]
  apply Real.log_injOn_pos ((w).pos ((map_ne_zero _).mpr hz)) (zpow_pos (Real.exp_pos _) _)
  rw [Real.log_zpow, Real.log_exp, Int.cast_neg, neg_mul_neg, hn]

variable {D : Type} (g : W.G)

section Price

variable [∀ i, NumberField (F i)] {y : D → K} {p : ℝ}

private lemma marked_price (hm : W.Marked ℓ v) :
    ∀ᶠ z : W.Site in ℓ.spot v, Real.log ((W.base g z).abv (W.r z.1)) =
      -primeStep (W.base g z) := by
  filter_upwards [hm] with z hz
  rw [abv_base, map_natCast, hz, base, ArithmeticLimit.step_comap]

private lemma pays_nonunit (hv : 0 < τv) (hm : W.Marked ℓ v)
    (hp : W.Pays ℓ v g y p) {j : D} (hj : w (W.θ g (y j)) ≠ 1) :
    p = τv := by
  refine tendsto_nhds_unique hp ((ℓ.step_lim hv).congr' ?_)
  filter_upwards [W.marked_price ℓ v g hm, ℓ.eventual_nonunit v (W.rep_θ g (y j)) hj]
    with z hz hbad
  have : ¬ ∀ i, (W.base g z).abv (eval (y i) z.1) = 1 := by
    intro he
    exact hbad ((W.abv_base g z _).symm.trans (he j))
  rw [price_eq hz, penalty_of_nonunit this, ram_step, base, ArithmeticLimit.step_comap]

/-- Upgrade a strict bound by rounding on actual value groups.
Invariance is required here under those group elements fixing the
given conjugate field. -/
private lemma pays_round (hv : 0 < τv) (hm : W.Marked ℓ v)
    (hp : W.Pays ℓ v g y p) {a : W.E}
    (ha : ∀ h : W.G, (∀ z, h • W.θ g z = W.θ g z) → h • a = a)
    (hlt : w a < Real.exp τv) :
    w a ≤ Real.exp p := by
  rcases le_or_gt (w a) 0 with h | h
  · exact h.trans (Real.exp_pos _).le
  obtain ⟨b, hb⟩ := W.rel_inv g a ha
  have hl := ℓ.val_lim v hb
  rw [← Real.log_lt_iff_lt_exp h] at hlt
  rw [← Real.log_le_iff_le_exp h]
  apply le_of_tendsto_of_tendsto hl hp
  filter_upwards [hl.eventually_lt (ℓ.step_lim hv) hlt, W.marked_price ℓ v g hm] with z hz hm'
  have hb' : Real.log ((W.base g z).abv (b z.1)) < primeStep (W.base g z) := by
    rw [abv_base, base, ArithmeticLimit.step_comap]
    exact (div_lt_div_iff_of_pos_right (ℓ.scl_pos z)).mp hz
  rw [← abv_base, price_eq hm']
  exact div_le_div_of_nonneg_right
    ((round_ram hb').trans (le_add_of_nonneg_right (penalty_nonneg _ _)))
    (ℓ.scl_pos z).le

end Price

variable [Fintype D] [DecidableEq D]

private lemma clean_bound (hc : W.Clean ℓ v) (hx : ∀ i, x i ≠ 0) (j : D → I)
    (d : D → Derivation ℚ W.L W.L) (hd : ∀ k, d k ∈ W.ball ℓ v) :
    w (logdet d (fun k => W.θ g (x (j k)))) ≤ 1 := by
  have unit h i : w (W.θ h (x i)) = 1 :=
    hc (.inl (h, i)) ((map_ne_zero _).mpr (hx i))
  apply DlogIsometry.det_etale w (ℓ.G.nonarch v) W.L _
    (fun i => W.ball_integral ℓ v (hd i)) _ (fun k => unit g (j k))
  intro k
  apply DlogIsometry.orbit_etale w (ℓ.G.nonarch v) W.L W.G (fun z => (W.fixed z).mp)
  · intro h
    rw [W.smul_θ, unit]
  · intro h
    rw [W.smul_θ]
    exact fun hne => hc (.inr (g, h * g, j k)) (sub_ne_zero.mpr hne)

variable [∀ i, NumberField (F i)]

private lemma marked_bound (h : DlogIsometry) (hv : 0 < τv) (hm : W.Marked ℓ v)
    {y : D → K} {p} (hp : W.Pays ℓ v g y p)
    (d : D → Derivation ℚ W.L W.L) (hd : ∀ k, d k ∈ W.ball ℓ v) :
    w (logdet d (fun k => W.θ g (y k))) ≤ Real.exp p := by
  have ht := W.uniformizer ℓ v hv hm
  have bounds := DlogIsometry.det_discrete w (ℓ.G.nonarch v) W.L h
    (W.trivial_rat ℓ v) W.t (by rw [ht]; exact Real.exp_pos _)
    (by rw [ht, Real.exp_lt_one_iff, neg_lt_zero]; exact hv)
    (W.powers ℓ v hv hm)
    (fun k => extend W.E (d k))
    (fun k => W.ball_integral ℓ v (hd k))
    (fun k => W.θ g (y k))
  rw [ht, Real.exp_neg, inv_inv] at bounds
  by_cases hu : ∀ k, w (W.θ g (y k)) = 1
  · refine W.pays_round ℓ v g hv hm hp ?_ (bounds.2 hu)
    intro h he
    change conjugate W.fixed h _ = _
    rw [logdet_map]
    exact congrArg (logdet d) (funext fun k => he (y k))
  · obtain ⟨k, hk⟩ := not_forall.mp hu
    rw [W.pays_nonunit ℓ v g hv hm hp hk]
    exact bounds.1

/-- The logarithmic determinant on a conjugate, evaluated on
tuples in the tangent ball, fits under the exponential of the limit price. -/
lemma spot_bound (h : DlogIsometry) (hx : ∀ i, x i ≠ 0) (j : D → I)
    {p} (hp : W.Pays ℓ v g (fun k => x (j k)) p)
    (d : D → Derivation ℚ W.L W.L) (hd : ∀ k, d k ∈ W.ball ℓ v) :
    w (logdet d (fun k => W.θ g (x (j k)))) ≤ Real.exp p := by
  have hnonneg : 1 ≤ Real.exp p :=
    Real.one_le_exp (ge_of_tendsto' hp fun z => div_nonneg (price_nonneg ..) (ℓ.scl_pos z).le)
  rcases (ℓ.τ_nonneg v).eq_or_lt with hv | hv
  · refine le_trans ?_ hnonneg
    apply DlogIsometry.det_log w (ℓ.G.nonarch v) W.L h (W.trivial_rat ℓ v)
    intro k z
    rw [extend_dlog]
    exact hd k z (Or.inl hv.symm)
  · rcases W.dichotomy ℓ v hv with hc | hm
    · exact (W.clean_bound ℓ v g hc hx j d hd).trans hnonneg
    · exact W.marked_bound ℓ v g h hv hm hp d hd

end Witness

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_GaloisUltraproduct
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois action on ultraproducts

For an indexed family N of bounded-degree normal number fields,
there's a finite group acting on the ultraproduct such that:

* every element acts by a sequence of conjugations;
* invariants come from the ultraproduct of ℚ;
* likewise for intermediate invariants (fixed field of those g
  acting trivially on a given ultraproduct of subfields).

Also record the bound on the degree of a normal closure
that we will use to obtain N in the first place.
-/

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter Module

section Closure

open IntermediateField

variable (F : Type) [Field F] [NumberField F]

private lemma bound_closure :
    finrank ℚ (normalClosure ℚ F ℂ) ≤ finrank ℚ F ^ finrank ℚ F := by
  have hr (σ : F →ₐ[ℚ] ℂ) : finrank ℚ σ.fieldRange = finrank ℚ F :=
    (AlgEquiv.ofInjectiveField σ).toLinearEquiv.finrank_eq.symm
  have hi : normalClosure ℚ F ℂ =
      ⨆ σ ∈ Finset.univ, (σ : F →ₐ[ℚ] ℂ).fieldRange := by
    simp [normalClosure]
  rw [hi]
  simpa only [hr, Finset.prod_const, Finset.card_univ, AlgHom.card] using
    OAI.NumberTheory.Transcendence.Arith.finrank_iSup_le Finset.univ (fun σ : F →ₐ[ℚ] ℂ => σ.fieldRange)

lemma exists_closure : Nonempty (Closure F) := by
  let N := normalClosure ℚ F ℂ
  let σ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have : IsNormalClosure ℚ F N :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have hn : Normal ℚ N := IsNormalClosure.normal (K := F)
  have := NumberField.of_module_finite ℚ (↥N)
  exact ⟨{
    N := N
    galois := { to_normal := hn }
    emb :=
      (σ.codRestrict N.toSubalgebra (fun x => σ.fieldRange_le_normalClosure ⟨x, rfl⟩)).toRingHom
    bound := bound_closure F
  }⟩

end Closure

variable {ι : Type} (u : Ultrafilter ι) (N : ι → Type)
  [∀ i, Field (N i)] [∀ i, NumberField (N i)]

noncomputable section

local notation "P" => galPi N

private lemma hom_apply (f : P) (x) :
    hom u N f (Ultrafield.mk x) = Ultrafield.mk (fun i => f i (x i)) :=
  Ultrafield.map_mk _ _

local notation "Raw" => MonoidHom.range (hom u N)

private lemma hom_congr {f g : P} (h : ∀ᶠ i in u, f i = g i) :
    hom u N f = hom u N g := by
  ext x
  obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective x
  rw [hom_apply, hom_apply]
  exact Ultrafield.mk_eq_mk.mpr (h.mono fun i hi => by rw [hi])

variable [∀ i, IsGalois ℚ (N i)]

private lemma finite_range {r : ℕ} (hr : ∀ i, finrank ℚ (N i) ≤ r) : Finite Raw := by
  by_contra! h
  let a (k : Fin (r + 1)) : Raw := Infinite.natEmbedding _ k
  choose f hf using fun k => (a k).property
  have : ∀ᶠ i in u, Function.Injective (fun k => f k i) := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro l
    by_cases he : k = l
    · exact .of_forall fun _ _ => he
    have hn : ¬ ∀ᶠ i in u, f k i = f l i := by
      intro h
      have hm := hom_congr u N h
      rw [hf, hf] at hm
      exact he (Fin.ext ((Infinite.natEmbedding _).injective (Subtype.ext hm)))
    rw [not_eventually, Ultrafilter.frequently_iff_eventually] at hn
    exact hn.mono fun _ h e => False.elim (h e)
  obtain ⟨i, hi⟩ := this.exists
  have h := Nat.card_le_card_of_injective _ hi
  rw [IsGalois.card_aut_eq_finrank, Nat.card_fin] at h
  exact (Nat.not_succ_le_self _ (h.trans (hr i)))

private lemma test_fixing {K F : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field F] [CharZero F] (e : F →+* K) (x : K) :
    ∃ σ : K ≃ₐ[ℚ] K, ∃ y, (∀ z, σ (e z) = e z) ∧ (σ x = x → e y = x) := by
  let T := e.toRatAlgHom.fieldRange
  by_cases hx : x ∈ T
  · obtain ⟨y, hy⟩ := hx
    exact ⟨1, y, fun _ => rfl, fun _ => hy⟩
  rw [← IsGalois.fixedField_fixingSubgroup T] at hx
  change ¬ ∀ σ : T.fixingSubgroup, σ.val x = x at hx
  obtain ⟨σ, hσ⟩ := not_forall.mp hx
  exact ⟨σ, 0, fun z => (T.mem_fixingSubgroup_iff _).mp σ.property _ ⟨z, rfl⟩,
    fun h => False.elim (hσ h)⟩

lemma exists_symmetry {r : ℕ} (hr : ∀ i, finrank ℚ (N i) ≤ r) :
    Nonempty (Symmetry u N) := by
  have := finite_range u N hr
  choose f hf using fun g : Raw => g.property
  refine ⟨{
    G := Raw
    fin := Fintype.ofFinite _
    rep := fun g i => (f g i).toAlgHom.toRingHom
    smul_mk := ?_
    inv := ?_
  }⟩
  · intro g x
    change g.val _ = _
    rw [← hf, hom_apply]
    rfl
  · intro F _ _ e x h
    obtain ⟨x, rfl⟩ := Ultrafield.mk_surjective x
    choose σ y hσ hy using fun i => test_fixing (e i) (x i)
    have hx : hom u N σ (Ultrafield.mk x) = Ultrafield.mk x := by
      refine h ⟨hom u N σ, σ, rfl⟩ (fun a => ?_)
      change hom u N σ _ = _
      obtain ⟨a, rfl⟩ := Ultrafield.mk_surjective a
      simp only [Ultrafield.map_mk, hom_apply, hσ]
    rw [hom_apply, Ultrafield.mk_eq_mk] at hx
    refine ⟨Ultrafield.mk y, ?_⟩
    rw [Ultrafield.map_mk, Ultrafield.mk_eq_mk]
    exact hx.mono hy

end

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Ultrafield_BoundedHeight
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height-bounded subfield of an ultraproduct

A scale of interest is the height of a sequence tending to infinity.
Sequences of height big-O of the given scale form a subfield.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Ultrafield

open Filter OAI.NumberTheory.Transcendence.Arith

variable {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
  [∀ i, Field (F i)] [∀ i, CharZero (F i)]

variable {H : ι → ℝ}

variable [∀ i, Algebra.IsAlgebraic ℚ (F i)]

section

lemma mem_bddHeight {h : Tendsto H u atTop} {x : Ultrafield u F} :
    x ∈ bddHeight h ↔ ∃ C, ∀ᶠ i in u, height (x.rep i) ≤ C * H i :=
  Iff.rfl

lemma mk_mem_bddHeight {h : Tendsto H u atTop} {a : ∀ i, F i} :
    mk a ∈ bddHeight h ↔ ∃ C, ∀ᶠ i in u, height (a i) ≤ C * H i :=
  cheap_mk _

end

end OAI.NumberTheory.Vojta.Geometry.Ultrafield
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_WitnessExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.ExtensionDatum.mk_red
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing the witness

Build the fields E and L and marker for a finite family of functions
at a given evaluation. See `exists_witness` at the end of the file.
-/

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]

section Stable

open IntermediateField

/-- Generate a stable subfield by conjugate embeddings and an element. -/
private lemma stable {U G : Type} [Field U] [CharZero U] [Group G] [Finite G]
    [MulSemiringAction G U] (θ : G → K →+* U)
    (hθ : ∀ g h x, g • θ h x = θ (g * h) x)
    (r : U) (hr : ∀ g : G, g • r = r)
    (B : Subfield U) (hθB : ∀ g x, θ g x ∈ B) (hrB : r ∈ B) :
    ∃ E : Subfield U, Algebra.EssFiniteType ℚ E ∧ IsInvariantSubfield G E ∧
      (∀ g x, θ g x ∈ E) ∧ r ∈ E ∧ E ≤ B := by
  let σ g := (θ g).toRatAlgHom
  let F := (⨆ g, (σ g).fieldRange) ⊔ adjoin ℚ {r}
  have hfg : F.FG := by
    refine fg_sup (fg_iSup fun g => ?_) (fg_adjoin_of_finite (Set.finite_singleton r))
    rw [← essFiniteType_iff]
    let e : K ≃ₐ[ℚ] (σ g).fieldRange := AlgEquiv.ofInjectiveField (σ g)
    exact Algebra.EssFiniteType.of_surjective e.toAlgHom e.surjective
  let E := F.toSubfield
  have hθE g x : θ g x ∈ E := by
    have : (σ g).fieldRange ≤ F := (le_iSup (fun g => (σ g).fieldRange) g).trans le_sup_left
    exact this ⟨x, rfl⟩
  have hrE : r ∈ E := by
    have : adjoin ℚ {r} ≤ F := le_sup_right
    exact this (subset_adjoin _ _ rfl)
  have least (C : Subfield U) (h : ∀ g x, θ g x ∈ C) (hc : r ∈ C) : E ≤ C := by
    have hq (q : ℚ) : algebraMap ℚ U q ∈ C := by
      change (q : U) ∈ C
      rw [← map_ratCast C.subtype]
      exact (q : C).property
    change F ≤ C.toIntermediateField hq
    refine sup_le (iSup_le fun g => ?_)
      (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hc))
    rintro _ ⟨x, rfl⟩
    exact h _ _
  refine ⟨E, essFiniteType_iff.mpr hfg, ⟨?_⟩, hθE, hrE, least B hθB hrB⟩
  intro g y hy
  refine least (E.comap (MulSemiringAction.toRingHom G U g)) ?_ ?_ hy
  · intro h x
    change g • θ h x ∈ E
    rw [hθ]
    apply hθE
  · change g • r ∈ E
    rw [hr]
    exact hrE

end Stable

variable {ι I : Type} {u : Ultrafilter ι} {H : ι → ℝ} {N : ι → Type}
  [∀ i, Field (N i)] [∀ i, NumberField (N i)]
local notation "U" => Ultrafield u N

private lemma marking {G : Type} [Finite G] [Finite I] (x : ∀ i, G → I → N i)
    {h : Tendsto H u atTop}
    (hx : ∀ g j, Ultrafield.mk (fun i => x i g j) ∈ Ultrafield.bddHeight h)
    {d : ℕ} (hd : ∀ i, Module.finrank ℚ (N i) ≤ d) :
    ∃ r : ι → ℕ, (∀ i, 0 < r i) ∧ (∀ i, Marks (r i) (tests (x i))) ∧
      Ultrafield.mk (fun i => (r i : N i)) ∈ Ultrafield.bddHeight h := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite I
  have hb a : Ultrafield.mk (fun i => tests (x i) a) ∈ Ultrafield.bddHeight h := by
    rcases a with (⟨g, j⟩ | ⟨g, g', j⟩)
    · exact hx g j
    · change Ultrafield.mk ((fun i => x i g j) - fun i => x i g' j) ∈ _
      rw [map_sub]
      exact sub_mem (hx _ _) (hx _ _)
  choose C hC using fun a => Ultrafield.mk_mem_bddHeight.mp (hb a)
  choose r hr hm hh using fun i => exists_marker (tests (x i))
  refine ⟨r, hr, hm, Ultrafield.mk_mem_bddHeight.mpr ⟨d * (2 * ∑ a, C a), ?_⟩⟩
  filter_upwards [eventually_all.mpr hC] with i hi
  refine (hh i).trans ?_
  rw [mul_assoc, mul_assoc, Finset.sum_mul]
  refine mul_le_mul (Nat.cast_le.mpr (hd i))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hi a) (by norm_num))
    ?_ (Nat.cast_nonneg _)
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => height_nonneg _)

variable {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {eval : K → ∀ i, F i}

variable (eval H)

private lemma of_data (x : I → K)
    (S : Symmetry u N) (h : Tendsto H u atTop)
    (θ : S.G → K →+* U) (hθ : ∀ g h z, g • θ h z = θ (g * h) z)
    (hB : ∀ g z, θ g z ∈ Ultrafield.bddHeight h)
    (emb : S.G → ∀ i, F i →+* N i)
    (rep : ∀ g z, Ultrafield.mk (fun i => emb g i (eval z i)) = θ g z)
    (r : ι → ℕ) (r_pos : ∀ i, 0 < r i)
    (marks : ∀ i, Marks (r i) (tests (fun g j => emb g i (eval (x j) i))))
    (hrB : Ultrafield.mk (fun i => (r i : N i)) ∈ Ultrafield.bddHeight h) :
    Nonempty (Witness u eval H x) := by
  let t : U := Ultrafield.mk (fun i => (r i : N i))
  have ht (g : S.G) : g • t = t := by simp only [t, S.smul_mk, map_natCast]
  obtain ⟨E, hfg, hact, hθE, htE, hE⟩ := stable θ hθ t ht _ hB hrB
  let L := FixedPoints.subfield S.G (↥E)
  refine ⟨{
    N := N
    G := S.G
    emb := emb
    r := r
    r_pos := r_pos
    marks := marks
    E := E
    φ := E.subtype
    small z := Ultrafield.mem_bddHeight.mp (hE z.property)
    θ g := (θ g).codRestrict E (hθE g)
    smul_θ g h z := Subtype.ext (hθ g h z)
    rep_θ := rep
    rel_inv := ?_
    L := L
    fixed z := ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
    rat := ?_
    t := ⟨⟨t, htE⟩, fun g => Subtype.ext (ht g)⟩
    marker := rfl
  }⟩
  · intro g z hz
    have hi (h : S.G) (hh : ∀ a : Ultrafield u F,
        h • Ultrafield.map (emb g) a = Ultrafield.map (emb g) a) : h • z.val = z.val := by
      refine congrArg Subtype.val (hz h fun y => Subtype.ext ?_)
      change h • θ g y = θ g y
      simpa only [Ultrafield.map_mk, rep] using hh (Ultrafield.mk (eval y))
    obtain ⟨a, ha⟩ := S.inv (emb g) z.val hi
    obtain ⟨b, rfl⟩ := Ultrafield.mk_surjective a
    exact ⟨b, (Ultrafield.map_mk _ _).symm.trans ha⟩
  · intro z
    obtain ⟨a, ha⟩ := S.inv (fun i => Rat.castHom (N i)) z.val.val
      (fun g _ => congrArg Subtype.val (z.property g))
    obtain ⟨q, rfl⟩ := Ultrafield.mk_surjective a
    exact ⟨q, (Ultrafield.map_mk _ _).symm.trans ha⟩

variable {eval H} [Finite I]

private lemma of_closure [∀ i, IsGalois ℚ (N i)] (e : ∀ i, F i →+* N i)
    {d : ℕ} (hd : ∀ i, Module.finrank ℚ (N i) ≤ d) (heval : IsEval u eval)
    (h : Tendsto H u atTop) (hb : ∀ z, ∃ C, ∀ᶠ i in u, height (eval z i) ≤ C * H i)
    (x : I → K) : Nonempty (Witness u eval H x) := by
  obtain ⟨S⟩ := exists_symmetry u N hd
  let θ₀ := (Ultrafield.map e).comp (ultrahom heval)
  let θ g := (MulSemiringAction.toRingHom S.G U g).comp θ₀
  let emb g i := (S.rep g i).comp (e i)
  have rep (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = θ g z := by
    change _ = g • Ultrafield.map e (Ultrafield.mk (eval z))
    rw [Ultrafield.map_mk, S.smul_mk]
    rfl
  have hB (g z) : θ g z ∈ Ultrafield.bddHeight h := by
    simpa only [← rep, Ultrafield.mk_mem_bddHeight, height_map] using hb z
  obtain ⟨r, hr, hm, hrB⟩ := marking (fun i g j => emb g i (eval (x j) i))
    (fun g j => (rep g (x j)).symm ▸ hB g (x j)) hd
  exact of_data _ _ x S h θ (fun g k z => (mul_smul g k (θ₀ z)).symm)
    hB emb rep r hr hm hrB

/-- Given the hypotheses on a specialization from `BoundedDegreeJacobianBound`,
and a finite family of functions, we can realize `Witness` data
(via ultraproducts and normal closures). -/
lemma exists_witness (heval : IsEval u eval)
    (hd : ∃ d, ∀ i, Module.finrank ℚ (F i) ≤ d)
    (h : Tendsto H u atTop) (hb : ∀ z, ∃ C, ∀ᶠ i in u, height (eval z i) ≤ C * H i)
    (x : I → K) : Nonempty (Witness u eval H x) := by
  obtain ⟨d, hd⟩ := hd
  let c i := (exists_closure (F i)).some
  refine of_closure (fun i => (c i).emb) (d := d ^ d) (fun i => ?_) heval h hb x
  exact (c i).bound.trans <| (Nat.pow_le_pow_left (hd i) _).trans
    (Nat.pow_le_pow_right (Module.finrank_pos.trans_le (hd i)) (hd i))

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_BoundedDegree
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic Jacobian estimate in bounded degree

Final deduction: use the conjugacy data to produce an arithmetic limit,
apply the slope tensor bound over the invariant field to the tensor norm
of a differential, and compare the local and global computations.
-/

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter _root_.MeasureTheory Module OAI.NumberTheory.Transcendence.Arith

section Dimension

variable (L E : Type) [Field L] [Field E] [CharZero L] [CharZero E]
    [Algebra L E] [FiniteDimensional L E] [Algebra.EssFiniteType ℚ E]
open IntermediateField

private lemma countable : Countable E := by
  obtain ⟨s, hs⟩ := fg_top ℚ E
  have ht := cardinalMk_adjoin_le ℚ (s : Set E)
  rw [hs, Cardinal.mk_congr topEquiv.toEquiv] at ht
  exact Cardinal.mk_le_aleph0_iff.mp (ht.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

include E in
private lemma finite_der : FiniteDimensional L (Derivation ℚ L L) := by
  have : FiniteDimensional L (Dual E Ω[E⁄ℚ]) := Module.Finite.trans E _
  refine FiniteDimensional.of_injective (extend (L := L) E) ?_
  intro d d' h
  apply DFunLike.ext
  intro x
  apply (algebraMap L E).injective
  rw [← extend_D, ← extend_D, h]

end Dimension

private lemma no_bad {ι : Type} {A : ι → Type} [∀ i, Nonempty (A i)] {u : Ultrafilter ι}
    {f : ∀ i, A i → ℝ} {B : ι → ℝ}
    (h : ∀ a : ∀ i, A i, ¬ ∀ᶠ i in u, B i < f i (a i)) :
    ∀ᶠ i in u, ∀ x, f i x ≤ B i := by
  by_contra bad
  rw [not_eventually, Ultrafilter.frequently_iff_eventually] at bad
  push Not at bad
  exact h (fun i => Classical.epsilon fun x => B i < f i x)
    (bad.mono fun _ => Classical.epsilon_spec)

theorem boundedDegreeJacobianBound (hiso : DlogIsometry) (hlim : ArithmeticLimitTheorem)
    (htensor : TensorBound) : BoundedDegreeJacobianBound := by
  intro ι K F _ _ _ _ _ u eval heval hdeg H hH hsmall I _ _ b A _ _ f hf J hJ hn ε hε
  apply no_bad
  intro sel bad
  -- Compile the data, take the GloballyValuedField limit and restrict to the invariant field.
  obtain ⟨W⟩ := exists_witness heval hdeg hH hsmall (fun p : A × I => f p.1 p.2)
  have := countable W.E
  have : Countable W.L := (algebraMap W.L W.E).injective.countable
  have := finite_der W.L W.E
  obtain ⟨ℓ, hj⟩ := hlim u H W.N W.φ hH W.small
  obtain ⟨steps, jac⟩ := hj (algebraMap W.L W.E) W.rat
  let G := ArithmeticLimit.restrict ℓ.G (algebraMap W.L W.E)
  have triv v q : G.abs v (algebraMap ℚ W.L q) ≤ 1 := by
    change ℓ.G.abs v (algebraMap W.L W.E _) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    exact W.trivial_rat ℓ v q
  obtain ⟨m, hm, localBound⟩ := exists_tensor W.fixed W.θ W.smul_θ b f J hJ hn
  -- Every conjugate has a cost of negative integral.
  choose C hint hneg hpays using fun g => W.negative ℓ f J sel g hf hH hε bad
  have neg : (∫ v, ∑ g, C g v ∂ℓ.G.μ) < 0 := by
    rw [integral_finsetSum _ (fun g _ => hint g)]
    exact Finset.sum_neg (fun g _ => hneg g) Finset.univ_nonempty
  -- But their sum bounds our tensor locally, contradicting TensorBound.
  refine neg.not_ge (htensor W.L ℓ.V ℚ G ℓ.τ (.of_forall triv) steps jac _ m hm _
    (integrable_finsetSum _ (fun g _ => hint g)) (.of_forall fun v => ?_))
  refine localBound (ℓ.G.abs v) (ℓ.G.nonarch v) (W.ball ℓ v) (fun g => C g v) (fun g => ?_)
  obtain ⟨a, hp⟩ := hpays g v
  refine ⟨a, fun d hd => ?_⟩
  refine (W.spot_bound ℓ v g hiso (fun p => hf p.1 p.2) (fun i => (a, i)) hp d hd).trans_eq ?_
  rw [Real.exp_add, Real.exp_log ((ℓ.G.abs v).pos ((map_ne_zero _).mpr (hn a)))]

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

section
-- module Solutions.OAIQ843VT.WeakLimit
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ultralimits of probability laws on varying spaces

A limit map assigns a point of a compact Hausdorff space to each family of samples.
Riesz extension and representation give a probability measure whose integral agrees
with the ultralimit of the expectations for every continuous observable that converges
along all families. Its support lies in the closure of the limits of allowed samples.
-/

noncomputable section

namespace OAI.MeasureTheory.WeakLimit

open _root_.MeasureTheory Filter Topology

section

variable {Y : Type*} [TopologicalSpace Y]
    (cone : PointedCone ℝ C(Y, ℝ))
    (cone_pos : ∀ f : C(Y, ℝ), (∀ y, 0 ≤ f y) → f ∈ cone)
    (cone_some : ∀ f ∈ cone, ∃ y, 0 ≤ f y)

include cone_pos cone_some

variable [CompactSpace Y]

private lemma extend :
    ∃ F : C(Y, ℝ) →ₗ[ℝ] ℝ, (∀ c, F (ContinuousMap.const _ c) = c) ∧
      ∀ f ∈ cone, 0 ≤ F f := by
  obtain ⟨y, _⟩ := cone_some _ cone.zero_mem
  let D : Submodule ℝ C(Y, ℝ) := {
    carrier := {f | ∀ z, f z = f y}
    zero_mem' := fun _ => rfl
    add_mem' := fun p q z => congrArg₂ (· + ·) (p z) (q z)
    smul_mem' := fun c _ p z => congrArg (fun b => c • b) (p z) }
  let e := (ContinuousMap.evalCLM ℝ y).toLinearMap.toPMap D
  let C (c) : e.domain := ⟨ContinuousMap.const _ c, fun _ => rfl⟩
  refine (riesz_extension cone e ?_ ?_).imp fun F h =>
    ⟨fun c => h.1 (C c), h.2⟩
  · rintro ⟨f, m⟩ h
    obtain ⟨z, h⟩ := cone_some _ h
    rw [m z] at h
    exact h
  · intro f
    refine ⟨C ‖f‖, cone_pos _ fun x => ?_⟩
    have h := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs, abs_le] at h
    exact neg_le_iff_add_nonneg'.mp h.1

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
open CompactlySupported

private lemma represent :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧
      ∀ f ∈ cone, 0 ≤ ∫ y, f y ∂μ := by
  obtain ⟨F, c, p⟩ := extend cone cone_pos cone_some
  let Λ : C_c(Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => F f.toContinuousMap
      map_add' := fun _ _ => F.map_add _ _
      map_smul' := fun _ _ => F.map_smul _ _
      monotone' := fun _ _ h => sub_nonneg.mp ((map_sub F _ _).symm ▸
        p _ (cone_pos _ fun _ => sub_nonneg.mpr (h _))) }
  let μ := RealRMK.rieszMeasure Λ
  have h (f : C(Y, ℝ)) : ∫ y, f y ∂μ = F f :=
    RealRMK.integral_rieszMeasure Λ ⟨f, .of_compactSpace _⟩
  refine ⟨μ, ⟨?_⟩, fun f m => (h f).symm ▸ p f m⟩
  rw [← ofReal_measureReal]
  have e := (h _).trans (c 1)
  simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one] at e
  simp [e]

end

variable {I Y : Type*} {X : I → Type*}
variable [TopologicalSpace Y] [∀ i, TopologicalSpace (X i)]

variable (A : ∀ i, Stage (X i)) (U : Ultrafilter I) (L : (∀ i, X i) → Y)

private lemma cone_pos {f : C(Y, ℝ)}
    (h : ∀ x, (∀ i, x i ∈ (A i).good) → 0 ≤ f (L x)) :
    f ∈ cone A U L :=
  ⟨fun _ => 0, by simp, fun x hx => ⟨0, h x hx, tendsto_const_nhds⟩⟩

private lemma cone_some {f : C(Y, ℝ)} (h : f ∈ cone A U L) :
    ∃ y, 0 ≤ f y := by
  obtain ⟨g, m, r⟩ := h
  choose x hx h using fun i => (A i).upper (g i)
  obtain ⟨_, p, t⟩ := r x hx
  exact ⟨_, le_trans (ge_of_tendsto t (m.mono fun i hi => hi.trans (h i))) p⟩

variable [CompactSpace Y]

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]

omit [T2Space Y] in
private lemma int (f : C(Y, ℝ)) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Realize all observable moments with a single probability measure.
Support stays in any closed set containing the preferred limits
of all good samples. -/
theorem exists_measure {S : Set Y} (hs : IsClosed S)
    (good : ∀ x, (∀ i, x i ∈ (A i).good) → L x ∈ S) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ HasWeakLimit A U L μ ∧ μ.support ⊆ S := by
  obtain ⟨μ, hμ, p⟩ := represent (cone A U L)
    (fun _ h => cone_pos _ _ _ fun _ _ => h _) (fun _ => cone_some _ _ _)
  have up (f) (g) (r : PointwiseLimit U L f g) (b : ℝ) (hb : ∫ y, f y ∂μ < b) :
      ∀ᶠ i in U, (A i).mean (g i) < b := by
    by_contra hn
    have m : ∀ᶠ i in U, ¬ (A i).mean (g i) < b := Ultrafilter.compl_mem_iff_notMem.mpr hn
    have h : f - ContinuousMap.const Y b ∈ cone A U L := by
      refine ⟨fun i => g i - ContinuousMap.const _ b, ?_,
        fun x _ => ⟨_, le_rfl, (r x).sub_const b⟩⟩
      filter_upwards [m] with i h
      rwa [map_sub, (A i).const, sub_nonneg, ← not_lt]
    have e := p _ h
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply,
      integral_sub (int f μ) (integrable_const b), integral_const,
      probReal_univ, one_smul, sub_nonneg] at e
    exact hb.not_ge e
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro f g r
    refine tendsto_order.2 ⟨fun b hb => ?_, up f g r⟩
    simpa using up (-f) (fun i => -g i) (fun x => (r x).neg) (-b) (by simpa [integral_neg] using hb)
  · intro y hy
    by_contra hn
    obtain ⟨f, z, o, r⟩ := exists_continuous_zero_one_of_isClosed
      hs isClosed_singleton (Set.disjoint_singleton_right.mpr hn)
    have k := p (-f) (cone_pos _ _ _ fun x hx => by simp [z (good x hx)])
    rw [show (⇑(-f)) = fun y => -f y from rfl, integral_neg, neg_nonneg] at k
    have e := (integral_eq_zero_iff_of_nonneg (fun y => (r y).1) (int f μ)).mp
      (k.antisymm (integral_nonneg fun y => (r y).1))
    have h : f y = 0 := Measure.support_subset_of_isClosed
      (isClosed_eq f.continuous continuous_const) e hy
    rw [o (Set.mem_singleton y)] at h
    exact one_ne_zero h

end OAI.MeasureTheory.WeakLimit
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticLimit_Places
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ultralimit distributions on places
-/

section
noncomputable section

open Filter Set MeasureTheory Topology

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

variable {ι : Type} (u : Ultrafilter ι) (α : ι → Type)

variable {u α}

lemma Spot.tendsto_fst (v : Spot u α) : Tendsto (Sigma.fst (β := α)) v.val u :=
  le_of_eq (congrArg (fun w : Ultrafilter ι ↦ (w : Filter ι)) v.prop)

private lemma map_cont {X Y : Type} (f : X → Y) : Continuous (Ultrafilter.map f) := by
  refine (continuous_ultrafilter_extend (pure ∘ f)).congr fun v ↦ ?_
  exact ultrafilter_extend_eq_iff.mpr ((v.map f).tendsto_pure_self.comp tendsto_map)

local instance instCompactSpaceSpot : CompactSpace (Spot u α) :=
  isCompact_iff_compactSpace.mp (isClosed_eq (map_cont _) continuous_const).isCompact

open OAI.MeasureTheory

private lemma exists_continuous_limit (f : (Σ i, α i) → ℝ) (C : ℝ)
    (h : ∀ᶠ i in u, ∀ x, |f ⟨i, x⟩| ≤ C) :
    ∃ g : C(Spot u α, ℝ), ∀ v : Spot u α, Tendsto f v.val (𝓝 (g v)) := by
  let X := Icc (-|C|) |C|
  let f' : _ → X := fun a ↦ ⟨max (-|C|) (min |C| (f a)), le_max_left ..,
    max_le ((neg_nonpos.mpr (abs_nonneg _)).trans (abs_nonneg _)) (min_le_left ..)⟩
  let g : C(Spot u α, ℝ) := ⟨fun v ↦ (Ultrafilter.extend f' v.val).val,
    continuous_subtype_val.comp ((continuous_ultrafilter_extend f').comp continuous_subtype_val)⟩
  refine ⟨g, fun v ↦ ((continuous_subtype_val.tendsto _).comp
    (show Tendsto f' v.val (𝓝 (Ultrafilter.extend f' v.val)) from
      ultrafilter_extend_eq_iff.mp rfl)).congr' ?_⟩
  filter_upwards [v.tendsto_fst.eventually h] with a ha
  have ⟨h1, h2⟩ := abs_le.mp ((ha a.snd).trans (le_abs_self C))
  change max _ (min _ (f a)) = f a
  rw [min_eq_right h2, max_eq_right h1]

theorem exists_spot_measure [MeasurableSpace (Spot u α)] [BorelSpace (Spot u α)]
    (w : ∀ i, Weights (α i)) :
    ∃ μ : Measure (Spot u α), IsProbabilityMeasure μ ∧
      ∀ (f : (Σ i, α i) → ℝ) (C : ℝ), (∀ᶠ i in u, ∀ x, |f ⟨i, x⟩| ≤ C) →
      ∃ g : Spot u α → ℝ, Continuous g ∧ Integrable g μ ∧
        (∀ v : Spot u α, Tendsto f v.val (𝓝 (g v))) ∧
        Tendsto (fun i ↦ ∑ᶠ x, (w i).val x * f ⟨i, x⟩) u (𝓝 (∫ v, g v ∂μ)) := by
  let : ∀ i, TopologicalSpace (α i) := fun _ ↦ ⊥
  let : ∀ i, DiscreteTopology (α i) := fun _ ↦ ⟨rfl⟩
  let L : (∀ i, α i) → Spot u α := fun x ↦ ⟨u.map fun i ↦ ⟨i, x i⟩,
    (Ultrafilter.map_map ..).trans (Ultrafilter.map_id _)⟩
  obtain ⟨μ, hμ, ht, -⟩ := WeakLimit.exists_measure (fun i ↦ (w i).stage) u L isClosed_univ (by simp)
  refine ⟨μ, hμ, fun f C h ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_continuous_limit f C h
  refine ⟨g, g.continuous, ?_, hg, ?_⟩
  · refine (integrable_const C).mono' g.continuous.aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    exact le_of_tendsto (hg v).norm ((v.tendsto_fst.eventually h).mono fun a ha ↦ ha a.snd)
  exact ht g (fun i ↦ ⟨fun x ↦ f ⟨i, x⟩, continuous_of_discreteTopology⟩)
    (fun x ↦ (hg (L x)).comp tendsto_map)

private lemma Weights.exists_mix {X : Type} (p : ℕ → Weights X) (n : ℕ) :
    ∃ q : Weights X, ∀ m < n, ∀ x, (p m).val x ≤ 2 ^ (m+1) * q.val x := by
  induction n generalizing p with
  | zero => exact ⟨p 0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih (fun i ↦ p (i+1))
    refine ⟨(p 0).mix q, fun m hm x ↦ ?_⟩
    cases m with
    | zero => simp only [mix, zero_add, pow_one] <;> linarith [q.nn x]
    | succ m =>
      refine (hq m (by omega) x).trans ?_
      rw [pow_succ _ (m+1), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [mix]
      linarith [(p 0).nn x]

private lemma Weights.exists_normalize {X : Type} [Nonempty X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hf' : Function.HasFiniteSupport f) :
    ∃ p : Weights X, ∀ x, f x = (∑ᶠ y, f y) * p.val x := by
  classical
  by_cases h : ∃ x, 0 < f x
  · let t := ∑ᶠ y, f y
    have ht : 0 < t := finsum_pos hf h hf'
    refine ⟨⟨fun x ↦ f x * t⁻¹, hf'.subset (Function.support_mul_subset_left ..),
      fun x ↦ mul_nonneg (hf x) (by positivity), ?_⟩, ?_⟩
    · rw [← finsum_mul, mul_inv_cancel₀ ht.ne']
    intro x
    change f x = t * (f x * t⁻¹)
    rw [mul_left_comm, mul_inv_cancel₀ ht.ne', mul_one]
  · have he : ∀ x, f x = 0 := fun x ↦ le_antisymm (le_of_not_gt (fun hx ↦ h ⟨x, hx⟩)) (hf x)
    let x := Classical.arbitrary X
    exact ⟨⟨fun y ↦ if y = x then 1 else 0,
      (Set.finite_singleton x).subset (by simp [Set.subset_def]), fun y ↦ by split <;> norm_num,
      by rw [finsum_eq_single _ x (fun y hy ↦ ite_eq_right hy), ite_eq_left rfl]⟩, by simp [he]⟩


private lemma exists_density [∀ i, Nonempty (α i)]
    (h : ι → ℝ) (hlim : Tendsto h u atTop)
    (b : (Σ i, α i) → ℝ) (pos : ∀ z, 0 < b z)
    {J : Type} [Nonempty J] [Countable J] (c : J → (Σ i, α i) → ℝ)
    (fin : ∀ j i, Function.HasFiniteSupport (fun x ↦ c j ⟨i, x⟩))
    (bd : ∀ j, ∃ C : ℝ, ∀ᶠ i in u, ∑ᶠ x, b ⟨i, x⟩ * |c j ⟨i, x⟩| ≤ C * h i) :
    ∃ (w : ∀ i, Weights (α i)) (ρ : (Σ i, α i) → ℝ), (∀ z, 0 ≤ ρ z) ∧
      (∀ᶠ i in u, ∀ x, (w i).val x = b ⟨i, x⟩ * ρ ⟨i, x⟩ / h i) ∧
      ∀ j, Controlled u ρ (c j) := by
  obtain ⟨e, he⟩ := exists_surjective_nat J
  let f i j (x : α i) := b ⟨i, x⟩ * |c j ⟨i, x⟩|
  have fn i j x : 0 ≤ f i j x := mul_nonneg (pos _).le (abs_nonneg _)
  have ff i j : Function.HasFiniteSupport (f i j) :=
    (fin j i).subset fun x hx hz ↦ hx (by simp [f, hz])
  choose q hq using fun i j ↦ Weights.exists_normalize (f i j) (fn i j) (ff i j)
  choose w hw using fun i ↦ Weights.exists_mix (fun m ↦ q i (e m)) ⌊h i⌋₊
  let ρ (z : Σ i, α i) := |h z.fst| * (w z.fst).val z.snd / b z
  refine ⟨w, ρ, fun z ↦ div_nonneg (mul_nonneg (abs_nonneg _) ((w _).nn _)) (pos _).le, ?_, ?_⟩
  · filter_upwards [hlim.eventually (eventually_gt_atTop 0)] with i hi x
    simp only [ρ, mul_div_cancel₀ _ (pos ⟨i, x⟩).ne', abs_of_pos hi]
    field_simp
  intro j
  obtain ⟨m, rfl⟩ := he j
  obtain ⟨C, hC⟩ := bd (e m)
  refine ⟨2^(m+1) * |C|, by positivity, ?_⟩
  filter_upwards [hC, (tendsto_nat_floor_atTop.comp hlim).eventually
    (eventually_gt_atTop m)] with i hCi hi x
  apply (mul_le_mul_iff_right₀ (pos ⟨i, x⟩)).mp
  calc
    _ = _ := hq i (e m) x
    _ ≤ (|C| * |h i|) * (2^(m+1) * (w i).val x) := by
      exact mul_le_mul (hCi.trans (by rw [← abs_mul]; exact le_abs_self _))
        (hw i m hi x) ((q _ _).nn _) (by positivity)
    _ = _ := by
      simp only [ρ]
      field_simp [(pos ⟨i, x⟩).ne']

/-- Scale the places so every fixed test has bounded rescaled cost. Take a corresponding
probability measure, so expectation of rescaled costs matches the normalized total. -/
theorem exists_scaled_measure [∀ i, Nonempty (α i)]
    [MeasurableSpace (Spot u α)] [BorelSpace (Spot u α)]
    (h : ι → ℝ) (hlim : Tendsto h u atTop)
    (b : (Σ i, α i) → ℝ) (pos : ∀ z, 0 < b z)
    {J : Type} [Nonempty J] [Countable J] (c : J → (Σ i, α i) → ℝ)
    (fin : ∀ j i, Function.HasFiniteSupport (fun x ↦ c j ⟨i, x⟩))
    (bd : ∀ j, ∃ C : ℝ, ∀ᶠ i in u, ∑ᶠ x, b ⟨i, x⟩ * |c j ⟨i, x⟩| ≤ C * h i) :
    ∃ (ρ s : (Σ i, α i) → ℝ) (μ : Measure (Spot u α)), IsProbabilityMeasure μ ∧
      (∀ z, 0 ≤ ρ z) ∧ (∀ z, ρ z ≤ s z) ∧ (∀ z, 0 < s z) ∧
      (∀ j, Controlled u ρ (c j)) ∧
      ∀ d, Controlled u ρ d →
        ∃ g : Spot u α → ℝ, Integrable g μ ∧
          (∀ v : Spot u α, Tendsto (fun z ↦ d z / s z) v.val (𝓝 (g v))) ∧
          Tendsto (fun i ↦ (∑ᶠ x, b ⟨i, x⟩ * d ⟨i, x⟩) / h i) u
            (𝓝 (∫ v, g v ∂μ)) := by
  obtain ⟨w, ρ, nρ, hw, ctrl⟩ := exists_density h hlim b pos c fin bd
  let s z := if 0 < ρ z then ρ z else 1
  have ge z : ρ z ≤ s z := by unfold s; split <;> linarith
  have gt z : 0 < s z := by unfold s; split <;> linarith
  obtain ⟨μ, hμ, ht⟩ := exists_spot_measure (u := u) w
  refine ⟨ρ, s, μ, hμ, nρ, ge, gt, ctrl, ?_⟩
  rintro d ⟨C, nC, hC⟩
  obtain ⟨g, -, hint, hlim, hglobal⟩ := ht (fun z ↦ d z / s z) C (by
    filter_upwards [hC] with i hi x
    rw [abs_div, abs_of_pos (gt _), div_le_iff₀ (gt _)]
    exact (hi x).trans (mul_le_mul_of_nonneg_left (ge _) nC))
  refine ⟨g, hint, hlim, hglobal.congr' ?_⟩
  filter_upwards [hC, hw] with i hi hm
  rw [div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun x ↦ ?_
  rw [hm]
  rcases (nρ ⟨i, x⟩).eq_or_lt with hz|hp
  · have hd := hi x
    rw [← hz, mul_zero, abs_nonpos_iff] at hd
    simp [hd]
  · rw [show s ⟨i, x⟩ = ρ ⟨i, x⟩ from ite_eq_left hp, div_eq_mul_inv]
    field_simp

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticLimit_Construction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.affineHeight_zero _root_.OAI.NumberTheory.Transcendence.Arith.height_inv _root_.OAI.NumberTheory.Transcendence.Arith.height_neg _root_.OAI.NumberTheory.Transcendence.Arith.height_one _root_.OAI.NumberTheory.Transcendence.Arith.height_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.ExtensionDatum.mk_red
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Construction of an arithmetic limit GloballyValuedField

We put a probability density on places in each stage according to local cost sizes.
Taking a limit as in `Spot` gives a GloballyValuedField satisfying product formula for the limiting absolute
values. We also get an integral formula for limits of rescaled totals of other local costs
controlled by the same density.
All limiting places are nonarchimedean and trivial on naturals, by including suitable
controls in the density.
-/

noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

section NumberField

variable {K : Type} [Field K] [NumberField K]


lemma abs_log_sum (x : K) :
    ∑ᶠ v : Place K, v.weight * |Real.log (v.abv x)| = 2 * height x := by
  rw [← add_zero (∑ᶠ _, _), ← Place.product_formula x, ← finsum_add_distrib,
    height, affineHeight_eq (Set.finite_range _), Place.logHeight_eq _ (Set.finite_range _),
    mul_finsum]
  · refine finsum_congr fun v ↦ ?_
    let f (o : Option Unit) := v.abv (o.elim 1 fun _ ↦ x)
    have hd : (⨆ o, f o) = max 1 (v.abv x) := by
      apply le_antisymm
      · apply ciSup_le
        rintro (_|_) <;> simp [f]
      · exact max_le
          (by simpa [f] using le_ciSup (Set.finite_range f).bddAbove none)
          (le_ciSup (Set.finite_range f).bddAbove (some ()))
    rw [hd]
    rcases le_total 1 (v.abv x) with h|h
    · rw [max_eq_right h, abs_of_nonneg (Real.log_nonneg h)]
      ring
    · rw [max_eq_left h, abs_of_nonpos (Real.log_nonpos (v.abv.nonneg _) h), Real.log_one]
      ring
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])

private lemma rpow_add (w : Place K) (x y : K) {p : ℝ} (hp : 0 ≤ p) :
    (w.abv (x + y)) ^ p ≤ max (1 ^ p : ℝ) (w.abv ((2 : ℕ) : K) ^ p) *
      max (w.abv x ^ p) (w.abv y ^ p) := by
  rw [← Real.rpow_max zero_le_one (w.abv.nonneg _) hp,
    ← Real.rpow_max (w.abv.nonneg _) (w.abv.nonneg _) hp]
  have hm : 0 ≤ max (w.abv x) (w.abv y) := le_max_of_le_left (w.abv.nonneg _)
  rw [← Real.mul_rpow (le_max_of_le_left zero_le_one) hm]
  refine Real.rpow_le_rpow (w.abv.nonneg _) ?_ hp
  cases w with
  | inf v =>
    rw [show (Place.inf v).abv ((2 : ℕ) : K) = 2 by exact (v.map_natCast _).trans (by norm_num),
      max_eq_right (by norm_num), two_mul]
    exact ((Place.inf v).abv.add_le x y).trans (add_le_add (le_max_left ..) (le_max_right ..))
  | fin v => exact (v.isNonarchimedean _ _).trans (le_mul_of_one_le_left hm (le_max_left ..))

end NumberField

variable {ι F : Type} [Field F] {u : Ultrafilter ι} {N : ι → Type}
    [∀ i, Field (N i)] [∀ i, NumberField (N i)]

local notation "Z" => Σ i, Place (N i)
local notation "V" => Spot u (fun i ↦ Place (N i))

private lemma makeAbs (φ : F →+* Ultrafield u N)
    (s : (Z) → ℝ) (hs : ∀ z, 0 < s z) (v : V) (l : F → ℝ)
    (h : ∀ {x X}, Ultrafield.mk X = φ x →
      Tendsto (fun z ↦ Real.log (z.2.abv (X z.1)) / s z) v.val (𝓝 (l x)))
    (hn : ∀ n : ℕ, l n = 0) :
    ∃ a : AbsoluteValue F ℝ, IsNonarchimedean a ∧
      (∀ x, Real.log (a x) = l x) ∧ ∀ n : ℕ, n ≠ 0 → a (n : F) = 1 := by
  classical
  let f x := if x = 0 then 0 else Real.exp (l x)
  have ht {x X} (hX : Ultrafield.mk X = φ x) :
      Tendsto (fun z ↦ z.2.abv (X z.1) ^ (s z)⁻¹) v.val (𝓝 (f x)) := by
    unfold f
    split
    next hx =>
      subst x
      rw [map_zero, Ultrafield.mk_eq_zero] at hX
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [v.tendsto_fst.eventually hX] with z hz
      rw [hz, map_zero, Real.zero_rpow (inv_ne_zero (hs z).ne')]
    next hx =>
      refine (h hX).rexp.congr' ?_
      have : Ultrafield.mk (u := u) X ≠ 0 := hX ▸ (map_ne_zero φ).mpr hx
      filter_upwards [v.tendsto_fst.eventually (Ultrafield.mk_ne_zero.mp this)] with z hz
      rw [Real.rpow_def_of_pos (z.2.abv.pos hz), div_eq_mul_inv]
  let := φ.charZero
  have nneg x : 0 ≤ f x := by unfold f; split <;> positivity
  have trivial (n : ℕ) (hne : n ≠ 0) : f (n : F) = 1 := by simp [f, hn, hne]
  have hrep x := ht (Ultrafield.mk_rep (φ x))
  have nonarch : IsNonarchimedean f := by
    intro x y
    have h2 := ht (show Ultrafield.mk ((2 : ℕ) : ∀ i, N i) = φ ((2 : ℕ) : F) by
      rw [map_natCast, map_natCast])
    rw [trivial 2 (by decide)] at h2
    have hr := ((tendsto_const_nhds (x := (1 : ℝ))).max h2).mul ((hrep x).max (hrep y))
    rw [max_self, one_mul] at hr
    refine le_of_tendsto_of_tendsto' (ht (X := (φ x).rep + (φ y).rep) (by simp))
      hr (fun z ↦ ?_)
    exact (rpow_add _ _ _ (inv_nonneg.mpr (hs z).le)).trans (by rw [Real.one_rpow]; rfl)
  refine ⟨⟨⟨f, ?_⟩, nneg, fun x ↦ by simp [f], fun _ _ ↦ nonarch.add_le nneg⟩,
    nonarch, ?_, trivial⟩
  · intro x y
    refine tendsto_nhds_unique (ht (X := (φ x).rep * (φ y).rep) (by simp))
      (((hrep x).mul (hrep y)).congr fun z ↦ ?_)
    rw [Pi.mul_apply, map_mul, Real.mul_rpow (z.2.abv.nonneg _) (z.2.abv.nonneg _)]
  · intro x
    change Real.log (f x) = _
    by_cases hx : x = 0
    · simpa [hx, f] using (hn 0).symm
    simp [f, hx]

private lemma makeTau [MeasurableSpace V] [BorelSpace V]
    (s : (Z) → ℝ) (hs : ∀ z, 0 < s z) :
    ∃ τ : V → ℝ, (∀ v, 0 ≤ τ v) ∧ Measurable τ ∧
      ∀ v : V,
        Tendsto (fun z ↦ step z.2 / s z) v.val (𝓝 (τ v)) ∨
        τ v = 0 ∧ Tendsto (fun z ↦ step z.2 / s z) v.val atTop := by
  let f z := ENNReal.ofReal (step z.2 / s z)
  let g (v : V) := Ultrafilter.extend f v.val
  refine ⟨fun v ↦ (g v).toReal, fun _ ↦ ENNReal.toReal_nonneg,
    ENNReal.measurable_toReal.comp ((continuous_ultrafilter_extend f).comp
      continuous_subtype_val).measurable, fun v ↦ ?_⟩
  have h : Tendsto f v.val (𝓝 (g v)) := ultrafilter_extend_eq_iff.mp rfl
  by_cases ht : g v = ⊤
  · simp only [ht] at h ⊢
    refine Or.inr ⟨rfl, tendsto_atTop.2 fun r ↦ ?_⟩
    filter_upwards [h.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := r)))] with z hz
    exact le_of_not_gt fun hr ↦ (ENNReal.ofReal_le_ofReal hr.le).not_gt hz
  · exact Or.inl (((ENNReal.tendsto_toReal ht).comp h).congr fun z ↦
      ENNReal.toReal_ofReal (div_nonneg (step_nonneg _) (hs z).le))

/-- Construct the limiting GloballyValuedField data without the Jacobian conclusion. -/
theorem construct [Countable F] (h : ι → ℝ) (φ : F →+* Ultrafield u N)
    (hl : Tendsto h u atTop)
    (bd : ∀ x, ∃ C : ℝ, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * h i) :
    Nonempty (ArithmeticLimit u h N φ) := by
  let := borel V
  have : BorelSpace V := ⟨rfl⟩
  have : ∀ i, Nonempty (Place (N i)) := fun i ↦ ⟨.inf (Classical.arbitrary _)⟩
  let c : F ⊕ ℕ → (Z) → ℝ := Sum.elim
    (fun x z ↦ Real.log (z.2.abv ((φ x).rep z.1)))
    (fun n z ↦ h z.1 * Real.log (z.2.abv (n : N z.1)))
  have fin : ∀ j i, Function.HasFiniteSupport (fun w ↦ c j ⟨i, w⟩) := by
    rintro (x|n) i
    · exact Place.hasFiniteSupport_log ((φ x).rep i)
    · exact (Place.hasFiniteSupport_log (n : N i)).subset (Function.support_mul_subset_right ..)
  obtain ⟨ρ, s, μ, -, nρ, -, hs, ctrl, integral⟩ :=
    exists_scaled_measure h hl (fun z : (Z) ↦ z.2.weight) (fun _ ↦ Place.weight_pos _) c fin (by
      rintro (x|n)
      · obtain ⟨C, hC⟩ := bd x
        refine ⟨2*C, ?_⟩
        filter_upwards [hC] with i hi
        simp only [c, Sum.elim_inl, mul_assoc]
        rw [abs_log_sum ((φ x).rep i)]
        exact mul_le_mul_of_nonneg_left hi (by norm_num)
      · refine ⟨2 * height (n : ℚ), ?_⟩
        filter_upwards [hl.eventually (eventually_ge_atTop 0)] with i hi
        simp only [c, Sum.elim_inr, abs_mul, abs_of_nonneg hi,
          mul_left_comm _ (h i), ← mul_finsum]
        rw [abs_log_sum (n : N i), ← height_map (algebraMap ℚ (N i)) (n : ℚ),
          map_natCast, mul_comm])
  choose l hint hlog hglob using fun x ↦ integral _ (ctrl (.inl x))
  have hlog' (v : V) {x X} (hX : Ultrafield.mk X = φ x) :
      Tendsto (fun z ↦ Real.log (z.2.abv (X z.1)) / s z) v.val (𝓝 (l x v)) := by
    refine (hlog x v).congr' ?_
    filter_upwards [v.tendsto_fst.eventually (Ultrafield.mk_eq_iff.mp hX)] with z hz
    rw [hz]
    rfl
  have hn (v : V) (n : ℕ) : l n v = 0 := by
    obtain ⟨_, -, ht, -⟩ := integral _ (ctrl (.inr n))
    refine tendsto_nhds_unique (hlog' v (X := (n : ∀ i, N i)) (by simp))
      (((ht v).div_atTop (hl.comp v.tendsto_fst)).congr' ?_)
    filter_upwards [(hl.comp v.tendsto_fst).eventually (eventually_gt_atTop 0)] with z hz
    simp only [Function.comp_apply, c, Sum.elim_inr, Pi.natCast_apply] at hz ⊢
    rw [div_right_comm, mul_div_cancel_left₀ _ hz.ne']
  choose a hna ha hat using fun v ↦ makeAbs φ s hs v (fun x ↦ l x v) (hlog' v) (hn v)
  obtain ⟨τ, hτ, hm, ht⟩ := makeTau (u := u) s hs
  have hint' x : Integrable (fun v ↦ Real.log (a v x)) μ := by simpa only [ha] using hint x
  have prod x : ∫ v, Real.log (a v x) ∂μ = 0 := by
    simp only [ha]
    exact tendsto_nhds_unique (hglob x) (by
      refine tendsto_const_nhds.congr fun i ↦ ?_
      simp only [c, Sum.elim_inl]
      rw [Place.product_formula ((φ x).rep i), zero_div])
  refine ⟨⟨V, ⟨μ, a, hna, hint', prod, .inl inferInstance⟩, Subtype.val,
    fun v ↦ v.tendsto_fst, s, hs, τ, hτ, hm, ht, ρ, nρ, ?_, ?_, hat, fun hc ↦ integral _ hc⟩⟩
  · intro x X hX
    obtain ⟨C, nC, hC⟩ := ctrl (.inl x)
    refine ⟨C, nC, ?_⟩
    filter_upwards [Ultrafield.mk_eq_iff.mp hX, hC] with i hi hi' w
    simpa only [hi, c, Sum.elim_inl] using hi' w
  · intro v x X hX
    change Tendsto _ _ (𝓝 (Real.log (a v x)))
    rw [ha]
    exact hlog' v hX

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticLimit_Jacobian
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.ExtensionDatum.mk_red
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Jacobian control in the arithmetic limit
-/

noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry
namespace ArithmeticLimit

open Boundary

variable {ι F K : Type} [Field F] [Field K] {u : Ultrafilter ι} {h : ι → ℝ}
    {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    {φ : F →+* Ultrafield u N}

local notation "Z" => Σ i, Place (N i)

/-- Rational weights sum to one over each fiber, thus preserve totals
(the equality of finsums is unconditional; in the application
we are eventually in the finite-support case). -/
private lemma weighted_rat [NumberField K] (f : Place ℚ → ℝ) :
    (∑ᶠ w : Place K, w.weight * f (w.comap (algebraMap ℚ K))) = ∑ᶠ w, f w := by
  by_cases hf : Function.HasFiniteSupport f
  · simpa only [Place.rat_weight, one_mul] using Place.weighted_comap (algebraMap ℚ K) hf
  rw [finsum_of_infinite_support hf]
  refine finsum_of_infinite_support fun hg ↦ hf
    ((hg.image (Place.comap (algebraMap ℚ K))).subset ?_)
  intro v hv
  obtain ⟨w, rfl⟩ := Place.comap_surjective (algebraMap ℚ K) v
  exact ⟨w, mul_ne_zero w.weight_pos.ne' hv, rfl⟩

variable (L : ArithmeticLimit u h N φ)

private lemma max_transfer (hl : Tendsto h u atTop)
    {A : Type} [Fintype A] [Nonempty A]
    (c : ι → Place ℚ → A → ℝ) (g : L.V → A → ℝ)
    (glob : ∀ ε, 0 < ε → ∀ᶠ i in u, ∀ sel : Place ℚ → A, ∑ᶠ w, c i w (sel w) ≤ ε * h i)
    (ctrl : ∀ a, Controlled u L.ρ (fun z ↦ c z.1 (under z) a))
    (hlim : ∀ v a, Tendsto (fun z ↦ c z.1 (under z) a / L.scl z)
      (L.spot v) (𝓝 (g v a))) :
    ∫ v, (⨆ a, g v a) ∂L.G.μ ≤ 0 := by
  have ht v : Tendsto (fun z ↦ (⨆ a, c z.1 (under z) a) / L.scl z)
      (L.spot v) (𝓝 (⨆ a, g v a)) := by
    obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := g v)
    refine tendsto_order.2 ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [← ha] at hr
      exact ((hlim v a).eventually (lt_mem_nhds hr)).mono fun z hz ↦
        hz.trans_le (div_le_div_of_nonneg_right
          (le_ciSup (Set.finite_range _).bddAbove _) (L.scl_pos _).le)
    · filter_upwards [eventually_all.mpr fun a ↦ (hlim v a).eventually
        (gt_mem_nhds ((le_ciSup (Set.finite_range _).bddAbove a).trans_lt hr))] with z hz
      obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := c z.1 (under z))
      rw [← hb]
      exact hz b
  refine le_of_forall_gt_imp_ge_of_dense fun ε he ↦ le_of_tendsto
    (L.total_limit (Controlled.iSup ctrl) ht).2 ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0), glob ε he] with i hi hi'
  simp only [under]
  rw [div_le_iff₀ hi, weighted_rat (fun w ↦ ⨆ a, c i w a)]
  choose sel hs using fun w ↦ exists_eq_ciSup_of_finite (f := c i w)
  exact (finsum_congr (fun w ↦ (hs w).symm)).trans_le (hi' sel)

section Charge
variable {I : Type} [Fintype I]

private lemma under_abv (z : (Z)) (x : ℚ) :
    (under z).abv x = z.2.abv (x : N z.1) :=
  Place.abv_comap ..

private lemma charge_under (z : (Z)) (y : I → ℚ) :
    charge (under z) y =
      if ∀ j, z.2.abv (y j : N z.1) = 1 then 0 else step z.2 := by
  have eq (w : Place ℚ) : charge w y = if ∀ j, w.abv (y j) = 1 then 0 else step w := by
    cases w with
    | inf _ => exact (ite_self 0).symm
    | fin _ => simp [charge, step]; congr
  simp only [eq, under_abv]
  rw [under, step_comap]

variable {y : I → F} {Y : I → ι → ℚ}
    (hY : ∀ j, Ultrafield.mk (fun i ↦ (Y j i : N i)) = φ (y j))
    (hy : ∀ j, y j ≠ 0)
include hY hy

private lemma charge_ctrl :
    Controlled u L.ρ (fun z ↦ charge (under z) (fun j ↦ Y j z.1)) := by
  apply Controlled.cases (fun j ↦ L.ctrl (hY j))
  have : ∀ᶠ i in u, ∀ j, (Y j i : N i) ≠ 0 := eventually_all.mpr fun j ↦
    Ultrafield.mk_ne_zero.mp ((hY j) ▸ (map_ne_zero φ).mpr (hy j))
  filter_upwards [this] with i hi w
  rw [charge_under]
  split
  · exact Or.inl rfl
  next hn =>
    obtain ⟨j, hj⟩ := not_forall.mp hn
    rw [abs_of_nonneg (step_nonneg _)]
    exact Or.inr ⟨j, (ticks_ratCast _ _).le_abs_log (w.abv.pos (hi j)) hj⟩

private lemma charge_lim (v : L.V) :
    Tendsto (fun z ↦ charge (under z) (fun j ↦ Y j z.1) / L.scl z) (L.spot v)
      (𝓝 (if ∀ j, L.G.abs v (y j) = 1 then 0 else L.τ v)) := by
  simp only [charge_under]
  have htick j : ∀ᶠ z : (Z) in L.spot v,
      Ticks (step z.2) (z.2.abv (Y j z.1 : N z.1)) :=
    Eventually.of_forall fun _ ↦ ticks_ratCast _ _
  rcases L.τ_lim v with ht|⟨hz, ht⟩
  · rcases (L.τ_nonneg v).eq_or_lt with hz|hp
    · rw [← hz] at ht ⊢
      rw [ite_self]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun z ↦ ?_) (fun z ↦ ?_)
      · refine div_nonneg ?_ (L.scl_pos _).le
        split
        · exact le_rfl
        · exact step_nonneg _
      · refine div_le_div_of_nonneg_right ?_ (L.scl_pos _).le
        split
        · exact step_nonneg _
        · exact le_rfl
    · have he := eventually_all.mpr fun j ↦ L.eventual_unit_iff v (hY j) ht hp (htick j)
      by_cases hall : ∀ j, L.G.abs v (y j) = 1
      · rw [ite_eq_left hall]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [he] with z hz
        rw [ite_eq_left (fun j ↦ (hz j).mpr (hall j)), zero_div]
      · rw [ite_eq_right hall]
        refine ht.congr' ?_
        filter_upwards [he] with z hz
        rw [ite_eq_right (fun h ↦ hall (fun j ↦ (hz j).mp (h j)))]
  · rw [hz, ite_self]
    have he := eventually_all.mpr fun j ↦ L.eventual_unit_of_lt v (hY j) (hy j)
      (lt_add_one _) (ht.eventually (eventually_ge_atTop _)) (htick j)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with z hz
    rw [ite_eq_left hz, zero_div]

end Charge

private lemma exists_germ_hom (σ : K →+* F) (ev : K → ι → ℚ)
    (he : ∀ x, Ultrafield.mk (fun i ↦ (ev x i : N i)) = φ (σ x)) :
    ∃ ψ : K →+* Germ (u : Filter ι) ℚ, ∀ x, ψ x = (ev x : Germ (u : Filter ι) ℚ) := by
  let f := Ultrafield.map (u := u) (fun i ↦ algebraMap ℚ (N i))
  let g (x : K) := Ultrafield.mk (u := u) (ev x)
  have hg x : f (g x) = φ (σ x) := (Ultrafield.map_mk ..).trans (he x)
  let r : K →+* Ultrafield u (fun _ ↦ ℚ) :=
    { toFun := g
      map_zero' := f.injective (by simp [hg])
      map_one' := f.injective (by simp [hg])
      map_add' := fun _ _ ↦ f.injective (by simp [hg])
      map_mul' := fun _ _ ↦ f.injective (by simp [hg]) }
  exact ⟨(Ultrafield.germEquiv u ℚ).toRingHom.comp r, fun x ↦ Ultrafield.germEquiv_mk ..⟩

private lemma steps (σ : K →+* F) (hσ : RationalImage u φ σ) :
    (restrict L.G σ).Steps L.τ := by
  refine ⟨L.τ_meas.aemeasurable, Eventually.of_forall L.τ_nonneg,
    Eventually.of_forall fun v x ↦ ?_⟩
  change Real.log (L.G.abs v (σ x)) ≤ 0 ∨ L.τ v ≤ Real.log (L.G.abs v (σ x))
  rcases le_or_gt (Real.log (L.G.abs v (σ x))) 0 with hn|hp
  · exact Or.inl hn
  · right
    rw [← abs_of_pos hp]
    have h := (Real.log_pos_iff ((L.G.abs v).nonneg _)).mp hp
    exact (L.ticks_rational hσ v x).le_abs_log (one_pos.trans h) h.ne'

private lemma logJac [CharZero K] (r : RationalLogJacobianBound)
    (hl : Tendsto h u atTop)
    (bd : ∀ x, ∃ C : ℝ, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * h i)
    (σ : K →+* F) (hσ : RationalImage u φ σ) :
    (restrict L.G σ).LogJac ℚ L.τ := by
  intro E I _ _ x hx hx' b A _ _ y hy hj
  let j a := b.det (fun k ↦ dlog ℚ (y a k))
  let s := σ.comp E.val.toRingHom
  have hs : RationalImage u φ s := fun e ↦ hσ (e : K)
  choose ev he using hs
  obtain ⟨ψ, hψ⟩ := exists_germ_hom s ev he
  have bd' (e : E) : ∃ C : ℝ, ∀ᶠ i in u, height (ev e i) ≤ C * h i := by
    obtain ⟨C, hC⟩ := bd (s e)
    refine ⟨C, ?_⟩
    filter_upwards [hC, Ultrafield.mk_eq_iff.mp (he e)] with i hi hi'
    rw [← height_map (algebraMap ℚ (N i))]
    rwa [← hi'] at hi
  let c i (w : Place ℚ) a := Real.log (w.abv (ev (j a) i)) -
    charge w (fun k ↦ ev (y a k) i)
  let g v a := Real.log (L.G.abs v (s (j a))) -
    if (∀ k, L.G.abs v (s (y a k)) = 1) then 0 else L.τ v
  have hy' a k : s (y a k) ≠ 0 := (map_ne_zero s).mpr (hy a k)
  refine L.max_transfer hl c g
    (r ι u h hl E ψ ev hψ bd' I x hx hx' b A y j (fun _ ↦ rfl) hj) ?_ ?_
  · intro a
    simp only [c, under_abv]
    exact (L.ctrl (he (j a))).sub (L.charge_ctrl (fun k ↦ he (y a k)) (hy' a))
  · intro v a
    simp only [c, under_abv, sub_div]
    exact (L.val_lim v (he (j a))).sub (L.charge_lim (fun k ↦ he (y a k)) (hy' a) v)

end ArithmeticLimit

theorem arithLimitTheorem (r : Boundary.RationalLogJacobianBound) : ArithmeticLimitTheorem := by
  intro ι F _ _ u h N _ _ φ hl bd
  obtain ⟨L⟩ := ArithmeticLimit.construct h φ hl bd
  exact ⟨L, fun σ hσ ↦ ⟨L.steps σ hσ, L.logJac r hl bd σ hσ⟩⟩

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Boundary_ChartBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Setup of bounds for charts

Work in a rational ultraproduct field with distinguished height scale.
A `Menu` is a family of charts of rational coordinates, including a
base chart such that all the other coordinates are rational functions
in it. Heights are moderate; logarithmic Jacobians nonzero.

We will bound Jacobians in three steps: full cost assuming integer
coordinates; full cost in general; truncated cost.

## Also in this file

Height as half the mean absolute log; on integers, also as
the total of negative logs. Realization of prescribed orders at
finite places. The full (non-truncated) cost.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge

/-! ## Arithmetic -/


lemma logv_mul (v : Place ℚ) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logv v (x * y) = logv v x + logv v y := by
  unfold logv
  rw [map_mul, Real.log_mul (v.abv.pos hx).ne' (v.abv.pos hy).ne']

lemma logv_zpow (v : Place ℚ) (x : ℚ) (n : ℤ) :
    logv v (x ^ n) = n * logv v x := by
  rw [logv, map_zpow₀, Real.log_zpow, logv]

lemma logv_prod (v : Place ℚ) {ι : Type} (s : Finset ι) {x : ι → ℚ}
    (hx : ∀ i, x i ≠ 0) :
    logv v (∏ i ∈ s, x i) = ∑ i ∈ s, logv v (x i) := by
  unfold logv
  rw [map_prod, Real.log_prod (f := fun i => v.abv (x i)) (fun i _ => (v.abv.pos (hx i)).ne')]

lemma hasMean_logv (x : ℚ) : HasMean (fun v => logv v x) 0 := hasMean_log x


lemma hasMean_pos_logv (x : ℚ) :
    HasMean (fun v => max (logv v x) 0) (height x) := by
  have h := OAI.NumberTheory.ABC.hasMean_height_div x 1
  simp only [div_one, map_one] at h
  refine (congrArg (HasMean · (height x)) (funext fun v => ?_)).mp h
  unfold logv
  rcases le_total (v.abv x) 1 with hx | hx
  · rw [max_eq_right hx, Real.log_one,
      max_eq_right (Real.log_nonpos (v.abv.nonneg _) hx)]
  · rw [max_eq_left hx, max_eq_left (Real.log_nonneg hx)]

lemma hasMean_neg_logv (x : ℚ) :
    HasMean (fun v => max (-(logv v x)) 0) (height x) := by
  simpa only [logv, height_inv, map_inv₀, Real.log_inv] using hasMean_pos_logv x⁻¹

lemma hasMean_abs_logv (x : ℚ) :
    HasMean (fun v => |logv v x|) (2 * height x) := by
  have h (a : ℝ) : |a| = max a 0 + max (-a) 0 := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha, max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), add_zero]
    · rw [abs_of_nonpos ha, max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), zero_add]
  simp only [h, two_mul]
  exact (hasMean_pos_logv x).add (hasMean_neg_logv x)


lemma isIntegral_iff (x : ℚ) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace ℚ, logv (.fin v) x ≤ 0 := by
  simp only [FinPlace.isIntegral_iff, logv, Place.abv_fin,
    Real.log_nonpos_iff (AbsoluteValue.nonneg _ _)]

lemma exists_int {x : ℚ} (hx : IsIntegral ℤ x) : ∃ z : ℤ, z = x :=
  IsIntegrallyClosed.isIntegral_iff.mp hx

lemma logv_intCast (v : NumberField.InfinitePlace ℚ) (z : ℤ) :
    logv (.inf v) z = Real.log |(z : ℝ)| :=
  congrArg Real.log ((v.map_intCast z).trans (Int.norm_eq_abs _))

lemma logv_inf_nonneg (v : NumberField.InfinitePlace ℚ) {x : ℚ} (hx : IsIntegral ℤ x) :
    0 ≤ logv (.inf v) x := by
  obtain ⟨z, rfl⟩ := exists_int hx
  rw [logv_intCast]
  by_cases hz : z = 0
  · simp [hz]
  · apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs hz

lemma abs_le_exp_height (z : ℤ) :
    |(z : ℝ)| ≤ Real.exp (height (z : ℚ)) := by
  let v := (Classical.ofNonempty : NumberField.InfinitePlace ℚ)
  rw [← Int.norm_eq_abs, ← v.map_intCast]
  change (Place.inf v).abv z ≤ _
  simpa only [Module.finrank_self, Nat.cast_one, one_mul]
    using OAI.NumberTheory.ABC.abv_le_height (.inf v) z

/-! ## Realizing orders -/

lemma step_pos (v : FinPlace ℚ) : 0 < step v :=
  Real.log_pos (by exact_mod_cast v.resPrime.property.one_lt)


lemma logv_fin (v : FinPlace ℚ) (x : ℚ) :
    logv (.fin v) x = -(ord v x * step v) := by
  by_cases hx : x = 0
  · simp [hx, ord, logv]
  have he : v.e = 1 := Nat.eq_one_of_mul_eq_one_right (show v.e * v.f = 1 from
      (Place.fin v).rat_deg)
  rw [logv, Place.abv_fin, v.abv_eq_step hx, Real.log_zpow, FinPlace.step, he]
  simp [ord, step]

private lemma prime_ne_zero (v : FinPlace ℚ) : (v.resPrime.val : ℚ) ≠ 0 := by
  exact_mod_cast v.resPrime.property.ne_zero

lemma logv_prime (v w : FinPlace ℚ) [Decidable (w = v)] :
    logv (.fin v) w.resPrime.val = if w = v then -step v else 0 := by
  rw [logv, Place.abv_fin]
  split_ifs with h
  · subst w
    rw [v.abv_resPrime, Real.log_inv, step]
  · have hw : (w.resPrime.val : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      rw [v.prime_mem_iff _ w.resPrime.property]
      exact fun he => h (FinPlace.rat_resPrime_injective (Subtype.ext he.symm))
    have : v.abv w.resPrime.val = 1 := by
      simpa using (v.abv_eq_one_iff _).mpr hw
    rw [this, Real.log_one]


/-- Realize finite-place targets. The input costs are nonnegative,
discrete at finite places. -/
lemma exists_prescribed {f : Place ℚ → ℝ} (hf : Light f) (hf0 : ∀ v, 0 ≤ f v)
    (hfq : ∀ v : FinPlace ℚ, ∃ n : ℤ, f (.fin v) = n * step v) :
    ∃ r : ℚ, r ≠ 0 ∧ IsIntegral ℤ r ∧ height r ≤ mean f ∧
      ∀ v : FinPlace ℚ, logv (.fin v) r = - f (.fin v) := by
  classical
  choose n hn using hfq
  have hf' := hf.hasFiniteSupport.comp_of_injective Place.fin_injective
  let t := hf'.toFinset
  let y (w : FinPlace ℚ) : ℚ := (w.resPrime.val : ℚ) ^ n w
  have hy w : y w ≠ 0 := zpow_ne_zero _ (prime_ne_zero w)
  let r := ∏ w ∈ t, y w
  have hr (v : FinPlace ℚ) : logv (.fin v) r = -f (.fin v) := by
    rw [logv_prod _ t hy, Finset.sum_eq_single v]
    · rw [logv_zpow, logv_prime, ite_eq_left rfl, mul_neg, hn]
    · intro w _ hne
      rw [logv_zpow, logv_prime, ite_eq_right hne, mul_zero]
    · intro h
      have h0 : f (.fin v) = 0 := by
        by_contra hn
        exact h (hf'.mem_toFinset.mpr hn)
      rw [logv_zpow, logv_prime, ite_eq_left rfl, mul_neg, ← hn, h0, neg_zero]

  have hi : IsIntegral ℤ r := (isIntegral_iff r).mpr fun v => by
    rw [hr, neg_nonpos]; exact hf0 _
  refine ⟨r, Finset.prod_ne_zero_iff.mpr (fun w _ => hy w), hi,
    (hasMean_neg_logv _).le hf.hasMean (fun v => max_le ?_ (hf0 v)), hr⟩
  cases v with
  | fin v => rw [hr, neg_neg]
  | inf v => exact (neg_nonpos.mpr (logv_inf_nonneg v hi)).trans (hf0 _)

/-- Choose a denominator with prescribed orders (the usual denominator up to sign). -/
lemma exists_den (x : ℚ) :
    ∃ r : ℚ, r ≠ 0 ∧ IsIntegral ℤ r ∧ height r ≤ height x ∧ IsIntegral ℤ (x * r) ∧
      ∀ v : FinPlace ℚ, logv (.fin v) r = - max (logv (.fin v) x) 0 := by
  rw [← (hasMean_pos_logv x).eq]
  obtain ⟨r, h0, hi, hh, he⟩ := exists_prescribed
    (hasMean_pos_logv x).light (fun v => le_max_right _ _) (by
      intro v
      rcases le_total (logv (.fin v) x) 0 with h | h
      · exact ⟨0, by rw [max_eq_right h, Int.cast_zero, zero_mul]⟩
      · exact ⟨-ord v x, by rw [max_eq_left h, logv_fin, Int.cast_neg, neg_mul]⟩)
  refine ⟨r, h0, hi, hh, ?_, he⟩
  by_cases hx : x = 0
  · rw [hx, zero_mul]; exact isIntegral_zero
  rw [isIntegral_iff]
  intro v
  rw [logv_mul _ hx h0, he, ← sub_eq_add_neg]
  exact sub_nonpos.mpr (le_max_left _ _)


/-! ## Costs -/

variable {A I : Type} [Fintype I]

lemma light_choice [Finite A] (c : Place ℚ → A)
    {f : A → Place ℚ → ℝ} (hf : ∀ a, Light (f a)) :
    Light fun v => f (c v) v :=
  light_iff_eventually.mpr ((eventually_all.mpr fun a => (hf a).eventually).mono
    (fun v h => h (c v)))

lemma hasMean_sum_abs_logv (y : I → ℚ) :
    HasMean (fun v => ∑ i, |logv v (y i)|) (∑ i, 2 * height (y i)) :=
  hasMean_sum (fun i _ => hasMean_abs_logv (y i))

lemma light_charge {y : I → ℚ} (hy : ∀ i, y i ≠ 0) : Light fun v => charge v y := by
  apply light_iff_eventually.mpr
  filter_upwards [eventually_all.mpr fun i => Place.eventually_one (hy i)] with v hv
  cases v with
  | inf v => rfl
  | fin v => exact ite_eq_left hv

lemma full_nonneg (v : Place ℚ) (y : I → ℚ) : 0 ≤ full v y := by
  cases v <;> rw [full]
  positivity

lemma full_le (v : Place ℚ) (y : I → ℚ) :
    full v y ≤ ∑ i, |logv v (y i)| := by
  cases v <;> rw [full]
  positivity


lemma light_full (y : I → ℚ) : Light fun v => full v y :=
  light_squeeze light_zero (hasMean_sum_abs_logv y).light
    (fun _ => full_nonneg ..) (fun _ => full_le ..)

lemma mean_full_le [Fintype A] (y : A → I → ℚ) (c : Place ℚ → A) :
    mean (fun v => full v (y (c v))) ≤ ∑ a, ∑ i, 2 * height (y a i) :=
  (light_choice c (fun a => light_full (y a))).hasMean.le
    (hasMean_sum (fun a _ => hasMean_sum_abs_logv (y a)))
    (fun v => (full_le ..).trans
      (Finset.single_le_sum (f := fun a => ∑ i, |logv v (y a i)|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ (c v))))

/-! ## Scaling and bounds -/

open Asymptotics

variable {S : Type}

namespace Scale

variable {μ : Scale S}

lemma q_surjective (μ : Scale S) : Function.Surjective μ.q := Quotient.mk_surjective

lemma q_eq {x y : S → ℚ} : μ.q x = μ.q y ↔ ∀ᶠ s in μ.l, x s = y s := Germ.coe_eq

lemma q_ne_zero {x : S → ℚ} : μ.q x ≠ 0 ↔ ∀ᶠ s in μ.l, x s ≠ 0 := by
  rw [← map_zero μ.q, Ne, q_eq]
  exact Ultrafilter.eventually_not.symm

private lemma eventually_le {f : S → ℝ} {C : ℝ}
    (h : ∀ᶠ s in μ.l, ‖f s‖ ≤ C * ‖μ.H s‖) :
    ∀ᶠ s in μ.l, f s ≤ C * μ.H s := by
  filter_upwards [μ.nonneg, h] with s hs h'
  rw [Real.norm_of_nonneg hs] at h'
  exact (le_abs_self _).trans h'


lemma big_bound {f : S → ℝ} (h : f =O[μ.l] μ.H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in μ.l, f s ≤ C * μ.H s := by
  obtain ⟨C, hC, h⟩ := h.exists_pos
  exact ⟨C, hC, eventually_le h.bound⟩

lemma little_bound {f : S → ℝ} (h : f =o[μ.l] μ.H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in μ.l, f s ≤ ε * μ.H s := eventually_le (h.bound hε)

end Scale


/-! ## Logarithmic Jacobians -/

variable {I A : Type} [Fintype I] [DecidableEq I]

namespace Menu

variable {μ : Scale S} (M : Menu μ I A)

variable [Fintype A]

lemma eventually_ne : ∀ᶠ s in μ.l, ∀ a i, M.y a i s ≠ 0 :=
  eventually_all.mpr (fun a =>
    eventually_all.mpr (fun i => Scale.q_ne_zero.mp (M.y_ne a i)))

lemma light_gain_full (s c) : Light (M.gain full s c) :=
  light_choice c fun a => (hasMean_logv (M.j a s)).light.sub (light_full (M.values s a))

lemma light_gain_charge {s : S} (hy : ∀ a i, M.y a i s ≠ 0) (c) :
    Light (M.gain charge s c) :=
  light_choice c fun a => (hasMean_logv (M.j a s)).light.sub
    (light_charge (y := M.values s a) (hy a))


lemma total_big : M.total =O[μ.l] μ.H :=
  .fun_sum (fun a _ => .fun_sum (fun i _ => (M.moderate a i).const_mul_left 2))

lemma height_le_total (s a i) : height (M.y a i s) ≤ M.total s := by
  let f b k := 2 * height (M.y b k s)
  have hf b k : 0 ≤ f b k := mul_nonneg (by norm_num) (height_nonneg _)
  calc
    _ ≤ f a i := le_mul_of_one_le_left (height_nonneg _) (by norm_num)
    _ ≤ ∑ k, f a k := Finset.single_le_sum (fun k _ => hf a k) (Finset.mem_univ i)
    _ ≤ _ := Finset.single_le_sum (f := fun b => ∑ k, f b k)
      (fun b _ => Finset.sum_nonneg (fun k _ => hf b k)) (Finset.mem_univ a)

end Menu

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Boundary_AuxiliaryCoordinates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expanding a menu with auxiliary coordinates

Given finitely many moderate auxiliary target sequences r
(nonzero values), we automatically have
independent auxiliaries

    t = r · u

for small integer perturbations u. We can extend a coordinate
system by t without affecting dlog Jacobians. More generally:

* We can multiply each auxiliary coordinate by any (moderate,
  nonzero) element of the old ground field.
* We can then multiply each old coordinate by a power of a new one.

We will use this twice; each time we supply a finite menu of choices
of such coordinate modifications and need to analyze the costs,
without having to worry about algebraic independence.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith Filter Asymptotics

variable {S : Type} {μ : Scale S}

/-! ## Plenty of small perturbations -/

lemma noise_little (μ : Scale S) (a : ℝ) :
    (fun s => height (noise μ a s : ℚ)) =o[μ.l] μ.H := by
  have hlog : (fun s => Real.log (μ.H s)) =o[μ.l] μ.H :=
    Real.isLittleO_log_id_atTop.comp_tendsto μ.tends
  refine IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨2, ?_⟩) hlog
  filter_upwards [μ.tends.eventually (eventually_ge_atTop (Real.exp a + 1))] with s hs
  have h1 : 1 ≤ μ.H s := (le_add_of_nonneg_left (Real.exp_pos a).le).trans hs
  have h0 : 0 < μ.H s := zero_lt_one.trans_le h1
  have hn : (noise μ a s : ℝ) ≤ μ.H s ^ 2 := by
    rw [noise, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ Real.exp a * μ.H s + μ.H s :=
        add_le_add (Nat.floor_le (by positivity)) h1
      _ ≤ _ := by
        rw [← add_one_mul, sq]
        gcongr
  rw [Real.norm_of_nonneg (height_nonneg _), Real.norm_of_nonneg (Real.log_nonneg h1),
    ← Int.cast_natCast, height_intCast, Int.norm_eq_abs, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _), ← Real.log_rpow h0, Real.rpow_two]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ h1) hn)


lemma noise_uncountable (μ : Scale S) :
    ¬ (Set.range fun a => μ.q (fun s => noise μ a s)).Countable := by
  suffices h : Function.Injective (fun a => μ.q (fun s => noise μ a s)) by
    intro hc
    exact Set.not_countable_univ (by simpa using hc.preimage h)
  apply Function.Injective.of_lt_imp_ne
  intro a b hab he
  have he' := Scale.q_eq.mp he
  have hpos : 0 < Real.exp b - Real.exp a := sub_pos.mpr (Real.exp_lt_exp.mpr hab)
  obtain ⟨s, heq, h0, h⟩ := (he'.and (μ.nonneg.and
    ((μ.tends.const_mul_atTop hpos).eventually (eventually_ge_atTop 1)))).exists
  have heq' : ⌊Real.exp a * μ.H s⌋₊ = ⌊Real.exp b * μ.H s⌋₊ :=
    Nat.add_right_cancel (Nat.cast_injective heq)
  have hl := Nat.lt_floor_add_one (Real.exp b * μ.H s)
  rw [← heq'] at hl
  rw [sub_mul] at h
  exact lt_irrefl _ (lt_of_lt_of_le hl
    ((add_le_add (Nat.floor_le (by positivity)) h).trans (add_sub_cancel _ _).le))


section

open Cardinal IntermediateField

variable {E : Type} [Field E]

theorem countable_field_adjoin (F : Type) [Field F] [Countable F] [Algebra F E]
    {s : Set E} (hs : s.Countable) :
    Countable (adjoin F s) :=
  mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le F s).trans
    (sup_le (sup_le mk_le_aleph0 hs.le_aleph0) le_rfl))

theorem exists_indep_in (F : Type) [Field F] [Countable F] [Algebra F E]
    (I : Type) [Countable I] {s : Set E} (hs : ¬ s.Countable) :
    ∃ a : I → E, (∀ i, a i ∈ s) ∧ AlgebraicIndependent F a := by
  obtain ⟨t, sub, ind, span⟩ := exists_basis_subset F s
  have ht : ¬ t.Countable := by
    intro ht
    have := countable_field_adjoin F ht
    exact hs ((Algebraic.countable (adjoin F t) E).mono fun z hz => mem_acl.mp (span hz))
  have lt : ℵ₀ < #t := by
    rwa [← not_le, mk_le_aleph0_iff, Set.countable_coe_iff]
  obtain ⟨e⟩ : Nonempty (I ↪ t) := show #I ≤ #t from mk_le_aleph0.trans lt.le
  exact ⟨_, fun i => sub (e i).prop, ind.comp e e.injective⟩

end

variable {I A J : Type} [Fintype I] [DecidableEq I]

/-! ## Jacobian invariance -/


namespace Menu

variable {M : Menu μ I A}

/-! ## Choosing independent auxiliaries -/

section

variable [DecidableEq J]

lemma exists_aux [Finite J] (M : Menu μ I A) (r : J → S → ℚ)
    (hr : ∀ j, μ.Moderate (r j)) (hr0 : ∀ j s, r j s ≠ 0) :
    ∃ (u : J → S → ℚ), ∃ E,
      (∀ j, (fun s => height (u j s)) =o[μ.l] μ.H) ∧
      (∀ j s, IsIntegral ℤ (u j s)) ∧ GoodAux M (r * u) E := by
  let U := Set.range (fun i => μ.q (M.y M.base i)) ∪ Set.range (fun j => μ.q (r j))
  let F := IntermediateField.adjoin ℚ U
  have hF : M.ground ≤ F := IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have : Countable F := countable_field_adjoin ℚ
    ((Set.countable_range _).union (Set.countable_range _))
  obtain ⟨x, hx, hi⟩ := exists_indep_in F J (noise_uncountable μ)
  choose a ha using hx
  let u (j) (s) : ℚ := noise μ (a j) s

  have hx0 j : x j ≠ 0 := hi.ne_zero j
  choose d hd using fun j =>
    OAI.NumberTheory.Transcendence.Fields.exists_derivation hi (fun k => if j = k then x k else 0)
  let E j := (d j).restrictScalars ℚ
  have hz j {z} (hz : z ∈ F) : ld (E j) z = 0 := by
    have hdz : E j z = 0 := (d j).map_algebraMap ⟨z, hz⟩
    rw [ld, hdz, zero_div]
  have hu j : (fun s => height (u j s)) =o[μ.l] μ.H := noise_little _ _
  have he j : μ.q ((r * u) j) = μ.q (r j) * x j := by
    rw [← ha j]
    exact map_mul μ.q (r j) (u j)
  have hr' j : μ.q (r j) ≠ 0 := Scale.q_ne_zero.mpr (.of_forall (hr0 j))
  refine ⟨u, E, hu, fun _ _ => isIntegral_natCast _,
    ⟨fun j => ?_, fun j => (hr j).mul (hu j).isBigO, fun j _ h => hz j (hF h), fun j k => ?_⟩⟩
  · rw [he]; exact mul_ne_zero (hr' j) (hx0 j)
  · have hm : μ.q (r k) ∈ F :=
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, rfl⟩)
    have hed : E j (x k) = _ := hd j k
    rw [he, ld_mul _ (hr' k) (hx0 k), hz j hm, zero_add, ld, hed]
    split
    · exact div_self (hx0 k)
    · exact zero_div _

end


/-! ## Expanding -/

namespace Expansion

variable {B : Type} (e : Expansion M J B)


/-! ## Removing noise -/

lemma coords_mul (r u : J → S → ℚ) (p k s) :
    e.coords (r * u) p k s = e.coords r p k s * e.factor u s p k := by
  cases k with
  | inr j => exact (mul_assoc (e.w p j s) _ _).symm
  | inl i =>
    simp only [coords, factor, Sum.elim_inl, z, Pi.mul_apply, Pi.pow_apply]
    rw [← mul_assoc (e.w _ _ _), mul_zpow, mul_assoc]

variable {u : J → S → ℚ}

lemma factor_integral (hu : ∀ j s, IsIntegral ℤ (u j s)) (hn : ∀ p i, 0 ≤ e.n p i) (s p k) :
    IsIntegral ℤ (e.factor u s p k) := by
  cases k with
  | inr j => exact hu j s
  | inl i =>
    rw [factor, Sum.elim_inl, ← Int.toNat_of_nonneg (hn p i), zpow_natCast]
    exact (hu _ s).pow _


lemma factor_little (hu : ∀ j, (fun s => height (u j s)) =o[μ.l] μ.H) (p k) :
    (fun s => height (e.factor u s p k)) =o[μ.l] μ.H := by
  cases k with
  | inr j => exact hu j
  | inl i =>
    have hz (x : ℚ) (n : ℤ) : height (x ^ n) = n.natAbs * height x := by
      cases n with
      | ofNat n => exact height_pow x n
      | negSucc n => exact (height_inv _).trans (height_pow x n.succ)
    simp only [factor, Sum.elim_inl, hz]
    exact (hu _).const_mul_left _

variable [Fintype J]

lemma full_subadd (r u : J → S → ℚ) (s p v) :
    full v (fun k => e.coords (r * u) p k s) ≤
      full v (fun k => e.coords r p k s) + full v (e.factor u s p) := by
  have h (x y : ℚ) : |logv v (x * y)| ≤ |logv v x| + |logv v y| := by
    by_cases h : x * y = 0
    · simp only [h, logv, map_zero, Real.log_zero, abs_zero] <;> positivity
    have h := mul_ne_zero_iff.mp h
    rw [logv_mul v h.1 h.2]
    exact abs_add_le _ _
  cases v with
  | inf => simp [full]
  | fin =>
    simp only [full, coords_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun _ _ => h _ _)


open OAI.NumberTheory.Transcendence.Arith.Gauge

private lemma choose_place {B : Type} [Nonempty B] {P : S → Place ℚ → B → Prop}
    (h : ∀ᶠ s in μ.l, ∀ v, ∃ b, P s v b) :
    ∃ b : S → Place ℚ → B, ∀ᶠ s in μ.l, ∀ v, P s v (b s v) :=
  ⟨fun s v => Classical.epsilon (P s v),
    h.mono (fun _ hs v => Classical.epsilon_spec (hs v))⟩

/-- To deduce a bound with given costs from one with full costs on expanded menus,
it suffices to find a suitable expansion and auxiliary targets r, so that locally
one can choose an expanded chart with full cost ≤ given cost. We even allow
a loss δ times the old full cost; then the global loss is δ times a height budget.

If applying a bound that requires integrality, expanded coordinates must be
integral (and powers nonnegative). The comparison of costs and the integrality
can be checked **before** perturbing r. -/
theorem transfer [Fintype A] [Fintype B] [Nonempty B] [DecidableEq J]
    (integral : Prop)
    (hstep : ∀ M' : Menu μ (I ⊕ J) (A × B), (integral → M'.Integral) → M'.Bound full)
    (r : J → S → ℚ) (hr : ∀ j, μ.Moderate (r j)) (hr0 : ∀ j s, r j s ≠ 0)
    (hi : integral → (∀ p i, 0 ≤ e.n p i) ∧ ∀ p k s, IsIntegral ℤ (e.coords r p k s))
    (c : S → Place ℚ → A) {cost : Place ℚ → (I → ℚ) → ℝ}
    (hc : ∀ᶠ s in μ.l, Light (M.gain cost s (c s))) (δ : ℝ) (hδ : 0 ≤ δ)
    (hloc : ∀ᶠ s in μ.l, ∀ v, ∃ b, full v (fun k => e.coords r (c s v, b) k s) ≤
      cost v (M.values s (c s v)) + δ * full v (M.values s (c s v)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in μ.l, mean (M.gain cost s (c s)) ≤ ε * μ.H s + δ * M.total s := by
  obtain ⟨b, hb⟩ := choose_place hloc
  let c' s v := (c s v, b s v)
  obtain ⟨u, E, hu, hui, ht⟩ := M.exists_aux r hr hr0
  let M' := e.expand ht
  have hbound : M'.Bound full := by
    apply hstep
    intro h
    refine .of_forall fun s p k => ?_
    change IsIntegral ℤ (e.coords (r * u) p k s)
    rw [e.coords_mul]
    exact ((hi h).2 p k s).mul (e.factor_integral hui (hi h).1 s p k)
  have hlittle :
      (fun s => ∑ p, ∑ k, 2 * height (e.factor u s p k)) =o[μ.l] μ.H :=
    .fun_sum fun p _ => .fun_sum fun k _ => (e.factor_little hu p k).const_mul_left _
  filter_upwards [hc, hb, hbound c' (half_pos hε), Scale.little_bound hlittle (half_pos hε)]
    with s hL hb' hM' hsmall

  have hnoise := (mean_full_le (e.factor u s) (c' s)).trans hsmall
  have hfull := mean_full_le (M.values s) (c s)
  have hm := ((M'.light_gain_full s (c' s)).hasMean.add
    (light_choice (c' s) (fun p => light_full (e.factor u s p))).hasMean).add
    ((light_choice (c s) (fun a => light_full (M.values s a))).hasMean.const_mul δ)
  conv_rhs => lhs; rw [← add_halves ε, add_mul]
  refine (hL.hasMean.le hm (fun v => ?_)).trans
    (add_le_add (add_le_add hM' hnoise) (mul_le_mul_of_nonneg_left hfull hδ))
  have h : full v (M'.values s (c' s v)) ≤ cost v (M.values s (c s v)) +
      δ * full v (M.values s (c s v)) + full v (e.factor u s (c' s v)) :=
    (e.full_subadd r u s _ v).trans (add_le_add_left (hb' v) _)
  unfold gain
  rw [show M'.j (c' s v) = M.j (c s v) from rfl]
  linarith only [h]

end Expansion
end Menu
end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Boundary_IntegralBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The integral case

Given `IntegerJacobianBound`, prove the bound with full cost assuming the coordinates
are integers. This mainly involves moving between polynomial and field
representations. In particular, the polynomial Jacobians are equal to
the dlog Jacobians times the coordinate products times a common factor;
the common factor doesn't affect the argument, by product formula.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge
open MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ## Jacobian calculations -/

section

variable {K : Type} [Field K] [CharZero K]


variable {D : I → Derivation ℚ K K} {x y : I → K}

lemma det_diffMatrix (h : jac D y ≠ 0) :
    (diffMatrix D y).det = (∏ i, y i) * jac D y := by
  rw [jac, ← Matrix.det_mul_row]
  congr 1
  ext i j
  exact (mul_div_cancel₀ _ (ne_zero_of_jac h j)).symm

lemma det_diffMatrix_ne (h : jac D y ≠ 0) : (diffMatrix D y).det ≠ 0 := by
  rw [det_diffMatrix h]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne_zero_of_jac h i) h

lemma independent (h : jac D y ≠ 0) : AlgebraicIndependent ℤ y := by
  suffices hy : AlgebraicIndependent ℚ y from hy.restrictScalars (Int.cast_injective)
  rw [OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential]
  let L := LinearMap.pi fun i => (D i).liftKaehlerDifferential
  apply LinearIndependent.of_comp L
  have he : L ∘ ((KaehlerDifferential.D ℚ K) ∘ y) = (diffMatrix D y).col :=
    funext fun _ => funext fun i => (D i).liftKaehlerDifferential_comp_D _
  rw [he]
  exact Matrix.linearIndependent_cols_of_det_ne_zero (det_diffMatrix_ne h)


omit [DecidableEq I] in
-- Adapted from `derivation_aeval` in
-- OAI/LinearAlgebra/MatrixExponent/Rectangle/Verification/Geometry/Jacobian.lean
-- (here using integer polynomials).
lemma chain_rule (δ : Derivation ℚ K K) (x : I → K) (p : MvPolynomial I ℤ) :
    δ (aeval x p) = ∑ j, aeval x (pderiv j p) * δ (x j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp,
      add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Pi.single_apply, apply_ite]

variable {Z : MvPolynomial I ℤ} {N : I → MvPolynomial I ℤ}

omit [DecidableEq I] in
lemma chain_step (δ : Derivation ℚ K K) (z : K) (P : MvPolynomial I ℤ)
    (he : aeval x P = aeval x Z * z) :
    (∑ k, aeval x (Z * pderiv k P - P * pderiv k Z) * δ (x k)) =
      (aeval x Z)^2 * δ z := by
  simp only [map_sub, map_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← chain_rule]
  rw [he, δ.leibniz, smul_eq_mul, smul_eq_mul]
  ring


lemma eval_clearedJac (hx : jac D x ≠ 0) (hy : jac D y ≠ 0)
    (h : ∀ i, aeval x (N i) = aeval x Z * y i) :
    aeval x (Jacobian.clearedJacobian Z N) =
      ((aeval x Z ^ 2) ^ Fintype.card I / (diffMatrix D x).det) * jac D y * ∏ i, y i := by
  let J := (aeval x).mapMatrix (Matrix.of fun i j =>
    Z * pderiv j (N i) - N i * pderiv j Z)
  have he : J * (diffMatrix D x).transpose =
      (aeval x Z ^ 2) • (diffMatrix D y).transpose := by
    ext i j
    rw [Matrix.mul_apply]
    exact chain_step (D j) _ _ (h i)
  have he' := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_transpose,
    det_diffMatrix hy] at he'
  rw [Jacobian.clearedJacobian, AlgHom.map_det, div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff (det_diffMatrix_ne hx)]
  exact he'.trans (by ring)

end


/-! ## Presenting the charts by polynomials -/

namespace Menu

variable {A S : Type} {μ : Scale S} (M : Menu μ I A)

lemma q_specialize (P : MvPolynomial I ℤ) :
    μ.q (M.specialize P) = aeval M.x P := by
  have he : M.specialize P = aeval (M.y M.base) P := funext fun s =>
    (comp_aeval_apply _ ((Pi.evalRingHom (fun _ => ℚ) s).toIntAlgHom) P).symm
  rw [he]
  exact comp_aeval_apply _ μ.q.toIntAlgHom P

lemma specializes_ne {P : MvPolynomial I ℤ} (h : P ≠ 0) :
    ∀ᶠ s in μ.l, M.specialize P s ≠ 0 := by
  have hi : AlgebraicIndependent ℤ M.x := independent (M.jac_ne M.base)
  rw [← Scale.q_ne_zero, M.q_specialize, ← map_zero (aeval (R := ℤ) M.x)]
  exact fun he => h (hi he)

lemma cast_eval {t : I → ℤ} {s : S} (h : ∀ i, (t i : ℚ) = M.y M.base i s)
    (P : MvPolynomial I ℤ) : (eval t P : ℚ) = M.specialize P s := by
  have he : (fun i => (t i : ℚ)) = M.values s M.base := funext h
  rw [← aeval_eq_eval, specialize, ← he]
  exact comp_aeval_apply _ (algebraMap ℤ ℚ).toIntAlgHom P


open OAI.NumberTheory.Transcendence.Exponential.Displacement (clear_of_rat_adjoin)

lemma presentation [Fintype A] :
    ∃ (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ) (r : S → ℚ),
      Z ≠ 0 ∧ (∀ a i, N a i ≠ 0) ∧ (∀ a, Jacobian.clearedJacobian Z (N a) ≠ 0) ∧
      ∀ᶠ s in μ.l,
        (∀ a i, M.specialize (N a i) s = M.specialize Z s * M.y a i s) ∧
        (∀ a, M.specialize (Jacobian.clearedJacobian Z (N a)) s =
          r s * M.j a s * ∏ i, M.y a i s) := by
  obtain ⟨Z, hZ, N', he⟩ := clear_of_rat_adjoin
    (x := M.x) (z := fun p : A × I => μ.q (M.y p.1 p.2))
    (fun p => M.generates p.1 p.2)
  let N a i := N' (a, i)
  have hN (a i) :
      aeval M.x (N a i) = aeval M.x Z * μ.q (M.y a i) := (he (a, i)).symm
  have hx : jac M.D M.x ≠ 0 := M.jac_ne M.base
  obtain ⟨r, hr⟩ := μ.q_surjective
    ((aeval M.x Z ^ 2) ^ Fintype.card I / (diffMatrix M.D M.x).det)
  have hr0 : μ.q r ≠ 0 := by
    rw [hr]
    exact div_ne_zero (pow_ne_zero _ (pow_ne_zero _ hZ)) (det_diffMatrix_ne hx)
  have hdet (a) :
      aeval M.x (Jacobian.clearedJacobian Z (N a)) = μ.q r * μ.q (M.j a) * ∏ i, μ.q (M.y a i) := by
    rw [hr, M.jacobian]
    exact eval_clearedJac hx (M.jac_ne a) (hN a)
  have nz {P : MvPolynomial I ℤ} (h : aeval M.x P ≠ 0) : P ≠ 0 := by
    rintro rfl
    exact h (map_zero _)
  refine ⟨Z, N, r, nz hZ, fun a i => nz ?_, fun a => nz ?_, eventually_and.mpr ⟨?_, ?_⟩⟩
  · rw [hN]
    exact mul_ne_zero hZ (M.y_ne a i)
  · rw [hdet]
    exact mul_ne_zero (mul_ne_zero hr0 (M.j_ne a))
      (Finset.prod_ne_zero_iff.mpr fun i _ => M.y_ne a i)
  · refine eventually_all.mpr fun a => eventually_all.mpr fun i =>
      (Scale.q_eq (y := M.specialize Z * M.y a i)).mp ?_
    rw [map_mul, M.q_specialize, M.q_specialize, hN]
  · refine eventually_all.mpr fun a => ?_
    have h : μ.q (M.specialize (Jacobian.clearedJacobian Z (N a))) = μ.q (r * M.j a * ∏ i, M.y a i) := by
      rw [map_mul, map_mul, map_prod, M.q_specialize, hdet]
    simpa only [Pi.mul_apply, Finset.prod_apply] using Scale.q_eq.mp h


/-! ## Applying the integer Jacobian bound -/

omit [DecidableEq I] in
lemma local_identity (v : Place ℚ) {z j r : ℚ} {y : I → ℚ} {t : I → ℤ}
    (ht : ∀ i, (t i : ℚ) = y i)
    (hz : z ≠ 0) (he : z = r * j * ∏ i, y i) :
    Real.log (v.abv z) - arch v (∑ i, Real.log |(t i : ℝ)|) =
    logv v r + (logv v j - full v y) := by
  rw [he, mul_ne_zero_iff] at hz
  obtain ⟨hr, hj⟩ := mul_ne_zero_iff.mp hz.1
  have hy i : y i ≠ 0 := Finset.prod_ne_zero_iff.mp hz.2 i (Finset.mem_univ i)
  rw [← logv, he, logv_mul _ hz.1 hz.2, logv_mul _ hr hj, logv_prod _ _ hy]
  cases v with
  | inf v =>
    simp_rw [← ht, logv_intCast]
    rw [full, arch_eq rfl, add_sub_cancel_right, sub_zero]
  | fin v =>
    have hn i : logv (.fin v) (y i) ≤ 0 := (isIntegral_iff _).mp
      (IsIntegrallyClosed.isIntegral_iff.mpr ⟨_, ht i⟩) v
    rw [arch_eq_zero (Place.not_isInf_fin v), sub_zero, full]
    simp only [abs_of_nonpos (hn _), Finset.sum_neg_distrib, sub_neg_eq_add, add_assoc]


theorem bound_integral [Nonempty I] [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) (hM : M.Integral) : M.Bound full := by
  classical
  intro c ε hε
  obtain ⟨B, hB, hB'⟩ := Scale.big_bound M.total_big
  obtain ⟨Z, N, r, hZ, hN, hd, he⟩ := M.presentation
  obtain ⟨P, H₀, hP, h⟩ := hInt I A Z N hZ hN hd _ (div_pos hε hB)
  have hH₀ : ∀ᶠ s in μ.l, H₀ ≤ B * μ.H s :=
    (μ.tends.const_mul_atTop hB).eventually (eventually_ge_atTop H₀)
  filter_upwards [hM, M.eventually_ne, he, hB', hH₀, M.specializes_ne hP,
    M.specializes_ne hZ, eventually_all.mpr (fun a => M.specializes_ne (hd a))]
    with s hi hy he' htotal hH hP' hZ' hd'
  choose t ht using fun a i => exists_int (hi a i)
  let x := t M.base
  have ht0 a i : t a i ≠ 0 :=
    Int.cast_ne_zero.mp (by rw [ht]; exact hy a i)
  have htH a i : |(t a i : ℝ)| ≤ Real.exp (B * μ.H s) := by
    apply (abs_le_exp_height _).trans
    rw [ht]
    exact Real.exp_le_exp.mpr ((M.height_le_total ..).trans htotal)
  have hcast (Q) : (eval x Q : ℚ) = M.specialize Q s := M.cast_eval (ht M.base) Q
  have nz {Q} (hQ : M.specialize Q s ≠ 0) : eval x Q ≠ 0 := by
    rwa [← hcast, Int.cast_ne_zero] at hQ
  have heval a i : eval x (N a i) = eval x Z * t a i := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, hcast, hcast, ht, he'.1]
  have loc (v : Place ℚ) :
      Real.log (v.abv (eval x (Jacobian.clearedJacobian Z (N (c s v))))) -
        arch v (∑ i, Real.log |(t (c s v) i : ℝ)|) =
      logv v (r s) + M.gain full s (c s) v := by
    rw [hcast]
    exact local_identity v (ht _) (hd' _) (he'.2 _)
  have est := h x t (nz hP') (ht0 _) ht0 (nz hZ') (fun a => nz (hd' a)) heval
    _ hH (htH _) htH (c s)
  rw [funext loc, ((hasMean_logv _).add (M.light_gain_full _ _).hasMean).eq,
    zero_add, ← mul_assoc, div_mul_cancel₀ _ hB.ne'] at est
  exact est

end Menu

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Boundary_TruncatedCosts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds with full and truncated costs

From the integer case, use denominator auxiliaries to get the bound
with full costs for arbitrary rational coordinates. Then use one
well-chosen auxiliary to absorb high contacts, truncating the cost.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary.Menu

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {S I A : Type} [Fintype I] [DecidableEq I] {μ : Scale S} (M : Menu μ I A)

/-! ## Denominators -/

namespace Denominator

variable [DecidableEq A]


variable (r : A × I → S → ℚ)

lemma right (p j s) :
    (expand M).coords r p (.inr j) s =
      if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 s * r j s else r j s := by
  change ((if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 else 1) * r j) s = _
  split
  · rfl
  · rw [one_mul]

lemma own (p i s) : (expand M).coords r p (.inr (p.1, i)) s = r (p.1, i) s := by
  simp [right]

lemma left (p i s) :
    (expand M).coords r p (.inl i) s = M.y p.1 i s * r (p.1, i) s := by
  change (M.y p.1 i * (expand M).coords r p (.inr (p.1, i)) ^ (1 : ℤ)) s = _
  rw [zpow_one, Pi.mul_apply, own]

lemma pair (v : Place ℚ) {x d : ℚ} (hx : x ≠ 0) (hd : d ≠ 0)
    (he : logv v d = -max (logv v x) 0) :
    |logv v (x * d)| + |logv v d| = |logv v x| := by
  rw [logv_mul v hx hd, he]
  rcases le_total (logv v x) 0 with h | h
  · rw [max_eq_right h, neg_zero, add_zero, abs_zero, add_zero]
  · rw [max_eq_left h, add_neg_cancel, abs_zero, zero_add, abs_neg]


lemma choice [Fintype A] {s : S} (hy : ∀ a i, M.y a i s ≠ 0) (hr : ∀ j, r j s ≠ 0)
    (he : ∀ j (v : FinPlace ℚ), logv (.fin v) (r j s) =
      -max (logv (.fin v) (M.y j.1 j.2 s)) 0)
    (v : Place ℚ) (a : A) :
    ∃ b, full v (fun k => (expand M).coords r (a, b) k s) = full v (M.values s a) := by
  cases v with
  | inf => exact ⟨default, rfl⟩
  | fin w =>
    let v := Place.fin w
    let b (j : A × I) := decide (0 ≤ logv v (M.y j.1 j.2 s))
    have hz (j : A × I) (hj : j.1 ≠ a) :
        logv v ((expand M).coords r (a, b) (.inr j) s) = 0 := by
      rw [right]
      dsimp only
      by_cases h : 0 ≤ logv v (M.y j.1 j.2 s)
      · rw [ite_eq_left ⟨hj, decide_eq_true h⟩, logv_mul v (hy _ _) (hr _), he, max_eq_left h,
          add_neg_cancel]
      · rw [ite_eq_right (fun he' => h (of_decide_eq_true he'.2)), he,
          max_eq_right (not_le.mp h).le, neg_zero]

    use b
    rw [full, full, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [left, own]
      exact pair v (hy _ _) (hr _) (he (a, i) w)
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun i _ => abs_eq_zero.mpr (hz (a', i) ha')

end Denominator


open Denominator in
theorem bound_full [Nonempty I] [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) : M.Bound full := by
  classical
  intro c ε hε
  choose r hr0 hi hh hnum he using fun (j : A × I) s => exists_den (M.y j.1 j.2 s)
  have hr j : μ.Moderate (r j) :=
    Scale.moderate_of_le (M.moderate j.1 j.2) (hh j)
  have hint p k s : IsIntegral ℤ ((expand M).coords r p k s) := by
    cases k with
    | inl i =>
      rw [left]
      exact hnum (p.1, i) s
    | inr j =>
      rw [right]
      split
      · exact hnum j s
      · exact hi j s
  simpa only [zero_mul, add_zero] using
    (expand M).transfer True (fun M' hi' => M'.bound_integral hInt (hi' trivial)) r hr hr0
      (fun _ => ⟨fun _ _ => zero_le_one, hint⟩) c
      (.of_forall (fun s => M.light_gain_full s _)) 0 le_rfl (by
        filter_upwards [M.eventually_ne] with s hy v
        obtain ⟨b, hb⟩ := choice M r hy (fun j => hr0 j s) (fun j => he j s) v (c s v)
        exact ⟨b, by rw [zero_mul, add_zero, hb]⟩)
      hε


/-! ## Truncation -/

namespace Truncate

variable {N : ℤ}

lemma shift (hN : 0 < N) {d m : ℤ} (hd : |d| ≤ m) :
    ∃ n : Set.Icc (-N) N, (|d + n.val * ⌈(m : ℝ) / N⌉| : ℤ) ≤ (m : ℝ) / N := by
  rcases ((abs_nonneg d).trans hd).eq_or_lt with h | hm
  · subst m
    have hd' : d = 0 := abs_nonpos_iff.mp hd
    exact ⟨⟨0, neg_nonpos.mpr hN.le, hN.le⟩, by simp [hd']⟩
  let k := ⌈(m : ℝ) / N⌉
  have hk : 0 < k := Int.ceil_pos.mpr (by positivity)
  have hmk : m ≤ N * k := by
    have h : (m : ℝ) ≤ N * (k : ℝ) :=
      (div_le_iff₀' (by positivity : 0 < (N : ℝ))).mp (Int.le_ceil _)
    exact_mod_cast h
  refine ⟨⟨-(d / k), neg_le_neg ?_, neg_le.mp ?_⟩, ?_⟩
  · exact Int.ediv_le_of_le_mul hk ((abs_le.mp hd).2.trans hmk)
  · exact Int.le_ediv_of_mul_le hk (by rw [neg_mul]; exact (neg_le_neg hmk).trans (abs_le.mp hd).1)
  · apply le_of_lt
    rw [← Int.lt_ceil]
    change |d + -(d / k) * k| < k
    rw [neg_mul, ← sub_eq_add_neg, ← eq_sub_of_add_eq (Int.emod_add_ediv_mul _ _),
      abs_of_nonneg (Int.emod_nonneg _ hk.ne')]
    exact Int.emod_lt_of_pos _ hk


section

omit [DecidableEq I]

variable (v : FinPlace ℚ) (y : I → ℚ)

lemma mass_nonneg : 0 ≤ mass v y := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma full_mass : full (.fin v) y = mass v y * step v := by
  simp only [full, logv_fin, abs_neg, abs_mul, abs_of_pos (step_pos v),
    mass, Int.cast_sum, Int.cast_abs, Finset.sum_mul]

lemma fee_nonneg (hN : 0 < N) (v : Place ℚ) (y : I → ℚ) : 0 ≤ fee N v y := by
  cases v with
  | inf => exact le_rfl
  | fin v =>
    have hm := mass_nonneg v y
    have hk : 0 ≤ k N v y := Int.ceil_nonneg (by positivity)
    rw [fee]
    exact mul_nonneg (by positivity) (step_pos v).le


lemma fee_le_full (hN : 0 < N) (v : Place ℚ) (y : I → ℚ) : fee N v y ≤ full v y := by
  cases v with
  | inf => exact le_rfl
  | fin v =>
    have hm := mass_nonneg v y
    have hk : k N v y ≤ mass v y :=
      Int.ceil_le.mpr (div_le_self (by positivity)
        (by exact_mod_cast (show 1 ≤ N from hN)))
    rw [fee, full_mass]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (step_pos v).le

lemma fee_le_charge_add :
    fee N (.fin v) y ≤ charge (.fin v) y + full (.fin v) y / N := by
  rw [charge]
  split
  · rename_i h
    have hf : full (.fin v) y = 0 := by simp [full, logv, h]
    have hm : mass v y = 0 := by
      simpa [full_mass, (step_pos v).ne'] using hf
    simp [fee, k, hm, hf]
  · rw [fee, full_mass]
    refine (mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one _).le (step_pos v).le).trans ?_
    rw [add_mul, one_mul, div_mul_eq_mul_div, add_comm]; exact le_rfl


lemma exists_shift (hN : 0 < N) {d : ℚ} (hd : d ≠ 0)
    (he : logv (.fin v) d = - fee N (.fin v) y) (i : I) (hi : y i ≠ 0) :
    ∃ n : Set.Icc (-N) N, |logv (.fin v) (y i * d ^ n.val)| ≤ full (.fin v) y / N := by
  have hm : |ord v (y i)| ≤ mass v y :=
    Finset.single_le_sum (f := fun i => |ord v (y i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨n, hn⟩ := shift hN hm
  use n
  push_cast at hn
  rw [logv_mul _ hi (zpow_ne_zero _ hd), logv_zpow, he, logv_fin, fee, mul_neg,
    ← mul_assoc, ← neg_add, abs_neg, ← add_mul, abs_mul, abs_of_pos (step_pos v),
    full_mass, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hn (step_pos v).le

end


lemma choice (hN : 0 < N) {r : S → ℚ} {s : S} {a : A} (hy : ∀ i, M.y a i s ≠ 0)
    (hr : r s ≠ 0) (v : Place ℚ)
    (he : ∀ w : FinPlace ℚ, v = .fin w → logv v (r s) = - fee N v (M.values s a)) :
    ∃ b, full v (fun k => (expand M N).coords (fun _ => r) (a, b) k s) ≤
      charge v (M.values s a) + ((Fintype.card I + 1 : ℝ)/N) * full v (M.values s a) := by
  cases v with
  | inf =>
    refine ⟨fun _ => ⟨0, neg_nonpos.mpr hN.le, hN.le⟩, ?_⟩
    simp [full, charge]
  | fin w =>
    let v := Place.fin w
    let y := M.values s a
    choose b hb using fun i => exists_shift w y hN hr (he w rfl) i (hy i)
    use b
    have hb' :
        (∑ i, |logv v (y i * r s ^ (b i).val)|) ≤ Fintype.card I * (full v y / N) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

    have hd : |logv v (r s)| ≤ charge v y + full v y / N := by
      rw [he w rfl, abs_neg, abs_of_nonneg (fee_nonneg hN ..)]
      exact fee_le_charge_add _ _
    rw [full, Fintype.sum_sum_type]
    simp only [expand, Expansion.coords, Expansion.z, Sum.elim_inl, Sum.elim_inr, one_mul,
      Pi.mul_apply, Pi.pow_apply, Pi.one_apply, Fintype.sum_unique]
    refine (add_le_add hb' hd).trans ?_
    change _ ≤ charge v y + _ * full v y
    exact le_of_eq (by ring)


lemma auxiliary [Fintype A] (hN : 0 < N) (s : S) (c : Place ℚ → A) :
    ∃ d : ℚ, d ≠ 0 ∧ height d ≤ M.total s ∧
      ∀ v : FinPlace ℚ, logv (.fin v) d = - fee N (.fin v) (M.values s (c (.fin v))) := by
  let f v := fee N v (M.values s (c v))
  have hf0 v : 0 ≤ f v := fee_nonneg hN _ _
  have hf v : f v ≤ full v (M.values s (c v)) := fee_le_full hN _ _
  have hL := light_choice c (fun a => light_full (M.values s a))
  have hl : Light f := light_squeeze light_zero hL hf0 hf
  obtain ⟨d, hd, -, hh, he⟩ := exists_prescribed hl hf0
    (fun v => ⟨k N v (M.values s (c (.fin v))), rfl⟩)
  exact ⟨d, hd, (hh.trans (hl.hasMean.le hL.hasMean hf)).trans (mean_full_le _ c), he⟩

end Truncate


open Truncate

/-- The bound with truncated cost. -/
theorem bound_charge [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) : M.Bound charge := by
  intro c ε hε
  -- absorb the loss δ = (n+1)/N
  obtain ⟨C, hC, htot⟩ := Scale.big_bound M.total_big
  obtain ⟨N, h⟩ := exists_int_gt (((Fintype.card I : ℝ) + 1) * C / (ε / 2))
  have hN' : 0 < (N : ℝ) := lt_trans (by positivity) h
  have hN : 0 < N := by exact_mod_cast hN'
  let δ := ((Fintype.card I : ℝ) + 1) / N
  have hδ : δ * C ≤ ε / 2 := by
    unfold δ
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀' hN').mpr ((div_le_iff₀ (half_pos hε)).mp h.le)
  have hδ0 : 0 ≤ δ := by unfold δ; positivity

  choose r hr0 hh he using fun s => auxiliary M hN s (c s)
  have hr := Scale.moderate_of_le M.total_big hh
  have hL : ∀ᶠ s in μ.l, Light (M.gain charge s (c s)) :=
    M.eventually_ne.mono fun _ hy => M.light_gain_charge hy _
  have : Nonempty (Set.Icc (-N) N) := ⟨⟨0, neg_nonpos.mpr hN.le, hN.le⟩⟩

  have hbound := (expand M N).transfer False (fun M' _ => M'.bound_full hInt)
    (fun _ => r) (fun _ => hr) (fun _ => hr0) False.elim c hL δ hδ0 (by
      filter_upwards [M.eventually_ne] with s hy v
      exact choice M hN (hy _) (hr0 s) v (by rintro w rfl; exact he s w)) (half_pos hε)
  filter_upwards [hbound, htot, μ.nonneg] with s hb hs h0
  have hloss : δ * M.total s ≤ ε / 2 * μ.H s := by
    refine (mul_le_mul_of_nonneg_left hs hδ0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ h0
  exact hb.trans ((add_le_add le_rfl hloss).trans (by rw [← add_mul, add_halves]))

end OAI.NumberTheory.Vojta.Geometry.Boundary.Menu

/-! ## Formulation on purely transcendental fields -/

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open Filter OAI.NumberTheory.Transcendence.Arith

variable {S E I : Type} {μ : Scale S}
    [Field E] [Algebra ℚ E] [Fintype I] [DecidableEq I]

lemma det_ne (b : Module.Basis I E Ω[E⁄ℚ]) {x : I → E} (hx : AlgebraicIndependent ℚ x) :
    b.det (fun i => dlog ℚ (x i)) ≠ 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have h : LinearIndependent E (fun i => dlog ℚ (x i)) :=
    (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp hx).units_smul
      (fun i => Units.mk0 _ (inv_ne_zero (hx.ne_zero i)))
  rw [b.det_apply, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  exact h.map' b.equivFun.toLinearMap b.equivFun.ker


lemma det_directions (φ : E →+* μ.K) (b : Module.Basis I E Ω[E⁄ℚ]) :
    ∃ D : I → Derivation ℚ μ.K μ.K, ∀ y : I → E,
      φ (b.det (fun i => dlog ℚ (y i))) = jac D (fun i => φ (y i)) := by
  let := φ.toAlgebra
  have : IsScalarTower ℚ E μ.K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let d i := (b.coord i).compDer (KaehlerDifferential.D ℚ E)
  have h : AlgebraicIndependent E (0 : Empty → μ.K) := algebraicIndependent_empty_type
  choose D hd _ using fun i =>
    OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation h (d i) 0
  refine ⟨D, fun y => ?_⟩
  rw [b.det_apply, φ.map_det, jac]
  congr 1
  ext i j
  change φ (b.coord i (dlog ℚ (y j))) = D i (φ (y j)) / φ (y j)
  have he : D i (φ (y j)) = φ (b.coord i (KaehlerDifferential.D ℚ E (y j))) :=
    hd i (y j)
  rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, he, div_eq_inv_mul]


lemma Menu.Bound.uniform {A : Type} [Nonempty A] {M : Menu μ I A}
    {cost} (hb : M.Bound cost) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in μ.l, ∀ c, Gauge.mean (M.gain cost s c) ≤ ε * μ.H s := by
  let P s c := Gauge.mean (M.gain cost s c) ≤ ε * μ.H s
  let c s := Classical.epsilon (fun d => ¬ P s d)
  filter_upwards [hb c hε] with s hs d
  by_contra hd
  exact Classical.epsilon_spec (p := fun d => ¬ P s d) ⟨d, hd⟩ hs

omit [Fintype I] [DecidableEq I] in
lemma generated (φ : E →+* μ.K) {x : I → E}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (z : E) :
    φ z ∈ IntermediateField.adjoin ℚ (Set.range fun i => φ (x i)) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun i => φ (x i))
  have h : ⊤ ≤ F.comap φ.toRatAlgHom := by
    rw [← hx, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    change φ (x i) ∈ F
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  exact h (show z ∈ (⊤ : IntermediateField ℚ E) from trivial)


/-- From the integer Jacobian bound to the rational log Jacobian bound
with truncated cost. -/
theorem rational (hInt : Jacobian.IntegerJacobianBound) : RationalLogJacobianBound := by
  intro S u H hH E _ _ φ ev hφ hmod I _ _ x hx hgen b A _ _ y j hj hj0 ε hε
  have heq : j = _ := funext hj
  subst j
  let μ : Scale S := ⟨u, H, hH⟩
  let f : E →+* μ.K := φ
  have hf z : μ.q (ev z) = f z := (hφ z).symm
  obtain ⟨D, hd⟩ := det_directions f b
  let y' (a : Option A) := a.elim x y
  let M : Menu μ I (Option A) := {
    D := D
    y := fun a i => ev (y' a i)
    j := fun a => ev (b.det (fun i => dlog ℚ (y' a i)))
    jacobian a := by simp only [hf]; exact hd (y' a)
    j_ne a := by
      rw [hf]
      apply (map_ne_zero _).mpr
      cases a with
      | none => exact det_ne b hx
      | some a => exact hj0 a
    moderate _ _ := Scale.moderate_of_bound (hmod _)
    base := none
    generates a i := by simp only [hf]; exact generated f hgen _
  }
  filter_upwards [(M.bound_charge hInt).uniform hε] with s hs c
  have h := hs (fun v => some (c v))
  simp only [Gauge.mean_place, Place.rat_weight, one_mul] at h
  exact h

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Height_Metric
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.pt_conj _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal properties of Weil heights

Including finite support of local formulas, group operations and pullback;
local estimates for any regular section along ultrafilters with center.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Arith

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {L M : X.Line}

namespace HeightMetric

variable {F : Type} [Field F] [NumberField F]

lemma height_principal (s : X.Rawˣ) (x : X.pt F) :
    (principal s).height x = 0 :=
  Place.product_formula (x.eval s)

end HeightMetric

namespace IsWeil

variable {h k : X → ℝ}

lemma principal (s : X.Rawˣ) : IsWeil (X.principalLine s) (fun _ => 0) :=
  ⟨HeightMetric.principal s, 0, fun _ => by simp [HeightMetric.height_principal]⟩

lemma one : IsWeil (1 : X.Line) (fun _ => 0) := by
  simpa only [map_one] using principal (1 : X.Rawˣ)

lemma iso (hh : IsWeil L h) (e : L.Isomorphic M) : IsWeil M h := by
  obtain ⟨s, rfl⟩ := e
  simpa only [zero_add] using (principal s).mul hh

lemma pow (hh : IsWeil L h) (n : ℕ) : IsWeil (L ^ n) (fun x => n * h x) := by
  induction n with
  | zero => simpa using (one (X := X))
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul hh

end IsWeil

variable (S : CenterSpec) {K : Type} [Field K] [NumberField K]

namespace IsWeil

include S

lemma lower_big {h : X → ℝ} (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π] (hL : Big L) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ C : ℝ,
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F), x.support ∉ Z → C ≤ h x.support := by
  obtain ⟨n, hn, s, hs, ⟨x, hx⟩, _⟩ := hL
  obtain ⟨C, hC⟩ := (hh.pow n).lower S π hs
  refine ⟨_, (X.unitOpen s).isOpen.isClosed_compl, ?_, C / n, fun y hy => ?_⟩
  · intro he
    exact he.ge (Set.mem_univ x) (hs.mem_unitOpen.mpr hx)
  · exact (div_le_iff₀' (by positivity)).mpr (hC y (hs.mem_unitOpen.mp (not_not.mp hy)))

end IsWeil

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_Big
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Big line bundles: basic API

High powers twisted by any fixed bundle have a section with nonempty affine unit locus
contained in any prescribed nonempty open (on an irreducible qcqs scheme).
-/

section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle Filter

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {L M : X.Line}

variable [IrreducibleSpace X]

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.Reg.isUnit_gen {s : X.Raw}
    (hs : L.Reg s) (hx : ∃ x, IsUnit (s x)) : IsUnit (s (genericPoint X)) := by
  obtain ⟨x, hx⟩ := hx
  exact hs.mem_unitOpen.mp (((genericPoint_spec X).mem_open_set_iff (X.unitOpen s).isOpen).mpr
    ⟨x, trivial, hs.mem_unitOpen.mpr hx⟩)

variable [CompactSpace X] [QuasiSeparatedSpace X]

-- Next two proofs adapted from Transcendence.Geo.Proj.AmplePowers.
-- As for IsAmple.exists_unitOpen_le, at the generic point.
lemma Big.exists_unitOpen_le (h : Big L) {U : X.Opens} (hU : genericPoint X ∈ U) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw, (L^n).Reg s ∧ genericPoint X ∈ X.unitOpen s ∧
      IsAffineOpen (X.unitOpen s) ∧ X.unitOpen s ≤ U := by
  obtain ⟨d, hd, t, ht, hu, ha⟩ := h
  obtain ⟨b, hi, hb⟩ := ha.exists_basicOpen_le (⟨_, hU⟩ : U)
    (ht.mem_unitOpen.mpr (ht.isUnit_gen hu))
  obtain ⟨n, hn, s, hs, -, e⟩ :=
    ((eventually_gt_atTop 0).and (ht.eventually_extend_func (X.regOn_rawOf _ b))).exists
  rw [Scheme.unitOpen_rawOf, inf_eq_right.mpr (X.basicOpen_le b)] at e
  refine ⟨d*n, Nat.mul_pos hd hn, s, by rwa [pow_mul], ?_⟩
  rw [e]
  exact ⟨hb, ha.basicOpen b, hi⟩

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Height_LinearSystems
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height comparisons for linear systems, and finiteness

Compare a Weil height with the ordinary absolute logarithmic projective
height of the values of a finite family of sections (upper bound for the
latter off base locus; equality up to bounded error in the basepoint-free
case). Use to control values of regular functions on a principal open,
by clearing denominators. Deduce our bigness bound and Northcott.
-/

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Arith

section

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {L : X.Line} {h : X → ℝ}
variable (S : CenterSpec) {ι : Type} [Finite ι] {s : ι → X.Raw}

namespace IsWeil

include S

lemma projective_le (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    (hs : ∀ j, L.Reg (s j)) :
    ∃ B : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      (fun j => x.eval (s j)) ≠ 0 →
        projectiveHeight (fun j => x.eval (s j)) ≤ h x.support + B := by
  obtain ⟨m, C, hm⟩ := hh
  choose D hD using fun j => m.uniform_upper S π (hs j)
  obtain ⟨E, hE⟩ := (Set.finite_range D).bddAbove
  refine ⟨C + ∑ᶠ b, E b, ?_⟩
  intro F _ _ x hn
  let t := fun j => x.eval (s j)
  have ht := Set.finite_range t
  have : Nonempty ι := (Function.ne_iff.mp hn).nonempty
  have loc (v : Place F) :
      Real.log (v.abvMax t) - m.price x v ≤ E v.base := by
    obtain ⟨j, hj⟩ := v.exists_eq_abvMax ht
    rw [← hj]
    refine (hD j x v ?_).trans (hE (Set.mem_range_self j) v.base)
    exact v.abv.pos_iff.mp (hj.symm ▸ v.abvMax_pos ht hn)
  have glob := E.weighted_sub_le (Place.hasFiniteSupport_log_abvMax ht) (m.finite_price x) loc
  unfold Place.abvMax at glob
  rw [← Place.logHeight_eq t ht, ← projectiveHeight_eq ht, ← HeightMetric.height] at glob
  change projectiveHeight t ≤ _
  linarith only [glob, (abs_le.mp (hm x)).1]

lemma eval_unitOpen (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    {p r : X.Raw} (hp : L.Reg p) (hr : X.RegOn (X.unitOpen p) r) :
    ∃ (n : ℕ) (_ : 0 < n) (C : ℝ),
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
        x.support ∈ X.unitOpen p → height (x.eval r) ≤ n * h x.support + C := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨n, hn, w, hw, he, _⟩ :=
    ((eventually_gt_atTop 0).and (hp.eventually_extend_func hr)).exists
  let g (i : Option Unit) := Option.elim i (p^n) (fun _ => w)
  have hg : ∀ i, (L^n).Reg (g i) := by
    rintro (_ | _)
    · exact hp.pow n
    · exact hw
  obtain ⟨C, hC⟩ := (hh.pow n).projective_le S π hg
  refine ⟨n, hn, C, ?_⟩
  intro F _ _ x hx
  let a := x.eval (p^n)
  have ha : a ≠ 0 := by
    unfold a
    rw [map_pow]
    exact pow_ne_zero _ ((hp.mem_unitOpen.mp hx).map x.evalOs).ne_zero
  let y (i : Option Unit) := Option.elim i (1 : F) (fun _ => x.eval r)
  have e : (fun i => x.eval (g i)) = fun i => a * y i := by
    funext i
    cases i with
    | none => exact (mul_one _).symm
    | some =>
      change x.eval w = x.eval (p^n) * x.eval r
      rw [← map_mul]
      exact x.eval_congr (he _ hx)
  change projectiveHeight y ≤ _
  rw [← projectiveHeight_mul (Set.finite_range _) ha, ← e]
  exact hC x (Function.ne_iff.mpr ⟨none, ha⟩)

lemma eval_big [IsIntegral X] (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    (hL : Big L) {r : X.Raw} (hr : X.RegAt (genericPoint X) r) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ (n : ℕ) (_ : 0 < n) (C : ℝ),
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
        x.support ∉ Z → height (x.eval r) ≤ n * h x.support + C := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨U, hU, hr⟩ := hr.exists_regOn
  obtain ⟨m, hm, p, hp, hne, _, hle⟩ := hL.exists_unitOpen_le hU
  obtain ⟨n, hn, C, hC⟩ := (hh.pow m).eval_unitOpen S π hp (hr.mono hle)
  refine ⟨_, (X.unitOpen p).isOpen.isClosed_compl, ?_, n*m, Nat.mul_pos hn hm, C, fun x hx => ?_⟩
  · intro he
    exact he.ge (Set.mem_univ _) hne
  · rw [Nat.cast_mul, mul_assoc]
    exact hC x (not_not.mp hx)

variable {F : Type} [Field F] [NumberField F]

omit S in
private lemma finite_height (C : ℝ) : {a : F | height a ≤ C}.Finite := by
  refine (NumberField.finite_setOfPred_logHeight₁_le F (C * Module.finrank ℚ F)).subset ?_
  intro a (ha : height a ≤ C)
  rw [height_eq] at ha
  exact (div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos)).mp ha

lemma northcott_on (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    {p : X.Raw} (hp : L.Reg p) (ha : IsAffineOpen (X.unitOpen p)) (C : ℝ) :
    {x : X.pt F | x.support ∈ X.unitOpen p ∧ h x.support ≤ C}.Finite := by
  obtain ⟨c, he⟩ := AChart.exists_chart π ha
  have hr (i : c.I) : X.RegOn (X.unitOpen p) (c.z i) := he ▸ c.reg i
  choose n hn B hB using fun i => hh.eval_unitOpen S π hp (hr i)
  let read (x : X.pt F) := ((π.pt x).toRingHom, c.ev x)
  refine Set.Finite.of_finite_image (f := read) ?_ ?_
  · refine (Set.finite_univ.prod
      (Set.Finite.pi' (fun i => finite_height (n i * C + B i)))).subset ?_
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨Set.mem_univ _, fun i => (hB i x hx).trans (by gcongr)⟩
  · rintro x ⟨hx, _⟩ y ⟨hy, _⟩ e
    refine c.pt_ext (by rwa [he]) (by rwa [he]) ?_ (congrArg Prod.snd e)
    simpa [read] using congrArg (fun a => Sp.pt a.1) e

lemma northcott (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    (ha : L.IsAmple) (C : ℝ) :
    {x : X.pt F | h x.support ≤ C}.Finite := by
  obtain ⟨n, _, J, _, p, hp, ha⟩ := ha.exists_generates
  refine (Set.finite_iUnion fun i : J =>
    (hh.pow n).northcott_on S π (hp.reg i) (ha i) (n*C)).subset ?_
  intro x (hx : h _ ≤ C)
  obtain ⟨i, hi⟩ := hp.exists_isUnit x.support
  exact Set.mem_iUnion.mpr ⟨i, (hp.reg i).mem_unitOpen.mpr hi,
    mul_le_mul_of_nonneg_left hx (by positivity)⟩

end IsWeil

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Boundary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line of a boundary

`Cuts I L s` means the regular section `s` of `L` cuts out `I`.
For effective Cartier `I`, this characterizes the pair up to isomorphism.
We realize our chosen section and line, and compare under basic operations.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence LineBundle
open scoped nonZeroDivisors

variable {I J : X.IdealSheafData} {L M : X.Line} {s t : X.Raw}

variable {D : Set X} {E : Set Y}

lemma cuts_boundary (h : (boundaryIdeal D).IsCartier) :
    Cuts (boundaryIdeal D) (boundaryLine D) (boundarySection D) :=
  cuts_cartier h

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Height_HeightAndCounting
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Model heights and truncated counting -/

open AlgebraicGeometry CategoryTheory NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

theorem heightSpec : HeightSpec where
  toCenterSpec := centerSpec
  finite_price m := m.finite_price
  one := IsWeil.one
  iso := IsWeil.iso
  mul := IsWeil.mul
  div := IsWeil.div
  pow := IsWeil.pow
  pull := IsWeil.pull
  exists_height π _ L := by
    have cv := cvHeights π
    obtain ⟨h, hh, _⟩ := cv.exactHeight (cv.model L).some (cv.metric L).some
    exact ⟨h, hh⟩
  lower π _ _ _ hh := hh.lower centerSpec π
  lower_big π _ _ _ hh := hh.lower_big centerSpec π
  eval_big π _ _ _ hh := hh.eval_big centerSpec π
  northcott π _ _ _ hh ha := hh.northcott centerSpec π ha

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_Matrices
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix Module OAI.LinearAlgebra.GeneralLinear

variable {n : ℕ}

/-! ## Upper block and block diagonal group -/

variable {α : Type} [LinearOrder α]

section

variable {R S : Type} [CommRing R] [CommRing S] {w : Fin n → α} {g : Gn n R}

lemma diag_mem_levi (u : Fin n → Rˣ) : Gn.diag u ∈ levi R w :=
  mem_levi.mpr fun _ _ h => diagonal_apply_ne _ (ne_of_apply_ne _ h)

lemma map_mem_par (h : g ∈ par R w) (f : R →+* S) : Gn.map f g ∈ par S w :=
  BlockTriangular.map f h

lemma map_mem_levi (h : g ∈ levi R w) (f : R →+* S) : Gn.map f g ∈ levi S w :=
  ⟨map_mem_par h.1 f, map_mem_par h.2 f⟩

lemma N_le_par (hw : Monotone w) : Gn.N n R ≤ par R w := by
  intro g hg
  refine mem_par.mpr fun i j hij => ?_
  have h := hw.reflect_lt hij
  exact ((Gn.mem_N g).mp hg h.le).trans (Matrix.one_apply_ne h.ne')

end

/-! ## Lifting invertible matrices -/

lemma mem_range_gn_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (g : Gn n S) :
    g ∈ (Gn.map f).range ↔
      (∀ i j, g i j ∈ Set.range f) ∧ (∀ i j, g⁻¹ i j ∈ Set.range f) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [← map_inv]
    exact ⟨fun i j => ⟨_, rfl⟩, fun i j => ⟨_, rfl⟩⟩
  · rintro ⟨h, h'⟩
    choose x hx using h
    choose y hy using h'
    have X : (of x).map f = g.val := Matrix.ext hx
    have Y : (of y).map f = g⁻¹.val := Matrix.ext hy
    have XY : of x * of y = 1 := map_injective hf (by simp [X, Y])
    have YX : of y * of x = 1 := map_injective hf (by simp [X, Y])
    exact ⟨⟨_, _, XY, YX⟩, Units.ext X⟩

variable {K : Type} [Field K]

lemma mem_glInt {O : ValuationSubring K} {g : Gn n K} :
    g ∈ glInt n O ↔ (∀ i j, g i j ∈ O) ∧ (∀ i j, g⁻¹ i j ∈ O) := by
  simpa [glInt] using mem_range_gn_map O.subtype Subtype.val_injective g

lemma tinv_mem_glInt {O : ValuationSubring K} {g : Gn n K} (h : g ∈ glInt n O) :
    Gn.tinv g ∈ glInt n O := by
  rw [mem_glInt] at *
  exact ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩

lemma perm_mem_glInt (O : ValuationSubring K) (p : Equiv.Perm (Fin n)) :
    Gn.perm K p ∈ glInt n O := by
  have a (q : Equiv.Perm (Fin n)) (i j) : Gn.perm K q i j ∈ O := by
    rw [Gn.perm_apply]
    split <;> simp
  rw [mem_glInt, ← map_inv]
  exact ⟨a _, a _⟩

open Elimination

private lemma left_mem_glInt (O : ValuationSubring K) {A : Mat n n K} {i j : Fin n}
    (h0 : A i j ≠ 0)
    (h : ∀ r, A r j ≠ 0 → O.valuation (A r j) ≤ O.valuation (A i j)) :
    left A i j ∈ glInt n O := by
  have h1 (a b : Fin n) : (1 : Mat n n K) a b ∈ O := by simp [one_apply]; split <;> simp
  have h2 (a b) : op i (fun r => A r j / A i j) a b ∈ O := by
    rw [op_apply]
    split
    · by_cases h' : A a j = 0
      · simp [h']
      rw [← O.valuation_le_one_iff, map_div₀,
        div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr h0))]
      exact h _ h'
    · simp
  rw [mem_glInt, val_left, val_left_inv]
  exact ⟨fun a b => O.sub_mem (h1 ..) (h2 ..), fun a b => add_mem (h1 ..) (h2 ..)⟩

private lemma right_mem_glInt (O : ValuationSubring K) {A : Mat n n K} {i j : Fin n}
    (h0 : A i j ≠ 0)
    (h : ∀ c, A i c ≠ 0 → O.valuation (A i c) ≤ O.valuation (A i j)) :
    right A i j ∈ glInt n O :=
  tinv_mem_glInt ((glInt n O).inv_mem (left_mem_glInt O (A := Aᵀ) (i := j) (j := i) h0 h))

lemma iwasawa (O : ValuationSubring K) (g : Gn n K) :
    ∃ x ∈ par K id, ∃ y ∈ glInt n O, g = x * y := by
  have piv : Pivotable (Gn.N n K) (glInt n O) :=
    pivotable_N (fun A i j => O.valuation (A i j)) (fun _ _ _ => right_mem_glInt O)
  obtain ⟨x, hx, y, hy, u, p, rfl⟩ := piv.decomp g
  exact ⟨_, (par K id).mul_mem (N_le_par monotone_id hx) (diag_mem_levi u).1,
    _, (glInt n O).mul_mem (perm_mem_glInt O p) hy, mul_assoc ..⟩

private lemma elim_mem_levi {w : Fin n → α} {g : Gn n K} (h : g ∈ levi K w)
    {i j : Fin n} (hij : g i j ≠ 0) :
    left g.val i j ∈ levi K w ∧ right g.val i j ∈ levi K w := by
  rw [mem_levi] at h
  have e : w i = w j := by_contra fun hn => hij (h hn)
  constructor <;> refine mem_levi.mpr fun a b hne => ?_
  · rw [val_left, Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hne), op_apply]
    split
    · rename_i hb
      have ha : w a ≠ w j := by simpa [hb.1, e] using hne
      rw [h ha, zero_div, sub_zero]
    · exact sub_zero _
  · rw [val_right, Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hne), transpose_apply, op_apply]
    split
    · rename_i ha
      have hb : w i ≠ w b := by simpa [ha.1, e] using hne
      rw [h hb, zero_div, sub_zero]
    · exact sub_zero _

private lemma reduced_inside (G H : Subgroup (Gn n K)) (hHG : H ≤ G)
    (piv : ∀ A ∈ G, (∃ i j, Bad A.val i j) →
      ∃ i j, Bad A.val i j ∧ left A.val i j ∈ H ∧ right A.val i j ∈ H)
    {g : Gn n K} (hg : g ∈ G) :
    ∃ x ∈ H, ∃ y ∈ H, Reduced (x * g * y).val := by
  let s (B : Mat n n K) : Set (Fin n × Fin n) := {ij | Isolated B ij.1 ij.2}
  let S := {t | ∃ x ∈ H, ∃ y ∈ H, t = s (x * g * y).val}
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hmax⟩ := S.toFinite.exists_maximal
    ⟨_, 1, H.one_mem, 1, H.one_mem, rfl⟩
  let B := x * g * y
  refine ⟨x, hx, y, hy, ?_⟩
  intro r c hne
  by_contra hn
  obtain ⟨i, j, hij, hL, hR⟩ := piv B (G.mul_mem (G.mul_mem (hHG hx) hg) (hHG hy))
    ⟨r, c, hne, hn⟩
  have hS : s (clearPivot B.val i j) ∈ S :=
    ⟨_, H.mul_mem hL hx, _, H.mul_mem hy hR, by simp [clearPivot, B, Matrix.mul_assoc]⟩
  have he : s (clearPivot B.val i j) ⊆ s B.val :=
    hmax hS (fun _ => clearPivot_preserves hij)
  exact hij.not_iso (he (a := (i, j)) (isolated_clearPivot hij.ne))

lemma cartan {w : Fin n → α} (O : ValuationSubring K)
    {g : Gn n K} (h : g ∈ levi K w) :
    ∃ x ∈ levi K w ⊓ glInt n O, ∃ y ∈ levi K w ⊓ glInt n O,
      ∃ u, g = x * Gn.diag u * y := by
  let G := levi K w
  let H := G ⊓ glInt n O
  obtain ⟨x, hx, y, hy, r⟩ := reduced_inside G H inf_le_left (by
    intro A hA bad
    obtain ⟨i, j, hij, hL, hR⟩ := exists_best (fun i j => O.valuation (A i j)) bad
    have l := elim_mem_levi hA hij.ne
    exact ⟨i, j, hij, ⟨l.1, left_mem_glInt _ hij.ne hL⟩, ⟨l.2, right_mem_glInt _ hij.ne hR⟩⟩) h
  obtain ⟨u, p, e⟩ := r.monomial
  have hP : Gn.perm K p ∈ G := (G.mul_mem_cancel_left (diag_mem_levi u)).mp
    (e ▸ G.mul_mem (G.mul_mem hx.1 h) hy.1)
  exact ⟨_, H.inv_mem hx, _, H.mul_mem ⟨hP, perm_mem_glInt ..⟩ (H.inv_mem hy), u, by
    rw [mul_assoc, ← mul_assoc (Gn.diag _), ← e, mul_inv_cancel_right, inv_mul_cancel_left]⟩

/-! ## Bases torsor -/

section

variable {E : Type} [AddCommGroup E] [Module K E]

lemma changeMatrix_mul (a b c : Basis (Fin n) K E) :
    changeMatrix a b * changeMatrix b c = changeMatrix a c :=
  Units.ext (Basis.toMatrix_mul_toMatrix ..)

lemma changeMatrix_surj (e : Basis (Fin n) K E) (g : Gn n K) :
    ∃ b, changeMatrix e b = g := by
  let A := g.val
  have h : IsUnit A.det := g.isUnit.map Matrix.detMonoidHom
  refine ⟨e.map (Matrix.toLinearEquiv e A h), Units.ext ?_⟩
  change e.toMatrix _ = A
  refine Eq.trans ?_ (LinearMap.toMatrix_toLin e e A)
  ext i j
  rw [Basis.toMatrix_apply, Basis.map_apply, LinearMap.toMatrix_apply]
  rfl

lemma triangulate (O : ValuationSubring K) (e b : Basis (Fin n) K E) :
    ∃ c : Basis (Fin n) K E, Upper e c ∧
      (∀ j k, c.repr (b j) k ∈ O) ∧ (∀ j k, b.repr (c j) k ∈ O) := by
  obtain ⟨x, hx, y, hy, he⟩ := iwasawa O (changeMatrix e b)
  obtain ⟨c, rfl⟩ := changeMatrix_surj e x
  obtain rfl : changeMatrix c b = y :=
    mul_left_cancel ((changeMatrix_mul e c b).trans he)
  rw [mem_glInt] at hy
  exact ⟨c, fun _ _ h => mem_par.mp hx h, fun j k => hy.1 k j, fun j k => hy.2 k j⟩

end

/-! ## Normalizing a flag representative -/

lemma flag_normal_form {w : Fin n → α} (hw : Monotone w) (g : Gn n K) :
    ∃ x ∈ Gn.N n K, ∃ p, ∃ y ∈ par K w,
      g = x * Gn.perm K p * y := by
  obtain ⟨x, hx, y, hy, u, p, rfl⟩ := Gn.bruhat g
  let v : Fin n → Kˣ := u ∘ p
  have e : Gn.diag u * Gn.perm K p = Gn.perm K p * Gn.diag v := by
    apply Units.ext
    ext i j
    rw [Units.val_mul, Units.val_mul, Gn.val_diag, Gn.val_diag, diagonal_mul, mul_diagonal,
      Gn.perm_apply]
    split
    · subst i
      rw [mul_one, one_mul]
      rfl
    · rw [mul_zero, zero_mul]
  refine ⟨x, hx, p, _, (par K w).mul_mem (diag_mem_levi v).1 (N_le_par hw hy), ?_⟩
  rw [mul_assoc x _ (Gn.perm K p), e, ← mul_assoc x _ (Gn.diag v), mul_assoc]

/-! ## Character on a Levi subgroup -/

section

variable {R S : Type} [CommRing R] [CommRing S]

lemma charOne_diag (w : Fin n → ℕ) (u : Fin n → Rˣ) :
    charOne w (Gn.diag u).val = ∏ i, (u i).val ^ w i := by
  simp [charOne_of_upper w (blockTriangular_diagonal _)]

lemma charOne_transpose (w : Fin n → ℕ) (A : Mat n n R) :
    charOne w Aᵀ = charOne w A := by
  unfold charOne
  exact Finset.prod_congr rfl fun k _ => congrArg (· ^ k) (det_transpose (atWeight w A k))

lemma map_charOne (f : R →+* S) (w : Fin n → ℕ) (A : Mat n n R) :
    f (charOne w A) = charOne w (A.map f) := by
  simp only [charOne, map_prod, map_pow, RingHom.map_det]
  rfl

end

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_TensorCoordinates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary tensor coordinate calculations

Preliminaries for the tensor certificate proof.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix Module OAI.LinearAlgebra.GeneralLinear OAI.NumberTheory.Transcendence.MatrixApprox

variable {ι : Type}

variable {n : ι → ℕ}

variable {R S : Type} [CommRing R] [CommRing S]

lemma permG_apply (p : Perms n) (i : ι) : permG R p i = Gn.perm R (p i) := rfl

lemma trG_val (g : GLs n R) (i : ι) : (trG g i).val = (g i).valᵀ := rfl

section
variable {α : Type} [LinearOrder α]

variable {w : Cell n → α} {g : GLs n R}

lemma Levi_le_Par : Levi R w ≤ Par R w := fun _ h i => (h i).1

lemma diagG_mem_Levi (u : Cell n → Rˣ) : diagG u ∈ Levi R w :=
  fun _ => diag_mem_levi _

lemma trG_mem_Levi (hg : g ∈ Levi R w) : trG g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ h => mem_levi.mp (hg i) h.symm

lemma mapG_mem_Par (hg : g ∈ Par R w) (f : R →+* S) :
    mapG f g ∈ Par S w := fun i => map_mem_par (hg i) f

lemma mapG_mem_Levi (hg : g ∈ Levi R w) (f : R →+* S) :
    mapG f g ∈ Levi S w := fun i => map_mem_levi (hg i) f

lemma mem_Levi_of_mapG (f : R →+* S) (hf : Function.Injective f)
    (hg : mapG f g ∈ Levi S w) : g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ h => hf ((mem_levi.mp (hg i) h).trans (map_zero f).symm)

end

variable [Fintype ι]

/-! ## Weights -/

lemma wt_perm {A : Type} [AddCommMonoid A] (w : Cell n → A) (p : Perms n) (j : Tup n) :
    wt (w ∘ permCell p) j = wt w (permTup p j) := rfl

lemma dotProduct_mark (w : Weight n) (j : Tup n) :
    w ⬝ᵥ mark j = wt w j := by
  simp [dotProduct, wt, Fintype.sum_sigma, mark, count]

/-! ## Character -/

section
variable {w : Cell n → ℕ} {g : GLs n R}

lemma character_isUnit (hg : g ∈ Levi R w) : IsUnit (character w g) := by
  rw [isUnit_iff_exists_inv]
  exact ⟨_, by rw [← character_mul hg g⁻¹, mul_inv_cancel, character_one]⟩

lemma map_character (f : R →+* S) (w : Cell n → ℕ) (g : GLs n R) :
    f (character w g) = character w (mapG f g) := by
  simp only [character, map_prod, map_charOne]
  rfl

lemma character_trG (w : Cell n → ℕ) (g : GLs n R) :
    character w (trG g) = character w g := by
  simp [character, trG_val, charOne_transpose]

lemma character_diagG (w : Cell n → ℕ) (u : Cell n → Rˣ) :
    character w (diagG u) = ∏ a, (u a).val ^ w a := by
  simp only [character, diagG, charOne_diag, Fintype.prod_sigma]
  rfl

end

/-! ## Group action on tensors -/

lemma kron_apply (g : GLs n R) (j k : Tup n) :
    kron g j k = ∏ i, g i (j i) (k i) := rfl

lemma kron_mapG (f : R →+* S) (g : GLs n R) :
    kron (mapG f g) = (kron g).map f :=
  piKronecker_map (mats g) f

lemma kron_Par_ne {A : Type} [LinearOrder A] {w : Cell n → A} {g : GLs n R}
    (hg : g ∈ Par R w) {j k : Tup n} (h : kron g j k ≠ 0) (i : ι) :
    w ⟨i, j i⟩ ≤ w ⟨i, k i⟩ :=
  le_of_not_gt fun hn => h (Finset.prod_eq_zero (Finset.mem_univ i) (mem_par.mp (hg i) hn))

lemma wt_le_Par {w : Weight n} {g : GLs n R} (hg : g ∈ Par R w)
    {j k : Tup n} (h : kron g j k ≠ 0) :
    wt w j ≤ wt w k := Finset.sum_le_sum fun i _ => kron_Par_ne hg h i

lemma kron_diagG (u : Cell n → Rˣ) :
    kron (diagG u) = diagonal (wtProd (fun a => (u a).val)) :=
  piKronecker_diagonal (slot (fun a => (u a).val))

lemma kron_one : kron (1 : GLs n R) = 1 := piKronecker_one

section

variable [DecidableEq ι]

lemma kron_mul (g h : GLs n R) : kron (g * h) = kron g * kron h :=
  piKronecker_mul (mats g) (mats h)

lemma act_one (x : Tup n → R) : act x 1 = x := by simp [act, kron_one]

lemma act_mul (x : Tup n → R) (g h : GLs n R) :
    act x (g * h) = act (act x g) h := by rw [act, act, act, kron_mul, vecMul_vecMul]

lemma act_ne {x : Tup n → R} (hx : x ≠ 0) (g : GLs n R) : act x g ≠ 0 := by
  intro hn
  apply hx
  rw [← act_one x, ← mul_inv_cancel g, act_mul, hn, act, zero_vecMul]

lemma comp_act (f : R →+* S) (x : Tup n → R) (g : GLs n R) :
    f ∘ act x g = act (f ∘ x) (mapG f g) := by
  funext j
  simp only [Function.comp_apply, act, kron_mapG, RingHom.map_vecMul]

lemma act_diagG (x : Tup n → R) (u : Cell n → Rˣ) (j : Tup n) :
    act x (diagG u) j = x j * wtProd (fun a => (u a).val) j := by
  rw [act, kron_diagG, vecMul_diagonal]

lemma act_smul (c : R) (x : Tup n → R) (g : GLs n R) :
    act (c • x) g = c • act x g := smul_vecMul ..

lemma act_permG (x : Tup n → R) (p : Perms n) (k : Tup n) :
    act x (permG R p) k = x (permTup p k) := by
  rw [act_apply]
  have (j : Tup n) : kron (permG R p) j k = if j = permTup p k then 1 else 0 := by
    simp only [kron_apply, permG_apply, Gn.perm_apply, Fintype.prod_ite_zero,
      Finset.prod_const_one, funext_iff]
    rfl
  simp [this]

lemma lower_act_Par {w : Weight n} {x : Tup n → R} {r : ℚ} {g : GLs n R}
    (hg : g ∈ Par R w)
    (h : ∀ j, x j ≠ 0 → r ≤ wt w j)
    (k : Tup n) (hne : act x g k ≠ 0) : r ≤ wt w k := by
  rw [act_apply] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact (h j (left_ne_zero_of_mul hj)).trans (wt_le_Par hg (right_ne_zero_of_mul hj))

end

/-! ## Coordinate-free bridge -/

section

variable {K : Type} [Field K] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

variable (e : ∀ i, Basis (Fin (n i)) K (E i))

lemma coords_ne {t : MultilinearMap K E K} (ht : t ≠ 0) : coords e t ≠ 0 :=
  fun h => ht (Basis.ext_multilinear e (fun j => congrFun h j))

end

/-! ## Tensor powers -/

open OAI.NumberTheory.Transcendence.TPower

section
variable {J A : Type} [CommMonoid A]

lemma monos_vecMul [Fintype J] (m : ℕ) (x : J → R) (B : Matrix J J R) :
    monos m (x ᵥ* B) = monos m x ᵥ* tmat (Fin m) B :=
  (piKronecker_vecMul (fun _ => x) (fun _ => B)).symm

end

variable {m : ℕ}

omit [Fintype ι] in
lemma counts_sum (w : Word n m) (i : ι) : ∑ j, counts w ⟨i, j⟩ = m := by
  unfold counts
  rw [Finset.sum_comm]
  simp [count]

omit [Fintype ι] in
lemma counts_cast (w : Word n m) :
    (fun a => (counts w a : ℚ)) = ∑ l, mark (w l) := by
  funext a
  rw [counts, Nat.cast_sum, Finset.sum_apply]
  rfl

lemma tmat_kron_diagG (d : Cell n → Rˣ) (m : ℕ) :
    tmat (Fin m) (kron (diagG d)) = diagonal (fun w => ∏ a, (d a).val ^ counts w a) := by
  rw [kron_diagG, tmat_diagonal]
  exact congrArg diagonal (funext (monos_wtProd _))

lemma monos_act [DecidableEq ι] (m : ℕ) (x : Tup n → R) (g : GLs n R) :
    monos m (act x g) = monos m x ᵥ* tmat (Fin m) (kron g) :=
  monos_vecMul ..

/-! ## Passing to associated graded -/

section

variable {v : Weight n} {g g' : GLs n R}

lemma kron_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    {j k : Tup n} (hle : wt v k ≤ wt v j) :
    kron g j k = kron g' j k := by
  by_cases h : ∀ i, v ⟨i, j i⟩ ≤ v ⟨i, k i⟩
  · have eqs := (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp
      (le_antisymm (Finset.sum_le_sum fun i _ => h i) hle)
    exact Finset.prod_congr rfl fun i hi => he i _ _ (eqs i hi)
  · have aux {g} (hg : g ∈ Par R v) : kron g j k = 0 :=
      by_contra fun hn => h (kron_Par_ne hg hn)
    rw [aux hg, aux hg']

variable [DecidableEq ι] {x : Tup n → R}

lemma act_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    {k : Tup n} (hle : ∀ j, x j ≠ 0 → wt v k ≤ wt v j) :
    act x g k = act x g' k := by
  rw [act_apply, act_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : x j = 0
  · simp [h]
  rw [kron_congr_blocks hg hg' he (hle j h)]

lemma monos_act_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    (hle : ∀ j, x j ≠ 0 → v ⬝ᵥ v ≤ wt v j)
    {w : Word n m} (hw : ∀ a, (counts w a : ℚ) = m * v a) :
    monos m (act x g) w = monos m (act x g') w := by
  by_cases h : ∀ l, v ⬝ᵥ v ≤ wt v (w l)
  · have hc : ∑ l, mark (w l) = (m : ℚ) • v :=
      (counts_cast w).symm.trans (funext hw)
    have eq : ∑ _l : Fin m, v ⬝ᵥ v = ∑ l, wt v (w l) := by
      simp [← dotProduct_mark, ← dotProduct_sum, hc, dotProduct_smul]
    have eqs := (Finset.sum_eq_sum_iff_of_le (fun l _ => h l)).mp eq
    exact Finset.prod_congr rfl fun l hl => act_congr_blocks hg hg' he fun j hj =>
      (eqs l hl).ge.trans (hle j hj)
  · obtain ⟨l, hl⟩ := not_forall.mp h
    have aux {g} (hg : g ∈ Par R v) : monos m (act x g) w = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (by_contra fun hn =>
        hl (lower_act_Par hg hle (w l) hn))
    rw [aux hg, aux hg']

end

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_StatePolytope
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational nearest point on a state polytope

A nonempty finite family of rational vectors has a rational convex combination
closest to zero. We first use the ordinary Euclidean projection theorem and
then transfer complementary slackness to ℚ. This gives a weight optimization
lemma for tensors in fixed coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Module Filter Topology
open scoped RealInnerProductSpace

theorem positive_retraction {I : Type} [Finite I] (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ i, 0 ≤ f (x i) := by
  let b := Free.chooseBasis ℚ ℝ
  choose s hs using fun j =>
    Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_strictMono.monotone (b j)
  let f (n : ℕ) : ℝ →ₗ[ℚ] ℚ := b.constr ℚ fun j => s j n
  have lim (y : ℝ) : Tendsto (fun n => (f n y : ℝ)) atTop (𝓝 y) := by
    nth_rw 2 [← b.linearCombination_repr y]
    simp only [f, Basis.constr_apply, Finsupp.linearCombination_apply, Finsupp.sum, Rat.cast_sum,
      smul_eq_mul, Rat.cast_mul, Rat.smul_def]
    exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hs j).2.2
  have pos (y : ℝ) (hy : 0 < y) : ∀ᶠ n in atTop, 0 < f n y := by
    simpa using (lim y).eventually (lt_mem_nhds hy)
  have nn : ∀ᶠ n in atTop, ∀ i, 0 ≤ f n (x i) := by
    rw [eventually_all]
    intro i
    rcases (hx i).eq_or_lt with h|h
    · simp [← h]
    exact (pos _ h).mono fun _ h' => h'.le
  obtain ⟨n, hn, h⟩ := ((pos 1 one_pos).and nn).exists
  exact ⟨(f n 1)⁻¹ • f n, inv_mul_cancel₀ hn.ne', fun i =>
    mul_nonneg (inv_nonneg.mpr hn.le) (h i)⟩

section

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I]

lemma nearest_real (v : I → J → ℝ) :
    ∃ y : J → ℝ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = y := by
  classical
  let u (i : I) : EuclideanSpace ℝ J := WithLp.toLp 2 (v i)
  have sub := subset_convexHull ℝ (Set.range u)
  have conv := convex_convexHull ℝ (Set.range u)
  obtain ⟨x, hx, h⟩ := exists_norm_eq_iInf_of_complete_convex
    ((Set.range_nonempty u).mono sub)
    ((Set.finite_range u).isCompact_convexHull ℝ).isComplete conv 0
  refine ⟨x.ofLp, fun i => ?_, ?_⟩
  · have hi := (norm_eq_iInf_iff_real_inner_le_zero conv hx).mp h (u i) (sub ⟨i, rfl⟩)
    rw [zero_sub, inner_neg_left, neg_nonpos, inner_sub_right, sub_nonneg,
      ← real_inner_comm x (u i)] at hi
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
    exact hi
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, nn, total, e⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ total] at e
  refine ⟨fun i => if i ∈ s then w i else 0,
    fun i => by by_cases hi : i ∈ s <;> simp [hi, nn], ?_, ?_⟩
  · simp [total]
  · rw [← e]
    simp [ite_smul, u]

/-- Nearest point in a rational convex hull. -/
theorem nearest_rat (v : I → J → ℚ) :
    ∃ y : J → ℚ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = y := by
  let u (i : I) (j : J) : ℝ := v i j
  obtain ⟨x, hx, w, nn, total, e⟩ := nearest_real u
  obtain ⟨f, f1, pos⟩ := positive_retraction
    (Sum.elim w (fun i => x ⬝ᵥ u i - x ⬝ᵥ x))
    (fun i => by cases i with | inl i => exact nn i | inr i => exact sub_nonneg.mpr (hx i))
  have mul (a : ℝ) (q : ℚ) : f (a * q) = f a * q := by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  let y := f ∘ x
  have ftotal : ∑ i, f (w i) = 1 := by rw [← map_sum, total, f1]
  have fy : ∑ i, f (w i) • v i = y := by
    funext j
    simp [y, ← e, u, mul, Finset.sum_apply]
  refine ⟨y, ?_, f ∘ w, fun i => pos (.inl i), ftotal, fy⟩
  have dot (i : I) : y ⬝ᵥ v i = f (x ⬝ᵥ u i) := by simp [y, u, dotProduct, mul]
  -- Complementary slackness: for each i with nonzero weight, the bound is tight.
  have hxs : ∑ i, w i * (x ⬝ᵥ x) = ∑ i, w i * (x ⬝ᵥ u i) := by
    rw [← Finset.sum_mul, total, one_mul]
    simpa [dotProduct_sum, dotProduct_smul] using congrArg (x ⬝ᵥ ·) e.symm
  have each := (Finset.sum_eq_sum_iff_of_le
    (fun i _ => mul_le_mul_of_nonneg_left (hx i) (nn i))).mp hxs
  have yy : y ⬝ᵥ y = f (x ⬝ᵥ x) := calc
    _ = ∑ i, f (w i) * (y ⬝ᵥ v i) := by
      simpa [dotProduct_sum, dotProduct_smul] using congrArg (y ⬝ᵥ ·) fy.symm
    _ = ∑ i, f (w i) * f (x ⬝ᵥ x) := Finset.sum_congr rfl fun i hi => by
      by_cases wi : w i = 0
      · simp [wi]
      rw [dot, mul_left_cancel₀ wi (each i hi)]
    _ = _ := by rw [← Finset.sum_mul, ftotal, one_mul]
  intro i
  rw [yy, dot, ← sub_nonneg, ← map_sub]
  exact pos (.inr i)

end

section

-- Cf. Transcendence.rat_vec_multiple; here avoid unrelated imports.
lemma integer_multiple {I : Type} [Fintype I] (x : I → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : I → ℤ, ∀ i, (c i : ℚ) = m * x i := by
  classical
  let d i := (x i).den
  refine ⟨∏ i, d i, Finset.prod_pos (fun _ _ => Rat.den_pos _),
    (fun i => ((Finset.univ.erase i).prod d : ℕ) * (x i).num), fun i => ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num,
    ← Finset.prod_erase_mul _ d (Finset.mem_univ i), Nat.cast_mul, mul_assoc]

lemma natural_multiple {I : Type} [Fintype I] {x : I → ℚ} (hx : ∀ i, 0 ≤ x i) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : I → ℕ, ∀ i, (c i : ℚ) = m * x i := by
  obtain ⟨m, hm, c, e⟩ := integer_multiple x
  refine ⟨m, hm, fun i => (c i).toNat, fun i => ?_⟩
  have nn : 0 ≤ (c i : ℚ) := (e i).symm ▸ mul_nonneg (by positivity) (hx i)
  rw [← e i]
  exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ c i by exact_mod_cast nn)

lemma nearest_uniform {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    (v : I → J → ℚ) :
    ∃ y : J → ℚ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ m : ℕ, 0 < m ∧ ∃ a : Fin m → I, ∑ l, v (a l) = (m : ℚ) • y := by
  obtain ⟨y, hy, w, nn, total, e⟩ := nearest_rat v
  obtain ⟨m, hm, c, hc⟩ := natural_multiple nn
  have h : ∑ i, (c i : ℚ) = m := by simp [hc, ← Finset.mul_sum, total]
  have hm' : ∑ i, c i = m := by exact_mod_cast h
  let f : (Σ i, Fin (c i)) ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hm'])
  refine ⟨y, hy, m, hm, fun l => (f.symm l).fst, ?_⟩
  rw [← f.sum_comp, Fintype.sum_sigma, ← e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← hc i, Nat.cast_smul_eq_nsmul]
  simp

/-! ## Scaling weights -/

variable {ι : Type} {n : ι → ℕ}

namespace Scale

variable {w : Weight n} {m : ℕ} {c : Cell n → ℕ} (h : Scale w m c)
include h

lemma le_iff {a b} : c a ≤ c b ↔ w a ≤ w b := by
  rw [← Nat.cast_le (α := ℚ), h.cast, h.cast,
    mul_le_mul_iff_right₀ (by exact_mod_cast h.pos)]

lemma eq_iff {a b} : c a = c b ↔ w a = w b := by
  rw [le_antisymm_iff, h.le_iff, h.le_iff, ← le_antisymm_iff]

lemma increasing (hw : Increasing w) : Increasing c :=
  fun i _ _ h' => h.le_iff.mpr (hw i h')

lemma mul_swap {m' : ℕ} {c' : Cell n → ℕ} (h' : Scale w m' c') (a : Cell n) :
    m' * c a = m * c' a := by
  rw [← Nat.cast_inj (R := ℚ), Nat.cast_mul, Nat.cast_mul, h.cast, h'.cast,
    mul_left_comm]

lemma levi_to_weight {R : Type} [CommRing R] {g : GLs n R}
    (hg : g ∈ Levi R c) : g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ ne => mem_levi.mp (hg i) (h.eq_iff.not.mpr ne)

end Scale

/-! ## Best weight in fixed coordinates -/

variable [Fintype ι]

lemma score_perm (w : Weight n) (p : Perms n) :
    score (w ∘ permCell p) = score w :=
  Equiv.sum_comp (permCell p) fun a => w a * w a

variable {s : Set (Tup n)} {v w : Weight n}

lemma best_weight (hs : s.Nonempty) : ∃ w, Feasible s w ∧ Centered s w := by
  classical
  have : Nonempty s := hs.to_subtype
  obtain ⟨w, hw, m, hm, a, ha⟩ := nearest_uniform fun j : s => mark j.val
  let b : Word n m := fun l => a l
  exact ⟨w, fun j hj => (hw ⟨j, hj⟩).trans_eq (dotProduct_mark w j),
    m, b, fun l => (a l).prop, hm, congrFun ((counts_cast b).trans ha)⟩

lemma Feasible.le_dotProduct (hv : Feasible s v) (hw : Centered s w) :
    score v ≤ v ⬝ᵥ w := by
  obtain ⟨m, a, ha, h⟩ := hw
  have he : ∑ l, mark (a l) = (m : ℚ) • w :=
    (counts_cast a).symm.trans (funext h.cast)
  have := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hv (a l) (ha l))
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℚ) by exact_mod_cast h.pos)
  simpa [← dotProduct_mark, ← dotProduct_sum, he, dotProduct_smul] using this

lemma Feasible.eq_centered (hv : Feasible s v) (hw : Centered s w)
    (h : score w ≤ score v) : v = w := by
  have h' := hv.le_dotProduct hw
  unfold score at h h'
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w v]
  linarith

lemma Feasible.le_centered (hv : Feasible s v) (hw : Centered s w) :
    score v ≤ score w := by
  by_contra! hn
  exact hn.ne' (congrArg score (hv.eq_centered hw hn.le))

lemma Feasible.centered (hw : Feasible s w) (hs : s.Nonempty)
    (h : ∀ v, Feasible s v → score v ≤ score w) : Centered s w := by
  obtain ⟨v, hv, hc⟩ := best_weight hs
  exact (hw.eq_centered hc (h v hv)).symm ▸ hc

lemma exists_max_feasible (S : Set (Set (Tup n))) (hS : S.Nonempty)
    (hne : ∀ s ∈ S, Set.Nonempty s) :
    ∃ s ∈ S, ∃ w, Feasible s w ∧
      ∀ t ∈ S, ∀ v, Feasible t v → score v ≤ score w := by
  have : Nonempty S := hS.to_subtype
  choose b f c using fun s : S => best_weight (hne s.val s.prop)
  obtain ⟨s, hs⟩ := Finite.exists_max (fun s => score (b s))
  exact ⟨s, s.prop, b s, f s, fun t ht _ h => (h.le_centered (c ⟨t, ht⟩)).trans (hs _)⟩

/-! ## Tensors -/

variable {R S : Type} [CommRing R] [CommRing S] {x : Tup n → R}

open Function (support)

lemma Feasible.comp (h : Feasible (support x) w) (f : R →+* S) :
    Feasible (support (f ∘ x)) w :=
  fun j hj => h j (fun h0 => hj ((congrArg f h0).trans (map_zero f)))

lemma Feasible.of_comp (f : R →+* S) (hf : Function.Injective f)
    (h : Feasible (support (f ∘ x)) w) : Feasible (support x) w :=
  fun j hj => h j (fun h0 => hj (hf (h0.trans (map_zero f).symm)))

variable [DecidableEq ι]

lemma Feasible.act_Par (h : Feasible (support x) w)
    {g : GLs n R} (hg : g ∈ Par R w) :
    Feasible (support (act x g)) w :=
  lower_act_Par hg h

lemma Feasible.permute (h : Feasible (support x) w) (p : Perms n) :
    Feasible (support (act x (permG R p))) (w ∘ permCell p) := by
  intro j hj
  rw [score_perm, wt_perm]
  apply h
  change x _ ≠ 0
  rwa [← act_permG x]

end
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_OptimalWeight
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Optimal weight

We optimize over all bases, geometrically. There are only finitely many
possible supports; we already know how to optimize in fixed coordinates.
As at a fixed support, the optimizer is essentially unique (Kempf):
using a common basis adapted to both flags, furnished by Bruhat decomposition,
we return to fixed coordinates. In particular we can descend the optimizer
to the ground field by a trace argument.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open OAI.LinearAlgebra.GeneralLinear Matrix
open Function (support)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {K L : Type} [Field K] [Field L]

variable {x : Tup n → K} {w : Weight n}

lemma Bound.comp {r : ℚ} (h : Bound x r) (f : K →+* L) :
    Bound (f ∘ x) r :=
  fun _ _ f' => h _ (f'.comp f)

lemma Bound.after_act {r : ℚ} (h : Bound x r) (g : GLs n K) :
    Bound (act x g) r := by
  intro L _ f g' w hw
  rw [comp_act, ← act_mul] at hw
  exact h _ _ _ _ hw

omit [Fintype ι] [DecidableEq ι] in
lemma comp_ne (hx : x ≠ 0) (f : K →+* L) : f ∘ x ≠ 0 :=
  fun h => hx (funext fun j => (map_eq_zero f).mp (congrFun h j))

namespace Optimal

lemma comp (h : Optimal x w) (f : K →+* L) :
    Optimal (f ∘ x) w :=
  ⟨comp_ne h.ne f, h.feasible.comp f, h.bound.comp f⟩

lemma act_Par (h : Optimal x w) {g : GLs n K} (hg : g ∈ Par K w) :
    Optimal (act x g) w :=
  ⟨act_ne h.ne _, h.feasible.act_Par hg, h.bound.after_act _⟩

lemma centered (h : Optimal x w) : Centered (support x) w := by
  apply h.feasible.centered (Function.support_nonempty_iff.mpr h.ne)
  intro v hv
  apply h.bound _ (RingHom.id K) 1
  rw [act_one]
  exact hv

lemma permute (h : Optimal x w) (p : Perms n) :
    Optimal (act x (permG K p)) (w ∘ permCell p) :=
  ⟨act_ne h.ne _, h.feasible.permute p,
    by rw [score_perm]; exact h.bound.after_act _⟩

end Optimal

omit [Fintype ι] [DecidableEq ι] in
lemma flag_decomp (hw : Increasing w) (g : GLs n K) :
    ∃ a : GLs n K, (∀ i, a i ∈ Gn.N _ K) ∧
      ∃ p, ∃ b ∈ Par K w, g = a * permG K p * b := by
  choose a ha p b hb e using fun i => flag_normal_form (hw i) (g i)
  exact ⟨a, ha, p, b, hb, funext e⟩

lemma undo_Par {g b : GLs n K} (hb : b ∈ Par K w)
    (h : Feasible (support (act x (g * b))) w) :
    Feasible (support (act x g)) w := by
  have := h.act_Par ((Par K w).inv_mem hb)
  rwa [← act_mul, mul_inv_cancel_right] at this

/-- Uniqueness of optimal flag (in the form needed here). -/
lemma Optimal.unique (h : Optimal x w) (hw : Increasing w) {g : GLs n K}
    (h' : Feasible (support (act x g)) w) : g ∈ Par K w := by
  obtain ⟨a, ha, p, b, hb, rfl⟩ := flag_decomp hw g
  have hpa : a ∈ Par K w := fun i => N_le_par (hw i) (ha i)
  have hop := (h.act_Par hpa).permute p
  rw [← act_mul] at hop
  have he := (undo_Par hb h').eq_centered hop.centered (score_perm w p).le
  refine (Par K w).mul_mem ((Par K w).mul_mem hpa ?_) hb
  refine fun i => mem_par.mpr fun j k hjk => ?_
  rw [permG_apply, Gn.perm_apply, ite_eq_right]
  rintro rfl
  exact hjk.ne (congrFun he ⟨i, k⟩)

lemma optimal_sum {I : Type} [Fintype I] [Nonempty I]
    (hw : Increasing w) (a : I → GLs n K)
    (ha : ∀ j, Optimal (act x (a j)) w) {g : GLs n K}
    (he : ∀ i, (g i).val = ∑ j, (a j i).val) :
    Optimal (act x g) w := by
  inhabit I
  have rel (j : I) : (a default)⁻¹ * a j ∈ Par K w := by
    apply (ha default).unique hw
    rw [← act_mul, mul_inv_cancel_left]
    exact (ha j).feasible
  rw [← mul_inv_cancel_left (a default) g, act_mul]
  apply (ha default).act_Par
  refine fun i => mem_par.mpr fun k l hkl => ?_
  rw [Pi.mul_apply, Units.val_mul, he, Matrix.mul_sum, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun j _ => mem_par.mp (rel j i) hkl

/-! ## Finite-extension witness -/

lemma comp_act_alg {R S : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (g : GLs n R) :
    f.toRingHom ∘ act (algebraMap K R ∘ x) g =
    act (algebraMap K S ∘ x) (mapG f.toRingHom g) := by
  have : f.toRingHom ∘ (algebraMap K R ∘ x) = algebraMap K S ∘ x :=
    funext fun _ => f.commutes _
  rw [comp_act, this]

omit [DecidableEq ι] in
lemma finite_model [Algebra K L] (g : GLs n L) :
    ∃ A : Subalgebra K L, Algebra.FiniteType K A ∧
      ∃ a : GLs n A, mapG A.val.toRingHom a = g := by
  let entries (g : GLs n L) (t : Σ i, Fin (n i) × Fin (n i)) := g t.1 t.2.1 t.2.2
  let A := Algebra.adjoin K (Set.range (entries g) ∪ Set.range (entries g⁻¹))
  refine ⟨A, A.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr
    ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩), ?_⟩
  choose a ha using fun i =>
    (mem_range_gn_map A.val.toRingHom Subtype.val_injective (g i)).mpr
      ⟨fun j k => ⟨⟨_, Algebra.subset_adjoin (.inl ⟨⟨i, j, k⟩, rfl⟩)⟩, rfl⟩,
       fun j k => ⟨⟨_, Algebra.subset_adjoin (.inr ⟨⟨i, j, k⟩, rfl⟩)⟩, rfl⟩⟩
  exact ⟨a, funext ha⟩

lemma finite_witness (f : K →+* L) (g : GLs n L)
    (h : Feasible (support (act (f ∘ x) g)) w) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (b : GLs n E), Feasible (support (act (algebraMap K E ∘ x) b)) w := by
  let := f.toAlgebra
  obtain ⟨A, hA, a, rfl⟩ := finite_model (K := K) g
  have ha : Feasible (support (act (algebraMap K A ∘ x) a)) w := by
    apply Feasible.of_comp A.val.toRingHom Subtype.val_injective
    rw [comp_act_alg]
    exact h
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  let q := Ideal.Quotient.mkₐ K M
  refine ⟨A ⧸ M, inferInstance, inferInstance,
    finite_of_finite_type_of_isJacobsonRing K _, mapG q.toRingHom a, ?_⟩
  rw [← comp_act_alg]
  exact ha.comp _

lemma exists_bound_witness (hx : x ≠ 0) :
    ∃ w : Weight n, Increasing w ∧ Bound x (score w) ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (b : GLs n E), Feasible (support (act (algebraMap K E ∘ x) b)) w := by
  let S : Set (Set (Tup n)) :=
    {s | ∃ (L : Type) (_ : Field L) (f : K →+* L) (g : GLs n L), support (act (f ∘ x) g) = s}
  obtain ⟨_, ⟨L, _, f, g, rfl⟩, w, hw, hmax⟩ := exists_max_feasible S
    ⟨_, K, inferInstance, RingHom.id K, 1, rfl⟩ (by
      rintro _ ⟨L, _, f, g, rfl⟩
      exact Function.support_nonempty_iff.mpr (act_ne (comp_ne hx f) g))
  let p : Perms n := fun i => Tuple.sort (slot w i)
  have hop := hw.permute p
  rw [← act_mul] at hop
  refine ⟨w ∘ permCell p, fun i => Tuple.monotone_sort (slot w i), ?_,
    finite_witness f _ hop⟩
  rw [score_perm]
  exact fun L' _ f' g' => hmax _ ⟨L', _, f', g', rfl⟩

/-! ## Descent -/

variable [CharZero K] {E : Type} [Field E] [Algebra K E] [FiniteDimensional K E]

/-- Taking trace of an echelon representative leaves it invertible. -/
lemma descent_sum (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    {m : ℕ} {a : Gn m E} (ha : a ∈ Gn.N m E) (p : Equiv.Perm (Fin m)) :
    ∃ g : Gn m K, (Gn.map (algebraMap K L) g).val =
      ∑ σ : E →ₐ[K] L, (Gn.map σ.toRingHom (a * Gn.perm E p)).val := by
  let B := a.val.map (Algebra.trace K E)
  rw [Gn.mem_N] at ha
  have ht : B.BlockTriangular id := by
    intro i j (h : j < i)
    simp [B, ha h.le, Matrix.one_apply_ne h.ne']
  have hu : IsUnit B := by
    rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular ht, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _
    rw [show B i i = Algebra.trace K E (a i i) from rfl, ha le_rfl, Matrix.one_apply_eq,
      ← map_one (algebraMap K E), Algebra.trace_algebraMap, nsmul_one]
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let b := hu.unit
  have e : (Gn.map (algebraMap K L) b).val = ∑ σ : E →ₐ[K] L, (Gn.map σ.toRingHom a).val := by
    ext i j
    rw [Matrix.sum_apply]
    exact trace_eq_sum_embeddings L (x := a i j)
  exact ⟨b * Gn.perm K p, by simp only [map_mul, Gn.map_perm, Units.val_mul, e, Matrix.sum_mul]⟩

lemma descent_optimal (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (hx : x ≠ 0) (hw : Increasing w) (hb : Bound x (score w))
    (g : GLs n E)
    (h : Feasible (support (act (algebraMap K E ∘ x) g)) w) :
    ∃ g : GLs n K, Optimal (act x g) w := by
  obtain ⟨a, ha, p, b, hbp, rfl⟩ := flag_decomp hw g
  let c := a * permG E p
  have hc : Optimal (act (algebraMap K E ∘ x) c) w :=
    ⟨act_ne (comp_ne hx _) _, undo_Par hbp h, (hb.comp _).after_act _⟩
  have conjugate (σ : E →ₐ[K] L) :
      Optimal (act (algebraMap K L ∘ x) (mapG σ.toRingHom c)) w := by
    rw [← comp_act_alg]
    exact hc.comp _
  choose g hg using fun i => descent_sum (K := K) L (ha i) (p i)
  refine ⟨g, act_ne hx _, ?_, hb.after_act _⟩
  apply Feasible.of_comp (algebraMap K L) (algebraMap K L).injective
  rw [comp_act]
  have : Nonempty (E →ₐ[K] L) := ⟨IsAlgClosed.lift⟩
  exact (optimal_sum hw _ conjugate hg).feasible

theorem exists_optimal (hx : x ≠ 0) :
    ∃ w, Increasing w ∧ ∃ g : GLs n K, Optimal (act x g) w := by
  obtain ⟨w, hw, hb, E, _, _, _, g, hg⟩ := exists_bound_witness hx
  exact ⟨w, hw, descent_optimal (AlgebraicClosure K) hx hw hb g hg⟩

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_Separation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor invariant separates from zero

Consider the orbit of a row vector (over a characteristic zero field)
under a transpose-stable monoid of rational matrices.
Suppose no valuative degeneration of the orbit to zero exists:
consider the algebra of all functions on the monoid, over the field;
under an algebra homomorphism from it to a valued field extending
the trivially valued field, the orbit coordinates can't all map into
the maximal ideal of the valuation ring.
Then an invariant rational functional applied to some positive tensor
power of the vector is nonzero.

We first use the valuative characterization of closure, in an elementary
form. This gives a positive-degree tensor-power expression, a priori
inhomogeneous and non-invariant, that evaluates identically one on the orbit.
A variant of Reynolds averaging finishes the argument. Here is how this
latter part works:

* Work in the function space on the monoid with values in the field.
  Call a rational subspace good if shift-stable and avoiding the constant
  one.
* Consider one positive-degree term, i.e. a rational tensor coefficient
  vector evaluated on the orbit (and scaled by some fixed scalar).
  Suppose invariant tensors contribute the zero function. Then (`enlarge`)
  adjoining all those functions (varying the coefficient vector while
  fixing the degree and scalar) to any good subspace leaves a good
  subspace. Otherwise consider the vectors giving the function one modulo
  the subspace. The orthogonally distinguished point of this affine space
  is invariant: matrices act on this affine space, and by transpose
  stability also preserve orthogonality to its direction.
* This would imply any finite sum of such terms can be absorbed by a good
  subspace, impossible since one is such a sum.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix OAI.NumberTheory.Transcendence.TPower

/-! ## Valuative closure -/

variable {K R I : Type} [Field K] [CommRing R]

lemma valuation_center {A : Type} [CommRing A] (f : A →+* R)
    (hf : Function.Injective f) (p : Ideal A) [p.IsPrime] :
    ∃ (L : Type) (_ : Field L) (φ : R →+* L) (O : ValuationSubring L),
      (∀ x, φ (f x) ∈ O) ∧ ∀ x ∈ p, O.valuation (φ (f x)) < 1 := by
  obtain ⟨q, -, _, hle⟩ := p.exists_ideal_comap_le_prime (f := f) ⊥ (by
    intro x (h : f x = 0)
    rw [(map_eq_zero_iff f hf).mp h]; exact p.zero_mem)
  let φ := algebraMap R q.ResidueField
  have hu (x : p.primeCompl) : IsUnit ((φ.comp f) x.val) :=
    isUnit_iff_ne_zero.mpr fun h =>
      x.prop (hle (show f x.val ∈ q from Ideal.algebraMap_residueField_eq_zero.mp h))
  let B := Localization.AtPrime p
  let g : B →+* q.ResidueField := IsLocalization.lift hu
  obtain ⟨O, h, hlocal⟩ := IsLocalRing.exists_factor_valuationRing g
  have eq (x : A) : g (algebraMap A B x) = φ (f x) := IsLocalization.lift_eq hu x
  refine ⟨_, _, φ, O, fun x => by rw [← eq]; exact h _, ?_⟩
  intro x hx
  rw [← eq]
  have hx' := (IsLocalization.AtPrime.to_map_mem_maximal_iff B p x).mpr hx
  apply (O.valuation_lt_one_iff ⟨_, h _⟩).mp
  exact fun u => hx' (hlocal.1 _ u)

section

variable (K) [Algebra K R]

variable {K}

lemma positiveSpan_mul {y : I → R} {a : R} (ha : a ∈ Algebra.adjoin K (Set.range y)) :
    ∀ b ∈ positiveSpan K y, a * b ∈ positiveSpan K y := by
  let W := positiveSpan K y
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    intro b hb
    induction hb using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨m, -, w, rfl⟩ := h
      exact Submodule.subset_span ⟨m + 1, Nat.succ_pos _, Fin.cons i w,
        by simp [monos_apply, Fin.prod_univ_succ]⟩
    | zero => rw [mul_zero]; exact W.zero_mem
    | add _ _ _ _ h h' => rw [mul_add]; exact W.add_mem h h'
    | smul _ _ _ h => rw [mul_smul_comm]; exact W.smul_mem _ h
  | algebraMap => intro b hb; rw [← Algebra.smul_def]; exact W.smul_mem _ hb
  | add x z _ _ h k => intro b hb; rw [add_mul]; exact W.add_mem (h b hb) (k b hb)
  | mul x z _ _ h k => intro b hb; rw [mul_assoc]; exact h _ (k b hb)

lemma one_mem_positiveSpan {y : I → R} (h : NoZeroLimit K y) :
    1 ∈ positiveSpan K y := by
  by_contra hn
  let A := Algebra.adjoin K (Set.range y)
  let W := positiveSpan K y
  let q : Ideal A :=
    { carrier := {r | r.val ∈ W}
      add_mem' := fun ha hb => W.add_mem ha hb
      zero_mem' := W.zero_mem
      smul_mem' := fun a _ hb => positiveSpan_mul a.prop _ hb }
  have : 1 ∉ q := hn
  obtain ⟨p, hp, hle⟩ := q.exists_le_maximal (fun eq => this (eq.symm ▸ Submodule.mem_top))
  obtain ⟨L, _, φ, O, mem, lt⟩ := valuation_center A.val.toRingHom Subtype.val_injective p
  refine h L φ O (fun x => mem (algebraMap K A x)) fun i =>
    lt ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ (hle ?_)
  exact (show y i ∈ W from Submodule.subset_span
    ⟨1, one_pos, fun _ => i, by simp [monos_apply]⟩)

end

/-! ## Reynolds averaging -/

lemma orthogonal_choice [Fintype I] (V : Submodule ℚ (I → ℚ)) (a : I → ℚ) :
    ∃ b : I → ℚ, a - b ∈ V ∧ ∀ x ∈ V, x ⬝ᵥ b = 0 := by
  let B : LinearMap.BilinForm ℚ (I → ℚ) := dotProductBilin ℚ ℚ
  have h : IsCompl V (B.orthogonal V) := by
    have reflB : B.IsRefl := by
      intro x y h
      exact (dotProduct_comm y x).trans h
    apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint reflB).mpr
    exact Submodule.disjoint_def.mpr fun x hx h' =>
      dotProduct_self_eq_zero.mp (LinearMap.BilinForm.mem_orthogonal_iff.mp h' x hx)
  have : a ∈ V ⊔ B.orthogonal V := by rw [h.sup_eq_top]; trivial
  obtain ⟨x, hx, b, hb, rfl⟩ := Submodule.mem_sup.mp this
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hb
  exact ⟨b, by simpa, hb⟩

variable [CharZero K] {G : Type} [Monoid G]

lemma enlarge [Fintype I] (A : G → Matrix I I ℚ)
    (trans : ∀ g, ∃ h, A h = (A g)ᵀ)
    (L : (I → ℚ) →ₗ[ℚ] (G → K))
    (equiv : ∀ g x, shift g (L x) = L (A g *ᵥ x))
    (vanish : ∀ x, (∀ g, A g *ᵥ x = x) → L x = 0)
    {W : Submodule ℚ (G → K)} (h : Good W) :
    Good (W ⊔ LinearMap.range L) where
  stable := by
    intro g f hf
    obtain ⟨u, hu, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add, equiv]
    exact Submodule.mem_sup.mpr ⟨_, h.stable g u hu, _, ⟨_, rfl⟩, rfl⟩
  avoids := by
    intro hn
    obtain ⟨f, hf, _, ⟨a, rfl⟩, he⟩ := Submodule.mem_sup.mp hn
    let V := W.comap L
    obtain ⟨b, hb, orth⟩ := orthogonal_choice V a
    have hb' : 1 - L b ∈ W := by
      rw [← he, add_sub_assoc, ← map_sub]
      exact W.add_mem hf hb
    have fixed (g : G) : A g *ᵥ b = b := by
      have hb'' : 1 - L (A g *ᵥ b) ∈ W := by
        have z := h.stable g _ hb'
        rw [map_sub, equiv] at z
        exact z
      let d := A g *ᵥ b - b
      have hd : d ∈ V := by
        change L (_ - _) ∈ W
        rw [map_sub]
        simpa using W.sub_mem hb' hb''
      obtain ⟨g', hg'⟩ := trans g
      have hd' : d ᵥ* A g ∈ V := by
        rw [← mulVec_transpose, ← hg']
        change L _ ∈ W
        rw [← equiv]
        exact h.stable _ _ hd
      apply sub_eq_zero.mp
      apply dotProduct_self_eq_zero.mp
      change d ⬝ᵥ (_ - _) = 0
      rw [dotProduct_sub, dotProduct_mulVec, orth d hd, orth _ hd', sub_zero]
    rw [vanish b fixed, sub_zero] at hb'
    exact h.avoids hb'

variable [Fintype I]

omit [Monoid G] in
lemma expr_single (y : G → I → K) (m : ℕ) (c : K) [DecidableEq I] (w : Fin m → I) :
    expr y m c (Pi.single w 1) = c • monos m (Function.swap y) w := by
  have : Rat.castHom K ∘ Pi.single w 1 = Pi.single w 1 := by
    funext x
    by_cases h : x = w <;> simp [h]
  funext g
  change c * (_ ⬝ᵥ _) = c * _
  rw [this, dotProduct_single, mul_one, monos_apply, monos_apply, Finset.prod_apply]

lemma expr_shift (y : G → I → K) (A : G → Matrix I I ℚ)
    (hy : ∀ g h, y (g * h) = y g ᵥ* (A h).map (Rat.castHom K))
    (m : ℕ) (c : K) (h : G) (a : (Fin m → I) → ℚ) :
    shift h (expr y m c a) = expr y m c (tmat (Fin m) (A h) *ᵥ a) := by
  let f := Rat.castHom K
  let B := tmat (Fin m) (A h)
  have : f ∘ (B *ᵥ a) = B.map f *ᵥ (f ∘ a) := funext (f.map_mulVec B a)
  funext g
  change c * (monos m (y (g * h)) ⬝ᵥ _) = c * (_ ⬝ᵥ (f ∘ (B *ᵥ a)))
  rw [hy, monos_vecMul, tmat_map, this, dotProduct_mulVec]

lemma one_not_absorbable : 1 ∉ absorbable K G := by
  have h : Good (⊥ : Submodule ℚ (G → K)) := ⟨by simp, by simp⟩
  intro hn
  obtain ⟨V, -, hv, u⟩ := hn 1 ⊥ h
  rw [one_smul] at u
  exact hv.avoids u

theorem exists_invariant (A : G → Matrix I I ℚ)
    (trans : ∀ g, ∃ h, A h = (A g)ᵀ)
    (y : G → I → K)
    (hy : ∀ g h, y (g * h) = y g ᵥ* (A h).map (Rat.castHom K))
    (hlim : NoZeroLimit K (Function.swap y)) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : (Fin m → I) → ℚ,
      (∀ g, tmat (Fin m) (A g) *ᵥ a = a) ∧
      monos m (y 1) ⬝ᵥ (Rat.castHom K ∘ a) ≠ 0 := by
  classical
  by_contra! hn
  suffices positiveSpan K (Function.swap y) ≤ absorbable K G from
    one_not_absorbable (this (one_mem_positiveSpan hlim))
  apply Submodule.span_le.mpr
  rintro _ ⟨m, hm, w, rfl⟩ c W hW
  refine ⟨W ⊔ (expr y m c).range, le_sup_left, ?_,
    Submodule.mem_sup_right ⟨_, expr_single y m c w⟩⟩
  refine enlarge _ ?_ _ (expr_shift y A hy m c) ?_ hW
  · intro g
    obtain ⟨h, e⟩ := trans g
    exact ⟨h, (congrArg _ e).trans (tmat_transpose ..)⟩
  · intro x hx
    funext g
    rw [← one_mul g]
    change shift g (expr y m c x) 1 = 0
    rw [expr_shift y A hy, hx]
    exact mul_eq_zero_of_right c (hn m hm x hx)

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_LeviInvariant
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separating invariant at optimal weight

Apply the separation criterion to a twist of the action of the Levi.
To test the valuative condition, use Cartan decomposition; the obstruction
to tending to zero under diagonal matrices will be convex hull membership
of the scaled twisting character in the residue field tensor's state
polytope, as ensured by optimality.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open OAI.LinearAlgebra.GeneralLinear Matrix
open OAI.NumberTheory.Transcendence.TPower

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {d : ℕ} {p : Cell n → ℕ}

section Valuation

variable {L : Type} [Field L] (O : ValuationSubring L)

omit [Fintype ι] in
lemma lift_integral (g : GLs n L) (hg : g ∈ Levi L p)
    (hi : ∀ i, g i ∈ glInt _ O) :
    ∃ a ∈ Levi O p, mapG O.subtype a = g := by
  choose a ha using hi
  have h : mapG O.subtype a = g := funext ha
  exact ⟨a, mem_Levi_of_mapG O.subtype Subtype.val_injective (h.symm ▸ hg), h⟩

omit [Fintype ι] in
lemma cartan_Levi (g : GLs n L) (hg : g ∈ Levi L p) :
    ∃ a ∈ Levi O p, ∃ b ∈ Levi O p, ∃ u,
      g = mapG O.subtype a * diagG u * mapG O.subtype b := by
  choose h hh k hk u e using fun i => cartan O (hg i)
  obtain ⟨a, ha, ea⟩ := lift_integral O (p := p) h (fun i => (hh i).1) (fun i => (hh i).2)
  obtain ⟨b, hb, eb⟩ := lift_integral O (p := p) k (fun i => (hk i).1) (fun i => (hk i).2)
  exact ⟨a, ha, b, hb, fun z => u z.1 z.2, by rw [ea, eb]; exact funext e⟩

lemma val_char {a : GLs n O} (ha : a ∈ Levi O p) :
    O.valuation (character p (mapG O.subtype a)) = 1 := by
  rw [← map_character]
  exact (O.valuation_eq_one_iff _).mp (character_isUnit ha)

variable {w : Weight n}

lemma weighted_word {m : ℕ} (hp : Scale w d p)
    {z : Word n m} (hz : Scale w m (counts z)) (c : L) (u : Cell n → Lˣ) :
    (∏ l, (c * wtProd (fun a => (u a).val) (z l))) ^ d =
      (c ^ d * character p (diagG u)) ^ m := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← monos_apply, monos_wtProd, character_diagG, mul_pow, mul_pow,
    ← pow_mul, ← pow_mul, mul_comm m d, ← Finset.prod_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← pow_mul', ← pow_mul', hz.mul_swap hp]

variable [DecidableEq ι]

lemma act_integral_small (x : Tup n → L) (hx : ∀ j, O.valuation (x j) < 1)
    (a : GLs n O) (k : Tup n) :
    O.valuation (act x (mapG O.subtype a) k) < 1 := by
  rw [act_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [map_mul, kron_mapG, Matrix.map_apply]
  have : O.valuation (O.subtype (kron a j k)) ≤ 1 := (O.valuation_le_one_iff _).mpr (kron a j k).2
  exact lt_of_le_of_lt (mul_le_of_le_one_right' this) (hx j)

lemma diag_nonsmall (hp : Scale w d p)
    (x : Tup n → O) (hx : Centered (Function.support (IsLocalRing.residue O ∘ x)) w)
    (u : Cell n → Lˣ) (c : L)
    (hc : O.valuation (c ^ d * character p (diagG u)) = 1) :
    ¬ ∀ j, O.valuation (c * act (O.subtype ∘ x) (diagG u) j) < 1 := by
  intro hn
  obtain ⟨m, z, hs, hz⟩ := hx
  have lt (l : Fin m) : O.valuation (c * wtProd (fun a => (u a).val) (z l)) < 1 := by
    have e : O.valuation (O.subtype (x (z l))) = 1 :=
      (O.valuation_eq_one_iff _).mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hs l))
    have := hn (z l)
    rwa [act_diagG, Function.comp_apply, mul_left_comm, map_mul, e, one_mul] at this
  have hlt : O.valuation ((c ^ d * character p (diagG u)) ^ m) < 1 := by
    rw [← weighted_word hp hz, map_pow, map_prod]
    refine pow_lt_one₀ zero_le ?_ hp.pos.ne'
    let l : Fin m := ⟨0, hz.pos⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right'
      (Finset.prod_le_one' (fun i _ => (lt i).le))) (lt l)
  rw [map_pow, hc, one_pow] at hlt
  exact lt_irrefl _ hlt

lemma levi_nonsmall (hp : Scale w d p)
    (x : Tup n → O) (hx : Optimal (IsLocalRing.residue O ∘ x) w)
    {g : GLs n L} (hg : g ∈ Levi L p) (c : L)
    (hc : c ^ d * character p g = 1) :
    ¬ ∀ j, O.valuation (c * act (O.subtype ∘ x) g j) < 1 := by
  intro hn
  obtain ⟨a, ha, b, hb, u, rfl⟩ := cartan_Levi O g hg
  have hc' : O.valuation (c ^ d * character p (diagG u)) = 1 := by
    have := congrArg O.valuation hc
    rwa [mul_assoc (mapG _ a), character_mul (mapG_mem_Levi ha O.subtype),
      character_mul (diagG_mem_Levi u), map_mul, map_mul, map_mul,
      val_char O ha, val_char O hb, one_mul, mul_one, map_one, ← map_mul] at this
  have hxa : Optimal (IsLocalRing.residue O ∘ act x a) w := by
    rw [comp_act]
    exact hx.act_Par (mapG_mem_Par (Levi_le_Par (hp.levi_to_weight ha)) _)
  apply diag_nonsmall O hp (act x a) hxa.centered u c hc'
  intro j
  rw [comp_act]
  have ht := act_integral_small O (c • act (O.subtype ∘ x)
    (mapG O.subtype a * diagG u * mapG O.subtype b)) hn b⁻¹ j
  rw [act_smul, ← act_mul, map_inv, mul_inv_cancel_right, act_mul] at ht
  exact ht

end Valuation

variable {K : Type} [Field K] {w : Weight n}

lemma noZeroLimit_twist [DecidableEq ι] {R : Type} [CommRing R] [Algebra K R]
    (hp : Scale w d p) {x : Tup n → K} (hx : Optimal x w)
    {g : GLs n R} (hg : g ∈ Levi R p) (c : R) (hc : c ^ d * character p g = 1) :
    NoZeroLimit K (c • act (algebraMap K R ∘ x) g) := by
  intro L _ φ O mem lt
  let f : K →+* O := (φ.comp (algebraMap K R)).codRestrict O mem
  apply levi_nonsmall O hp (f ∘ x) (hx.comp ((IsLocalRing.residue O).comp f))
    (mapG_mem_Levi hg φ) (φ c)
    (by rw [← map_character, ← map_pow, ← map_mul, hc, map_one])
  intro j
  have := lt j
  rw [Pi.smul_apply, smul_eq_mul, map_mul, ← Function.comp_apply (f := φ) (g := act _ _),
    comp_act] at this
  exact this

lemma noZeroLimit_family [DecidableEq ι] (hp : Scale w d p) {x : Tup n → K}
    (hx : Optimal x w)
    {I : Type} (g : I → GLs n K) (hg : ∀ i, g i ∈ Levi K p)
    (c : I → K) (hc : ∀ i, (c i) ^ d * character p (g i) = 1) :
    NoZeroLimit K (Function.swap (fun i => c i • act x (g i))) := by
  let e (i : I) := Pi.evalRingHom (fun _ => K) i
  let unpack (k : ℕ) : Gn k (I → K) ≃* (I → Gn k K) :=
    (Units.mapEquiv Matrix.piRingEquiv.toMulEquiv).trans MulEquiv.piUnits
  let G : GLs n (I → K) := fun j => (unpack _).symm (fun i => g i j)
  have hG : G ∈ Levi (I → K) p := fun j => mem_levi.mpr fun _ _ h =>
    funext fun i => mem_levi.mp (hg i j) h
  have hchar : c ^ d * character p G = 1 := by
    funext i
    change e i (_ * _) = 1
    rw [map_mul, map_pow, map_character]
    exact hc i
  have he : Function.swap (fun i => c i • act x (g i)) =
      c • act (algebraMap K (I → K) ∘ x) G := by
    funext j i
    change c i * _ = c i * _
    exact congrArg (c i * ·) (congrFun (comp_act (e i) (algebraMap K (I → K) ∘ x) G).symm j)
  rw [he]
  exact noZeroLimit_twist hp hx hG c hchar

/-! ## Rational points of twisted Levi -/

variable [DecidableEq ι]

lemma exists_fixed [CharZero K] (hp : Scale w d p) {x : Tup n → K} (hx : Optimal x w) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Word n m → ℚ,
      Fixed d p a ∧ monos m x ⬝ᵥ (Rat.castHom K ∘ a) ≠ 0 := by
  let A (z : twists d p) := z.val.1 • kron z.val.2
  let f := Rat.castHom K
  let c (z : twists d p) := f z.val.1
  let g (z : twists d p) := mapG f z.val.2
  let y (z : twists d p) := c z • act x (g z)
  have trans (z : twists d p) : ∃ u, A u = (A z)ᵀ := by
    have ht : (z.val.1, trG z.val.2) ∈ twists d p :=
      ⟨trG_mem_Levi z.prop.1, by simpa only [character_trG] using z.prop.2⟩
    exact ⟨⟨_, ht⟩, rfl⟩
  have equiv (z u : twists d p) : y (z * u) = y z ᵥ* (A u).map f := by
    have e : (A u).map f = c u • kron (g u) := by
      unfold g
      rw [kron_mapG]
      ext
      exact map_mul f _ _
    rw [e, vecMul_smul]
    change f (_ * _) • act x (mapG f (_ * _)) = c u • act (c z • act x (g z)) (g u)
    rw [map_mul, map_mul, act_mul, act_smul, mul_comm, mul_smul]
  have hlim : NoZeroLimit K (Function.swap y) := by
    apply noZeroLimit_family hp hx g (fun z => mapG_mem_Levi z.prop.1 f) c
    intro z
    unfold c g
    rw [← map_character, ← map_pow, ← map_mul, z.prop.2, map_one]
  have ey : y 1 = x := by
    change f 1 • act x (mapG f 1) = x
    rw [map_one, map_one, act_one, one_smul]
  obtain ⟨m, hm, a, ha, hne⟩ := exists_invariant A trans y equiv hlim
  rw [ey] at hne
  exact ⟨m, hm, a, fun c g h k => ha ⟨(c, g), h, k⟩, hne⟩

theorem exists_fixed_int [CharZero K] (hp : Scale w d p)
    {x : Tup n → K} (hx : Optimal x w) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Word n m → ℤ,
      Fixed d p (ivec ℚ a) ∧ monos m x ⬝ᵥ ivec K a ≠ 0 := by
  obtain ⟨m, hm, b, hb, hne⟩ := exists_fixed hp hx
  obtain ⟨D, hD, a, e⟩ := integer_multiple b
  have eK : ivec K a = (D : K) • (Rat.castHom K ∘ b) := by
    funext i
    simpa [ivec] using congrArg (Rat.castHom K) (e i)
  refine ⟨m, hm, a, ?_, ?_⟩
  · rw [show ivec ℚ a = (D : ℚ) • b from funext e]
    intro c g hg hc
    rw [mulVec_smul, hb c g hg hc]
  · rw [eK, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') hne

/-- Test invariance on diagonal matrices to constrain the counts
of each word in the support. -/
lemma Fixed.scale_counts (hp : Scale w d p)
    {m : ℕ} (hm : 0 < m) {a : Word n m → ℚ} (ha : Fixed d p a)
    {z : Word n m} (hz : a z ≠ 0) :
    Scale w m (counts z) := by
  refine ⟨hm, fun i => ?_⟩
  let c : ℚ := 2 ^ p i
  let u (j : Cell n) : ℚˣ := if j = i then Units.mk0 (2 ^ d) (by positivity) else 1
  have eu (f : Cell n → ℕ) : ∏ j, (u j).val ^ f j = ((2 : ℚ) ^ d) ^ f i := by
    simp [u, apply_ite Units.val, ite_pow]
  have hu : (c⁻¹) ^ d * character p (diagG u) = 1 := by
    rw [character_diagG, eu]
    unfold c
    rw [inv_pow, pow_right_comm, inv_mul_cancel₀ (by positivity)]
  have eq := congrFun (ha c⁻¹ (diagG u) (diagG_mem_Levi u) hu) z
  rw [tmat_smul, Fintype.card_fin, tmat_kron_diagG, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    mulVec_diagonal, eu, inv_pow, inv_mul_eq_iff_eq_mul₀ (by unfold c; positivity)] at eq
  unfold c at eq
  rw [← pow_mul, ← pow_mul] at eq
  have h := (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective (mul_right_cancel₀ hz eq)
  have := congrArg (Nat.cast (R := ℚ)) h
  rw [Nat.cast_mul, Nat.cast_mul, hp.cast, mul_assoc, mul_comm (w i)] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.pos.ne') this

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_TensorCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The tensor certificate

We prove `tensorPrinciple` using separation and the Levi invariant.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open OAI.LinearAlgebra.GeneralLinear Module Matrix
open OAI.NumberTheory.Transcendence.TPower

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : Weight n} {m d : ℕ} {p : Cell n → ℕ}
variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

/-! ## Polynomial extension of invariance -/

section
variable [DecidableEq ι] {a : Word n m → ℤ}

lemma map_transport (f : R →+* S) (a : Word n m → ℤ) (g : GLs n R) (z : Word n m) :
    f (transport a g z) = transport a (mapG f g) z := by
  unfold transport
  have h : f ∘ ivec R a = ivec S a := funext fun z => map_intCast f (a z)
  rw [RingHom.map_mulVec, h, kron_mapG, tmat_map]

lemma Fixed.interpolate (ha : Fixed d p (ivec ℚ a))
    {J : Type} (f : MvPolynomial J ℚ →+* S) (g : GLs n (MvPolynomial J ℚ))
    (hg : g ∈ Levi _ p) (hc : character p g = 1) :
    transport a (mapG f g) = ivec S a := by
  funext z
  have : transport a g z = (a z : MvPolynomial J ℚ) := by
    apply MvPolynomial.funext
    intro x
    let e := MvPolynomial.eval x
    have h := ha 1 _ (mapG_mem_Levi hg e) (by rw [← map_character, hc]; simp)
    rw [one_smul] at h
    rw [map_transport, map_intCast]
    exact congrFun h z
  rw [← map_transport, this, map_intCast]
  rfl

end

/-! ## Upper triangular change of basis -/

omit [Fintype ι] in
lemma Tri.par {g : GLs n R} (hg : Tri g) (hw : Increasing w) :
    g ∈ Par R w :=
  fun i => mem_par.mpr fun _ _ h => mem_par.mp (hg i) ((hw i).reflect_lt h)

omit [Fintype ι] in
lemma Tri.unit {g : GLs n K} (hg : Tri g) (a : Cell n) :
    IsUnit (diagVals g a) := by
  have h := (g a.1).isUnit
  rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular (hg a.1), IsUnit.prod_iff] at h
  exact h _ (Finset.mem_univ a.2)

lemma generic_unipotent (p : Cell n → ℕ) :
    ∃ g ∈ Levi (MvPolynomial (Entries n) ℚ) p, character p g = 1 ∧
      ∀ i j k, slot p i j = slot p i k →
        g i j k = if j < k then MvPolynomial.X ⟨i, j, k⟩ else (1 : Mat (n i) (n i) _) j k := by
  let A : Matrices n (MvPolynomial (Entries n) ℚ) := fun i => of fun j k =>
    if j < k ∧ slot p i j = slot p i k then MvPolynomial.X ⟨i, j, k⟩
    else (1 : Mat (n i) (n i) _) j k
  have fits (i) : (Pattern.full _).Fits (A i) :=
    fun _ _ h => ite_eq_right fun h' => h h'.1
  let g := fun i => Matrix.GeneralLinearGroup.mk'' (A i) (by rw [(fits i).det]; exact isUnit_one)
  refine ⟨g, ?_, Finset.prod_eq_one ?_, ?_⟩
  · refine fun i => mem_levi.mpr fun j k h => ?_
    change A i j k = 0
    simp [A, h, ne_of_apply_ne _ h]
  · intro i _
    have upper : (A i).BlockTriangular id :=
      N_le_par monotone_id (show g i ∈ Gn.N _ _ from fits i)
    change charOne (slot p i) (A i) = 1
    simp [charOne_of_upper _ upper, (fits i).diag]
  · intro i j k h
    change A i j k = _
    simp [A, h]

variable [DecidableEq ι] {a : Word n m → ℤ}

/-- Replace upper triangular g, keeping its same-weight blocks, by a
Levi factor fixing a times a diagonal. -/
lemma Fixed.replace [CharZero K] (hp : Scale w d p) (ha : Fixed d p (ivec ℚ a))
    {g : GLs n K} (hg : Tri g) :
    ∃ h ∈ Levi K w, transport a h = ivec K a ∧
      ∃ u : Cell n → Kˣ, (∀ i, (u i).val = diagVals g i) ∧
        ∀ i j k, slot w i j = slot w i k → g i j k = (h * diagG u) i j k := by
  let u := fun i => (hg.unit i).unit
  obtain ⟨b, hb, hc, he⟩ := generic_unipotent p
  let f := MvPolynomial.eval₂Hom (Rat.castHom K)
    (fun z : Entries n => g z.1 z.2.1 z.2.2 / (u ⟨z.1, z.2.2⟩).val)
  refine ⟨mapG f b, mapG_mem_Levi (hp.levi_to_weight hb) f, ha.interpolate f b hb hc,
    u, fun _ => rfl, fun i j k hjk => ?_⟩
  rw [Pi.mul_apply, Units.val_mul, diagG, Gn.val_diag, mul_diagonal]
  change g i j k = f (b i j k) * (u ⟨i, k⟩).val
  rw [he i j k (hp.eq_iff.mpr hjk)]
  rcases lt_trichotomy j k with h|rfl|h
  · simp [h, f]
  · rw [ite_eq_right (lt_irrefl _), one_apply_eq, map_one, one_mul]
    rfl
  · rw [ite_eq_right h.not_gt, one_apply_ne h.ne', map_zero, zero_mul]
    exact mem_par.mp (hg i) h

variable {c : Cell n → ℕ}

lemma contract_act (x : Tup n → R) (g : GLs n R) :
    contract a (act x g) = monos m x ⬝ᵥ transport a g := by
  rw [contract, transport, monos_act, dotProduct_mulVec]

lemma contract_diagG (hc : WithCounts a c) (x : Tup n → R) (u : Cell n → Rˣ) :
    contract a (act x (diagG u)) = contract a x * ∏ i, (u i).val ^ c i := by
  rw [contract_act, transport, tmat_kron_diagG, contract, dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mulVec_diagonal]
  by_cases hz : a z = 0
  · simp [ivec, hz]
  rw [hc z hz, mul_comm _ (ivec R a z), mul_assoc]

lemma Fixed.equivariant [CharZero K] (hp : Scale w d p) (ha : Fixed d p (ivec ℚ a))
    (hm : 0 < m) (hc : WithCounts a c)
    (hw : Increasing w) {x : Tup n → K} (hx : Feasible (Function.support x) w)
    {g : GLs n K} (hg : Tri g) :
    contract a (act x g) = contract a x * ∏ i, diagVals g i ^ c i := by
  obtain ⟨h, hh, htr, u, hu, he⟩ := ha.replace hp hg
  have hpar := Levi_le_Par ((Levi K w).mul_mem hh (diagG_mem_Levi u))
  trans contract a (act x (h * diagG u))
  · unfold contract dotProduct
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : a z = 0
    · simp [ivec, hz]
    have hscale := ha.scale_counts hp hm (show ivec ℚ a z ≠ 0 by simpa [ivec])
    rw [monos_act_congr_blocks (hg.par hw) hpar he hx hscale.cast]
  rw [act_mul, contract_diagG hc, contract_act, htr]
  simp [hu, contract]

lemma goodContract_exists [CharZero K] (hw : Increasing w)
    {x : Tup n → K} (hx : Optimal x w) : Nonempty (GoodContract x) := by
  obtain ⟨d, _, _, hp⟩ := hx.centered
  obtain ⟨m, hm, a, ha, hne⟩ := exists_fixed_int hp hx
  have scale (z : Word n m) (hz : a z ≠ 0) : Scale w m (counts z) :=
    ha.scale_counts hp hm (by simpa [ivec])
  obtain ⟨z, hz⟩ : ∃ z, a z ≠ 0 := by
    by_contra! hn
    exact hne (by simp [dotProduct, ivec, hn])
  have hc : WithCounts a (counts z) := fun b hb =>
    funext fun i =>
      Nat.cast_injective (R := ℚ) (((scale b hb).cast i).trans ((scale z hz).cast i).symm)
  exact ⟨⟨m, hm, a, counts z, hc, (scale z hz).increasing hw, counts_sum z, hne,
    fun _ => ha.equivariant hp hm hc hw hx.feasible⟩⟩

/-! ## Valuative estimates -/

/-! ## Conclusion -/

variable {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {t : MultilinearMap K E K} (e : ∀ i, Basis (Fin (n i)) K (E i))

theorem tensorPrinciple : TensorPrinciple where
  exists_cert := by
    intro K ι _ _ _ E _ _ _ n hdim t ht
    classical
    let e := fun i => Module.finBasisOfFinrankEq K (E i) (hdim i)
    obtain ⟨w, hw, g, h⟩ := exists_optimal (coords_ne e ht)
    choose f hf using fun i => changeMatrix_surj (e i) (g i)
    rw [← funext hf, act_coords] at h
    obtain ⟨b⟩ := goodContract_exists hw h
    exact ⟨b.cert f⟩
  triangulate := triangulate

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LogDifferential_Elimination
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elimination for log differentials over a valued field

The main local lemma for isometry, formulated with a log symbol so
it can also track residues.

Setup: algebraically closed valued extension K of a trivially valued
field k of characteristic zero. Let L(x) be dlog(x) (relative to k),
optionally decorated with extra data such as a residue. L must take
values in a module over the valuation ring and obey the log rules:

* multiplicative to additive on nonzero elements, L(0)=0,
* xL(x) additive on the valuation ring.

If an integral linear combination of L-symbols has differential part
in the K-linear span of the dlogs of a subfield E over k, we can rewrite it
as an **integral** combination of L-symbols of elements of E.

Key steps:

1. Algebraic. Induction on degree for an algebraic x. We do an integral
   implicit differentiation of the minimal polynomial; for this to work
   we center it at a point y that is zero or of lower degree, sufficiently
   close to x (take one closest among 0 and all critical points). The necessary
   valuation bound for coefficients comes from splitting the derivative.
2. Transcendental. For E(x), by factoring, we need besides symbols from E
   only L(x-y) for algebraic y. These give a chain of one-generator extensions
   (a closer y also takes care of a farther y), and are detected at differential
   level. This eliminates one transcendental at a time.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Dlog

open Polynomial

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M]

variable {O : ValuationSubring K} [Module O M] {l : K → M}

namespace IsLog

variable (hl : IsLog O l)
include hl

private lemma one : l 1 = 0 := by
  simpa using hl.mul one_ne_zero one_ne_zero

private lemma pow {x} (hx : x ≠ 0) (i : ℕ) : l (x ^ i) = i • l x := by
  induction i with
  | zero => rw [pow_zero, hl.one, zero_smul]
  | succ i ih => rw [pow_succ, hl.mul (pow_ne_zero _ hx) hx, ih, succ_nsmul]

private lemma scaled_apply {t} (ht : t ≠ 0) (x) :
    hl.scaled t x = x • l ((x : K) * t) := by
  by_cases hx : x = 0
  · rw [hx, zero_smul, map_zero]
  · rw [hl.mul (by simpa using hx) ht, smul_add]
    rfl

private lemma mem_step (S : Submodule O M) (x y : K)
    (h : O.valuation y ≤ O.valuation x)
    (hy : l y ∈ S) (hr : l (x - y) ∈ S) : l x ∈ S := by
  by_cases hx : x = 0
  · rw [hx, hl.zero]
    exact zero_mem _
  obtain ⟨a, rfl⟩ := (O.valuation_le_iff _ _).mp h
  have e := map_add (hl.scaled x) a (1 - a)
  rw [add_sub_cancel, hl.scaled_apply hx, hl.scaled_apply hx, hl.scaled_apply hx] at e
  simp only [OneMemClass.coe_one, one_mul, one_smul, AddSubgroupClass.coe_sub, sub_mul] at e
  rw [e]
  exact S.add_mem (S.smul_mem _ hy) (S.smul_mem _ hr)

private lemma mem_mul {S : Submodule O M} {x y : K} (hx : l x ∈ S) (hy : l y ∈ S) :
    l (x * y) ∈ S := by
  by_cases h : x * y = 0
  · rw [h, hl.zero]
    exact zero_mem _
  rw [hl.mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  exact S.add_mem hx hy

private lemma mem_div {S : Submodule O M} {x y : K} (hx : l x ∈ S) (hy : l y ∈ S) :
    l (x / y) ∈ S := by
  rw [div_eq_mul_inv]
  apply hl.mem_mul hx
  by_cases h : y = 0
  · rw [h, inv_zero, hl.zero]
    exact zero_mem _
  have he : l y⁻¹ = -l y := by
    rw [eq_neg_iff_add_eq_zero, ← hl.mul (inv_ne_zero h) h, inv_mul_cancel₀ h, hl.one]
  rw [he]
  exact S.neg_mem hy

omit hl in
private lemma coeff_bound [IsAlgClosed K] (p : K[X]) (r : K)
    (h : ∀ z, p.eval z = 0 → O.valuation r ≤ O.valuation (r - z)) (i : ℕ) :
    O.valuation (p.coeff i * r ^ i) ≤ O.valuation (p.eval r) := by
  induction p using split_induction generalizing i with
  | constant c => cases i <;> simp
  | step p z ih =>
    have hr := h z (by simp)
    have hz : O.valuation z ≤ O.valuation (r - z) := by
      simpa only [sub_sub_cancel] using O.valuation.map_sub_le hr le_rfl
    specialize ih (fun y hy => h y (by rw [eval_mul, hy, zero_mul]))
    rw [eval_mul, eval_sub, eval_X, eval_C, map_mul _ (eval r p)]
    cases i with
    | zero =>
      simpa [O.valuation.map_neg] using mul_le_mul' (ih 0) hz
    | succ i =>
      rw [coeff_mul_X_sub_C, sub_mul]
      apply O.valuation.map_sub_le
      · rw [pow_succ, ← mul_assoc, map_mul]
        exact mul_le_mul' (ih i) hr
      · rw [mul_right_comm, map_mul]
        exact mul_le_mul' (ih _) hz

-- Logarithmic implicit differentiation with bounded coefficients.
-- Assume p(r)=0, r p'(r) ≠ 0; normalize terms aᵢ = pᵢ rⁱ / (r p'(r)).
-- Then Σ aᵢ = 0 and Σ i aᵢ = 1, and all aᵢ are integral provided
-- r stays at distance ≥ |r| from all roots of p'. This integrality follows
-- from coeff_bound applied to p': |i aᵢ| ≤ 1.
-- The log rules give Σ aᵢ L(pᵢ) + L(r) = 0.
private lemma implicit_step [IsAlgClosed K] (S : Submodule O M)
    (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)
    (p : K[X]) (r : K) (hr : r ≠ 0) (hp : p.eval r = 0)
    (hd : (derivative p).eval r ≠ 0)
    (hc : ∀ z, (derivative p).eval z = 0 → O.valuation r ≤ O.valuation (r - z))
    (hs : ∀ i, l (p.coeff i) ∈ S) :
    l r ∈ S := by
  let t := (derivative p).eval r * r
  have ht : t ≠ 0 := mul_ne_zero hd hr
  let a (i) := p.coeff i * r ^ i / t
  have h0 : ∑ i ∈ p.support, a i = 0 := by
    unfold a
    rw [eval_eq_sum, sum_def] at hp
    rw [← Finset.sum_div, hp, zero_div]
  have ha (i : ℕ) (hi : i ≠ 0) : a i ∈ O := by
    obtain _ | i := i
    · contradiction
    have h := coeff_bound (derivative p) r hc i
    rw [coeff_derivative, mul_right_comm _ (_ + 1), map_mul, hv, mul_one] at h
    rw [← O.valuation_le_one_iff]
    unfold a
    rw [map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr ht), pow_succ, ← mul_assoc, map_mul,
      map_mul _ _ r]
    exact mul_le_mul' h le_rfl
  have hb (i) : a i ∈ O := by
    by_cases hi : i ≠ 0
    · exact ha _ hi
    push Not at hi
    subst i
    by_cases hn : p.coeff 0 = 0
    · simp [a, hn]
    rw [← Finset.add_sum_erase _ _ (mem_support_iff.mpr hn)] at h0
    rw [eq_neg_of_add_eq_zero_left h0]
    exact neg_mem (sum_mem (fun _ h => ha _ (Finset.mem_erase.mp h).1))
  let b (i) : O := ⟨a i, hb i⟩
  have hb0 : ∑ i ∈ p.support, b i = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact h0
  have hb1 : ∑ i ∈ p.support, b i * (i : O) = 1 := by
    apply (show Function.Injective (algebraMap O K) from Subtype.val_injective)
    simp only [map_sum, map_mul, map_natCast, map_one]
    change ∑ i ∈ p.support, a i * (i : K) = 1
    unfold a
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, div_eq_one_iff_eq ht]
    unfold t
    rw [derivative_eval, sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    cases i with
    | zero => simp
    | succ i => rw [mul_right_comm _ (r ^ _), pow_succ, Nat.add_sub_cancel, ← mul_assoc _ _ r]
  have he : (∑ i ∈ p.support, b i • l (p.coeff i)) + l r = 0 := by
    conv_lhs =>
      rhs
      rw [← one_smul O (l r), ← hb1, Finset.sum_smul]
    rw [← Finset.sum_add_distrib, ← map_zero (hl.scaled t), ← hb0, map_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hei : (b i : K) * t = p.coeff i * r ^ i := div_mul_cancel₀ _ ht
    rw [hl.scaled_apply ht, hei, hl.mul (mem_support_iff.mp hi) (pow_ne_zero _ hr),
      hl.pow hr, smul_add, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [eq_neg_of_add_eq_zero_right he]
  exact S.neg_mem (sum_mem (fun _ _ => S.smul_mem _ (hs _)))

open IntermediateField

variable [IsAlgClosed K] {E : Type*} [Field E] [Algebra E K]
variable (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)

omit hl [IsAlgClosed K] in
private lemma adjoin_alg {y z : K} (hy : IsAlgebraic E y) (hz : z ∈ E⟮y⟯) :
    IsAlgebraic E z := by
  have := isAlgebraic_adjoin_simple hy.isIntegral
  exact (Algebra.IsAlgebraic.isAlgebraic (⟨z, hz⟩ : E⟮y⟯)).algHom E⟮y⟯.val

include hv

private lemma center_step (S : Submodule O M) (p : E[X]) (x : K)
    (hp : aeval x p = 0) (hd : aeval x (derivative p) ≠ 0)
    (h : ∀ y : K, y = 0 ∨ aeval y (derivative p) = 0 → ∀ z ∈ E⟮y⟯, l z ∈ S) :
    l x ∈ S := by
  classical
  by_cases hx : x = 0
  · rw [hx, hl.zero]
    exact zero_mem _
  let q := (derivative p).map (algebraMap E K)
  have hq : q ≠ 0 := by
    unfold q
    exact fun e => hd (by rw [aeval_def, ← eval_map, e, eval_zero])
  let t := insert (0 : K) q.roots.toFinset
  have ht (y) : y ∈ t ↔ y = 0 ∨ aeval y (derivative p) = 0 := by
    rw [Finset.mem_insert, Multiset.mem_toFinset, mem_roots hq, aeval_def, ← eval_map]
    rfl
  obtain ⟨y, hy, hmin⟩ := t.exists_min_image (fun y => O.valuation (x - y)) (by simp [t])
  have hy' := (ht y).mp hy
  have hr : x - y ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact hy'.elim hx hd)
  have hyb : O.valuation y ≤ O.valuation x := by
    have hm := hmin 0 ((ht _).mpr (.inl rfl))
    rw [sub_zero] at hm
    simpa only [sub_sub_cancel] using O.valuation.map_sub_le le_rfl hm
  specialize h _ hy'
  refine hl.mem_step S x y hyb (h _ (mem_adjoin_simple_self E y)) ?_
  let u := (p.map (algebraMap E K)).comp (X + C y)
  have hdu (z : K) : (derivative u).eval z = aeval (z + y) (derivative p) := by
    rw [derivative_comp, derivative_map, derivative_add, derivative_X, derivative_C,
      add_zero, one_mul, eval_comp, eval_add, eval_X, eval_C, eval_map, aeval_def]
  apply hl.implicit_step S hv u (x - y) hr
  · rwa [eval_comp, eval_add, eval_X, eval_C, sub_add_cancel, eval_map, ← aeval_def]
  · rwa [hdu, sub_add_cancel]
  · intro z hz
    rw [hdu] at hz
    rw [sub_right_comm, sub_sub]
    exact hmin _ ((ht _).mpr (.inr hz))
  · intro i
    let w := (p.map (algebraMap E E⟮y⟯)).comp (X + C (AdjoinSimple.gen E y))
    have he : w.map (algebraMap E⟮y⟯ K) = u := by
      rw [map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
        Polynomial.map_add, map_X, map_C]
      rfl
    rw [← he, coeff_map]
    exact h _ (w.coeff i).property

variable [CharZero K]

private lemma mem_alg (S : Submodule O M)
    (hs : ∀ z, l (algebraMap E K z) ∈ S) {x : K} (hx : IsAlgebraic E x) :
    l x ∈ S := by
  have : CharZero E := CharZero.of_module K
  induction hn : (minpoly E x).natDegree using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hd := (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero
      (minpoly.aeval E x)
    refine hl.center_step hv S _ x (minpoly.aeval E x) hd ?_
    rintro y (rfl | hy) z hz
    · rw [adjoin_zero, IntermediateField.mem_bot] at hz
      obtain ⟨z, rfl⟩ := hz
      exact hs _
    have hd0 : derivative (minpoly E x) ≠ 0 := fun e => hd (by rw [e, map_zero])
    have hy' : IsAlgebraic E y := ⟨_, hd0, hy⟩
    have hz' := adjoin_alg hy' hz
    have := adjoin.finiteDimensional hy'.isIntegral
    refine ih _ ?_ hz' rfl
    calc
      (minpoly E z).natDegree ≤ (minpoly E y).natDegree := by
        rw [← adjoin.finrank hz'.isIntegral, ← adjoin.finrank hy'.isIntegral]
        exact finrank_le_of_le_right (adjoin_simple_le_iff.mpr hz)
      _ ≤ _ := natDegree_le_of_dvd (minpoly.dvd _ _ hy) hd0
      _ < _ := hn ▸ natDegree_derivative_lt (minpoly.natDegree_pos hx.isIntegral).ne'

omit hv [CharZero K] in
private lemma simple_aux (x : K) (U : Submodule O M)
    (he : ∀ z, l (algebraMap E K z) ∈ U)
    (hy : ∀ y, IsAlgebraic E y → l (x - y) ∈ U) :
    Submodule.span O (l '' (E⟮x⟯ : Set K)) ≤ U := by
  have heval (p : E[X]) : l (aeval x p) ∈ U := by
    rw [aeval_def, ← eval_map, (IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map]
    refine hl.mem_mul (he _) (Multiset.prod_induction (fun z => l z ∈ U) _
      (fun _ _ => hl.mem_mul) (by rw [hl.one]; exact zero_mem _) ?_)
    intro _ hz
    obtain ⟨y, hr, rfl⟩ := Multiset.mem_map.mp hz
    rw [mem_roots', IsRoot, eval_map, ← aeval_def] at hr
    exact hy y ⟨p, fun e => hr.1 (by rw [e, Polynomial.map_zero]), hr.2⟩
  rw [Submodule.span_le]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff _ _).mp hz
  exact hl.mem_div (heval p) (heval q)

private lemma simple_rep (x : K) (S : Submodule O M)
    (he : ∀ z, l (algebraMap E K z) ∈ S)
    {m : M} (hm : m ∈ Submodule.span O (l '' (E⟮x⟯ : Set K))) :
    ∃ w : K, m ∈ S ⊔ O ∙ l w := by
  let I := {y : K // IsAlgebraic E y}
  let y0 : I := ⟨0, isAlgebraic_zero⟩
  have : Nonempty I := ⟨y0⟩
  let T (y : I) := S ⊔ O ∙ l (x - y)
  have hle (y) : S ≤ T y := le_sup_left
  have ht (y : I) : l (x - y) ∈ T y :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hd : Directed (· ≤ ·) T := by
    have comp (y z : I) (h : O.valuation (x - y) ≤ O.valuation (x - z)) : T z ≤ T y := by
      refine sup_le (hle _) ((Submodule.span_singleton_le_iff_mem ..).mpr ?_)
      refine hl.mem_step _ _ _ h (ht _) ?_
      rw [sub_sub_sub_cancel_left]
      exact hle _ (hl.mem_alg hv S he (y.property.sub z.property))
    intro y z
    rcases le_total (O.valuation (x - y)) (O.valuation (x - z)) with h|h
    · exact ⟨y, le_rfl, comp _ _ h⟩
    · exact ⟨z, comp _ _ h, le_rfl⟩
  have hu := hl.simple_aux x (iSup T)
    (fun z => le_iSup T y0 (hle y0 (he z)))
    (fun y hy => le_iSup T ⟨y, hy⟩ (ht _)) hm
  obtain ⟨y, hy⟩ := (Submodule.mem_iSup_of_directed T hd).mp hu
  exact ⟨_, hy⟩

variable {k : Type*} [Field k] [Algebra k K] [Algebra k E] [IsScalarTower k E K]

private lemma simple_eliminate (f : M →ₗ[O] Ω[K⁄k]) (hf : ∀ x, f (l x) = dlog k x)
    (x : K) (m : M) (hm : m ∈ Submodule.span O (l '' (E⟮x⟯ : Set K)))
    (he : f m ∈ Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))) :
    m ∈ Submodule.span O (Set.range (fun y => l (algebraMap E K y))) := by
  let S := Submodule.span O (Set.range (fun y => l (algebraMap E K y)))
  have hs y : l (algebraMap E K y) ∈ S := Submodule.subset_span ⟨y, rfl⟩
  let V := Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))
  have hle : S ≤ (V.restrictScalars O).comap f := Submodule.span_le.mpr (by
    rintro _ ⟨y, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hf]
    exact Submodule.subset_span ⟨y, rfl⟩)
  obtain ⟨w, hw⟩ := hl.simple_rep hv x S hs hm
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine S.add_mem hy ?_
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact zero_mem _
  have hd := V.sub_mem he (show f y ∈ V from hle hy)
  have hc' : algebraMap O K c ≠ 0 := show (c : K) ≠ 0 by simpa using hc
  rw [map_add, add_sub_cancel_left, map_smul, hf, ← IsScalarTower.algebraMap_smul K,
    V.smul_mem_iff hc'] at hd
  exact S.smul_mem _ (hl.mem_alg hv S hs ((dlog_mem_span_iff K).mp hd))

/-- Elimination theorem: differential membership up to K-scaling
allows elimination retaining integrality and supplementary data. -/
theorem eliminate (f : M →ₗ[O] Ω[K⁄k]) (hf : ∀ x, f (l x) = dlog k x)
    (m : M) (hm : m ∈ Submodule.span O (Set.range l))
    (he : f m ∈ Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))) :
    m ∈ Submodule.span O (Set.range (fun y => l (algebraMap E K y))) := by
  rw [← Set.image_univ] at hm
  obtain ⟨t, _, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp hm
  let S := Submodule.span O (Set.range (fun y => l (algebraMap E K y)))
  refine induction_on_adjoin_finset t
    (fun F : IntermediateField E K => m ∈ Submodule.span O (l '' (F : Set K)) → m ∈ S)
    ?_ ?_ ?_
  · apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨y, rfl⟩
  · intro F x _ ih hx
    apply ih
    have : IsScalarTower k F K := .of_algebraMap_eq fun _ => rfl
    have h := hl.simple_eliminate (E := F) hv f hf x m hx
      (Submodule.span_mono (by
        rintro _ ⟨y, rfl⟩
        exact ⟨⟨_, F.algebraMap_mem y⟩, rfl⟩) he)
    refine Submodule.span_mono ?_ h
    rintro _ ⟨y, rfl⟩
    exact ⟨_, y.property, rfl⟩
  · exact (Submodule.mem_span_image_iff_exists_fun O).mpr
      ⟨t, IntermediateField.subset_adjoin _ _, c, hc⟩

end IsLog
end OAI.NumberTheory.Vojta.Geometry.Dlog
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LogDifferential_Isometry
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of isometry and residues

Both assertions when the ambient valued field is algebraically closed
are immediate applications of elimination. Descend using extensions
of duals (for isometry) and additive maps between the residue targets
(for residues).
-/

namespace OAI.NumberTheory.Vojta.Geometry
namespace Dlog

variable {K : Type} [Field K]

/-- Membership in a finitely generated lattice is detected on duals. -/
lemma dual_test (O : ValuationSubring K) {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (hv : ∀ x, v x ≤ 1 → x ∈ O)
    {M : Type} [AddCommGroup M] [Module K M] [Module O M] [IsScalarTower O K M]
    (S : Submodule O M)
    {ι : Type} (s : Finset ι) (x : ι → M) (hx : ∀ i ∈ s, x i ∈ S)
    (m : M)
    (hm : ∀ (f : M →ₗ[K] K) (c : Γ), (∀ i ∈ s, v (f (x i)) ≤ c) → v (f m) ≤ c) :
    m ∈ S := by
  classical
  induction s using Finset.strongInductionOn generalizing x m with
  | _ s ih =>
    by_cases h : m = 0
    · exact h ▸ S.zero_mem
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K h
    have hpos := v.pos_iff.mpr hf
    have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      exact hpos.not_ge (hm f _ (by simp)))
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => v (f (x i))) hs
    have hfm := hm f _ hmax
    have hjpos := hpos.trans_le hfm
    -- Project away from x j. The coefficient subtracted is always integral.
    let p := LinearMap.id - f.smulRight ((f (x j))⁻¹ • x j)
    have pe (a) : p a = a - (f a / f (x j)) • x j := by
      rw [div_eq_mul_inv, ← smul_smul]
      rfl
    have pj : p (x j) = 0 := by
      rw [pe, div_self (v.pos_iff.mp hjpos), one_smul, sub_self]
    have ps (a) (ha : v (f a) ≤ v (f (x j))) : p a ∈ S ↔ a ∈ S := by
      have hr : f a / f (x j) ∈ O :=
        hv _ (by rwa [map_div₀, div_le_one₀ hjpos])
      rw [pe, show f a / _ = algebraMap O K ⟨_, hr⟩ from rfl,
        IsScalarTower.algebraMap_smul, S.sub_mem_iff_left (S.smul_mem _ (hx j hj))]
    refine (ps m hfm).mp (ih _ (Finset.erase_ssubset hj) (p ∘ x) ?_ _ ?_)
    · intro i hi
      exact (ps _ (hmax _ (Finset.mem_of_mem_erase hi))).mpr
        (hx _ (Finset.mem_of_mem_erase hi))
    · intro g c hgc
      refine hm (g.comp p) c (fun i hi => ?_)
      by_cases hij : i = j
      · rw [LinearMap.comp_apply, hij, pj, map_zero, map_zero]
        exact zero_le
      exact hgc i (Finset.mem_erase.mpr ⟨hij, hi⟩)

open OAI.NumberTheory.Transcendence

variable {k L : Type} [Field k] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

local notation "pull" => KaehlerDifferential.map k k K L
local notation "down " P : max => ValuationSubring.comap P (algebraMap K L)
local notation : max "lift " P : max => RZ.valuationMap (B := P) (algebraMap K L) le_rfl

lemma map_sum_pull (P : ValuationSubring L) {ι : Type} (s : Finset ι)
    (a : ι → down P) (x : ι → K) :
    pull (∑ i ∈ s, a i • dlog k (x i)) =
      ∑ i ∈ s, lift P (a i) • dlog k (algebraMap K L (x i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← IsScalarTower.algebraMap_smul K, map_smul, map_dlog,
    ← IsScalarTower.algebraMap_smul L, ← IsScalarTower.algebraMap_smul L (lift P _)]
  rfl

lemma dlog_isLog (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) :
    IsLog O (dlog k) where
  zero := dlog_zero k
  mul := dlog_mul k
  add x y := by
    have h (z : O) : z • dlog k (z : K) = KaehlerDifferential.D k K z := by
      rw [← IsScalarTower.algebraMap_smul K, ValuationSubring.algebraMap_apply, self_smul_dlog]
    rw [h, h, h, AddMemClass.coe_add, map_add]

variable [CharZero k]

lemma val_nat (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (i : ℕ) : O.valuation ((i : K) + 1) = 1 := by
  let f := (algebraMap k K).codRestrict O hk
  have hu : IsUnit (f (i.succ : k)) :=
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))).map f
  have h : O.valuation (algebraMap k K i.succ) = 1 := (O.valuation_eq_one_iff _).mp hu
  rwa [map_natCast, Nat.cast_succ] at h

omit [CharZero k] in
lemma up_hyp (P : ValuationSubring L) (hk : ∀ x, algebraMap k K x ∈ down P)
    (x) : algebraMap k L x ∈ P := by
  rw [IsScalarTower.algebraMap_apply k K L]
  exact hk x

lemma descend (P : ValuationSubring L)
    {ι : Type} (x : ι → Ω[K⁄k]) (ω : Ω[K⁄k])
    (h : pull ω ∈ Submodule.span P (Set.range (pull ∘ x))) :
    ω ∈ Submodule.span (down P) (Set.range x) := by
  rw [← Set.image_univ] at h
  obtain ⟨t, _, a, ha⟩ := (Submodule.mem_span_image_iff_exists_fun P).mp h
  refine dual_test _ (P.valuation.comap (algebraMap K L))
    (fun y => (P.valuation_le_one_iff _).mp) (Submodule.span _ (Set.range x)) t x
    (fun i _ => Submodule.subset_span ⟨_, rfl⟩) ω ?_
  intro f c hfc
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  obtain ⟨g, hg⟩ := exists_extend_dual L ((Algebra.linearMap K L).comp f)
  change ∀ z, g (pull z) = algebraMap K L (f z) at hg
  change P.valuation (algebraMap K L (f ω)) ≤ _
  rw [← hg, ← ha, map_sum]
  refine P.valuation.map_sum_le (fun i _ => ?_)
  rw [Function.comp_apply, ← IsScalarTower.algebraMap_smul L, map_smul, hg, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left' (P.valuation_le_one _)).trans (hfc i i.property)

lemma restrict_aux [IsAlgClosed L] {E : Type} [Field E] [Algebra k E] [Algebra E K]
    [Algebra E L] [IsScalarTower k E K] [IsScalarTower E K L] [IsScalarTower k E L]
    (P : ValuationSubring L) (hk : ∀ x, algebraMap k K x ∈ down P)
    (ω : Ω[K⁄k]) (h : ω ∈ logLattice k (down P))
    (h' : ω ∈ Submodule.span K (Set.range (fun x => dlog k (algebraMap E K x)))) :
    ω ∈ Submodule.span (down P) (Set.range (fun x => dlog k (algebraMap E K x))) := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  have eq : pull ∘ (fun x => dlog k (algebraMap E K x)) =
      (fun x => dlog k (algebraMap E L x)) := by
    ext x
    rw [Function.comp_apply, map_dlog, ← IsScalarTower.algebraMap_apply]
  apply descend P
  rw [eq]
  refine (dlog_isLog k P).eliminate (val_nat P (up_hyp P hk))
    LinearMap.id (fun _ => rfl) _ ?_ ?_
  · rw [logLattice, ← Set.image_univ] at h
    obtain ⟨t, _, a, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp h
    rw [map_sum_pull P _ a Subtype.val]
    exact sum_mem (fun _ _ => Submodule.smul_mem _ _ (dlog_mem k P _))
  · rw [← eq, LinearMap.id_apply]
    let V := Submodule.span L (Set.range (pull ∘ (fun x => dlog k (algebraMap E K x))))
    change ω ∈ (V.restrictScalars K).comap pull
    refine Submodule.span_le.mpr ?_ h'
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x, rfl⟩

open IsLocalRing

lemma OrderMap.zero {P : ValuationSubring L} {κ : Type} [Field κ] {ord : L → κ}
    (ho : OrderMap P ord) : ord 0 = 0 :=
  ho.vanishes _ P.zero_mem (by rw [inv_zero]; exact P.zero_mem)

lemma residue_closed [IsAlgClosed L] (P : ValuationSubring L)
    (hk : ∀ x, algebraMap k L x ∈ P)
    (ord : L → ResidueField P) (ho : OrderMap P ord)
    {ι : Type} (s : Finset ι) (a : ι → P) (x : ι → L)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, residue P (a i) * ord (x i) = 0 := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  let l (z) := (dlog k z, ord z)
  have van (z : P) : z • ord z = 0 := by
    rw [Algebra.smul_def]
    by_cases hz : z ∈ maximalIdeal P
    · exact mul_eq_zero.mpr (.inl ((residue_eq_zero_iff z).mpr hz))
    have he := (P.valuation_eq_one_iff z).mp (not_not.mp hz)
    exact mul_eq_zero.mpr (.inr (ho.vanishes _ z.property
      (by rw [← P.valuation_le_one_iff, map_inv₀, he, inv_one])))
  have hl : IsLog P l := by
    refine ⟨Prod.ext (dlog_zero k) ho.zero,
      fun hy hz => Prod.ext (dlog_mul k hy hz) (ho.mul _ _ hy hz),
      fun y z => Prod.ext ((dlog_isLog k P).add y z) ?_⟩
    change (y + z) • ord ((y + z : P) : L) = y • ord y + z • ord z
    rw [van, van, van, add_zero]
  let m := ∑ i ∈ s, a i • l (x i)
  have he := hl.eliminate (E := k) (val_nat P hk) (LinearMap.fst P _ _) (fun _ => rfl) m
    (sum_mem (fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) (by
      unfold m
      rw [LinearMap.fst_apply, Prod.fst_sum]
      rw [show (∑ i ∈ s, (a i • l (x i)).1) = 0 from h]
      exact zero_mem _)
  have hz : m ∈ (LinearMap.snd P _ _).ker := by
    refine Submodule.span_le.mpr ?_ he
    rintro _ ⟨z, rfl⟩
    exact ho.vanishes _ (hk z) (by rw [← map_inv₀]; exact hk _)
  have : m.2 = 0 := hz
  unfold m at this
  simp only [Prod.snd_sum, Prod.smul_snd, l, Algebra.smul_def] at this
  exact this

variable {κ : Type} [Field κ]

open Additive in
lemma extend_order [CharZero κ] (P : ValuationSubring L)
    (ord : K → κ) (ho : OrderMap (down P) ord) :
    ∃ ord', OrderMap P ord' ∧ ∀ x, ord' (algebraMap K L x) = ord x := by
  let f := MonoidHom.toAdditive (Units.map (algebraMap K L).toMonoidHom)
  let g : Additive Kˣ →+ κ := {
    toFun := fun a => ord (toMul a : Kˣ)
    map_zero' := ho.vanishes 1 (one_mem _) (by rw [inv_one]; exact one_mem _)
    map_add' := fun a b => ho.mul _ _ (toMul a : Kˣ).ne_zero (toMul b).ne_zero
  }
  obtain ⟨ord', ho', he⟩ := order_extend (O := P) f g (by
    intro a ha
    obtain ⟨h1, h2⟩ := (val_eq_one_iff _ (toMul (f a)).ne_zero).mp ha
    refine ho.vanishes (toMul a : Kˣ) h1 ?_
    rw [ValuationSubring.mem_comap, map_inv₀]
    exact h2)
  refine ⟨ord', ho', fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, map_zero, ho'.zero, ho.zero]
  exact he (ofMul (Units.mk0 x hx))

lemma residue_aux [IsAlgClosed L] (P : ValuationSubring L)
    (hk : ∀ x, algebraMap k K x ∈ down P)
    (red : (down P) →+* κ) [IsLocalHom red]
    (ord : K → κ) (ho : OrderMap (down P) ord)
    {ι : Type} (s : Finset ι) (a : ι → down P) (x : ι → K)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, red (a i) * ord (x i) = 0 := by
  by_contra hn
  let := (ResidueField.lift red).toAlgebra
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ResidueField (down P)) hn
  let g := ResidueField.map (lift P)
  have hfg b z : g (f (red b * z)) = residue P (lift P b) * g (f z) := by
    have e : red b * z = residue (down P) b • z := rfl
    rw [e, map_smul, smul_eq_mul, map_mul, ResidueField.map_residue]
  have := residue_char_zero k (up_hyp P hk) (residue P)
  obtain ⟨ord', ho', he⟩ := extend_order P (fun y => g (f (ord y))) (by
    constructor
    · intro y hy hy'
      rw [ho.vanishes y hy hy', map_zero, map_zero]
    · intro y z hy hz
      rw [ho.mul _ _ hy hz, map_add, map_add])
  have hr := residue_closed P (up_hyp P hk) ord' ho' s (fun i => lift P (a i))
    (fun i => algebraMap K L (x i)) (by rw [← map_sum_pull P s a x, h, map_zero])
  apply hf
  apply g.injective
  simpa only [map_sum, hfg, map_zero, he] using hr

end Dlog

/-- Isometry and residue lemmas, for use in the proof of Theorem A. -/
theorem dlogIsometry : DlogIsometry := by
  constructor
  · intro k E K _ _ _ _ _ _ _ _ O
    obtain ⟨P, rfl⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension (algebraMap K (AlgebraicClosure K)) O
    exact Dlog.restrict_aux P
  · intro k K κ _ _ _ _ _ O
    obtain ⟨P, rfl⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension (algebraMap K (AlgebraicClosure K)) O
    intro hk red _ ord hz hm ι s a x h
    exact Dlog.residue_aux P hk red ord ⟨hz, hm⟩ s a x h

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_SimpleCrossings
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic operations with SNC boundaries -/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open Scheme.IdealSheafData

variable {f : X ⟶ S} {D : Set X}

lemma SNC.smooth (h : SNC f D) : Smooth f :=
  have ⟨_, _, hs, _⟩ := h
  hs.smooth

lemma supports_comap {ι : Type} {I : ι → X.IdealSheafData}
    (h : ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support) (p : Y ⟶ X) :
    ∀ y, y ∈ p ⁻¹' D ↔ ∃ i, y ∈ ((I i).comap p).support := by
  simpa only [mem_support_comap, Set.mem_preimage] using fun y => h (p y)

lemma SNC.precomp (h : SNC f D) (p : Y ⟶ X) [Smooth p] :
    SNC (p ≫ f) (p ⁻¹' D) := by
  obtain ⟨_, _, hs, hD⟩ := h
  exact ⟨_, _, hs.precomp p, supports_comap hD p⟩

open CategoryTheory.Limits

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Reduced
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduced structure on SNC boundaries

Over a reduced base, the reduced structure on a relative SNC boundary
has ideal the product of the label ideals. In particular it's Cartier,
and the formula persists on pullback as long as the pullback is SNC with
the same labels, again over a reduced base.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Vojta.Geometry

open Scheme.IdealSheafData

variable {X Y S T : Scheme.{0}}

variable {f : X ⟶ S} {D : Set X} {ι : Type} {I : ι → X.IdealSheafData}

variable {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}

open CategoryTheory.Limits TopologicalSpace

lemma isCartier_boundaryIdeal_comap (p : Y ⟶ X) [Smooth p]
    (h : (boundaryIdeal D).IsCartier) : (boundaryIdeal (p ⁻¹' D)).IsCartier := by
  rw [boundaryIdeal_comap]
  exact h.comap p

open IsLocalRing

open Filter Topology

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_CanonicalComparison
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparisons of canonical bundles (statements)
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

lemma constRdim (f : X ⟶ S) [Smooth f] [PreconnectedSpace X] : ConstRdim f :=
  have ⟨_, e⟩ := f.isLocallyConstant_rdim.exists_eq_const
  ⟨_, congrFun e⟩

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Scheme_FunctionField
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Function field notation/API

`X.Fn` is mathlib's function field as a type. It is definitionally also the generic
stalk but given a distinct name for typeclass inference.

* `π.spFn` for a scheme over `Sp A` gives the hom `A →+* X.Fn`; induced algebra
  via `letI := π.spFn.toAlgebra`.
* `X.toFn x : X.Os x →+* X.Fn` generization.
* `X.ptFn : X.pt X.Fn` generic point.
-/

section
noncomputable section
open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]

lemma Hom.spOs_apply (π : X ⟶ Sp A) (x : X) (a : A) : π.spOs x a = π.spCoord a x := rfl

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Chart
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.arrow_vertical _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.semilinear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection _root_.OAI.NumberTheory.Transcendence.Geom.transpose_add _root_.OAI.NumberTheory.Transcendence.Geom.transpose_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local boundary coordinate systems

We find log charts on relative SNC pairs over reduced bases.
Differential independence in all characteristics is built into the definitions.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

variable {f : X ⟶ S} {D : Set X} {x : X} {ι : Type} [Fintype ι]

open Scheme.IdealSheafData
open scoped nonZeroDivisors

namespace IsLogChart

variable {z : ι → X.Os x}

lemma regular (h : IsLogChart f D x z) (i : ι) : z i ∈ (X.Os x)⁰ :=
  h.chart.coord.mem_nonZeroDivisors i

lemma ne_zero (h : IsLogChart f D x z) (i : ι) : z i ≠ 0 :=
  nonZeroDivisors.ne_zero (h.regular i)

lemma associated (h : IsLogChart f D x z) (hc : (boundaryIdeal D).IsCartier) :
    Associated (boundarySection D x) (∏ i, z i) := by
  obtain ⟨u, hu, e⟩ := exists_unit_of_span_eq ((cuts_boundary hc).regular hc x)
    (((cuts_boundary hc).stalk x).symm.trans h.eqn)
  exact ⟨hu.unit, (mul_comm _ _).trans e⟩

open Filter Topology

end IsLogChart

open KaehlerDifferential

open Scheme.Hom

open Filter Topology OAI.NumberTheory.Transcendence LineBundle

lemma exists_unit_frame (L : X.Line) {a : X.Os x} (ha : IsUnit a) :
    ∃ u : X.Rawˣ, L.RegAt x u.val ∧ u.val x = a := by
  classical
  obtain ⟨s, hs, rfl⟩ := L.sheets.exists_regAt a
  let t : X.Raw := fun y => if IsUnit (s y) then s y else 1
  have ht : IsUnit t :=
    Pi.isUnit_iff.mpr fun y => by dsimp [t]; split <;> simp_all only [isUnit_one]
  exact ⟨ht.unit, RegAt.congr (L := L) hs ((RegAt.eventually_isUnit hs ha).mono
    fun _ hy => (ite_eq_left hy).symm), ite_eq_left ha⟩

variable [IsIntegral X]

lemma IsLogChart.toFn_ne_zero {z : ι → X.Os x} (h : IsLogChart f D x z) (i : ι) :
    X.toFn x (z i) ≠ 0 :=
  (map_ne_zero_iff _ (X.toFn_injective x)).mpr (h.ne_zero i)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_JacobianScalar
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The determinant line and Jacobian scalar

For vector bundles of rank n on a scheme, we identify a line representing
the determinant. We deduce multiplicativity of this line in exact sequences.
After a choice of identification, we have volume functions (regular in
this line), with a simple formula under bundle maps. Their conversion factor
is the Jacobian scalar, regular in the ratio of determinant lines.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh

open LineBundle

variable {X Y : Scheme.{0}} {M N P : ModSh X.𝒪}

variable {n : ℕ}

lemma detLine_zero_rank (h : M.VBOfRank 0) : M.detLine.Isomorphic 1 := by
  rw [isomorphic_iff_equiv, toMod_one]
  exact ⟨h.detEquiv.symm.trans M.exteriorZero⟩

lemma detLine_exact {a b c : ℕ} (u : M.Hom N) (v : N.Hom P)
    (hu : ∀ x, Function.Injective (u x))
    (he : ∀ x, Function.Exact (u x) (v x))
    (hv : ∀ x, Function.Surjective (v x))
    (hM : M.VBOfRank a) (hN : N.VBOfRank b) (hP : P.VBOfRank c) (hr : a + c = b) :
    N.detLine.Isomorphic (M.detLine * P.detLine) := by
  rw [isomorphic_iff_equiv, toMod_mul]
  exact ⟨hN.detEquiv.symm.trans <|
    (detExact u v hu he hv hM.exists_basis hP.exists_basis hr).symm.trans <|
    (hM.detEquiv.tensor hP.detEquiv).trans <|
    tensorTwist _ _⟩

open Module

namespace VBOfRank

variable (h : M.VBOfRank n) {x : X}

lemma regAt_volume {t : Fin n → M.Raw} (ht : ∀ i, M.RegAt x (t i)) :
    M.detLine.RegAt x (fun y => h.volume y (fun i => t i y)) :=
  h.detEquiv.toHom.regAt (M.regAt_wedge ht)

lemma volume_basis (b : Basis (Fin n) (X.Os x) (M x)) (v : Fin n → M x) :
    h.volume x v = h.volume x b * b.det v :=
  DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b (h.volume x)) v

lemma isUnit_volume_basis (b : Basis (Fin n) (X.Os x) (M x)) :
    IsUnit (h.volume x b) := by
  obtain ⟨w, e⟩ := (h.detLinearEquiv x).surjective 1
  refine isUnit_iff_exists_inv'.mpr ⟨Wedge.volume b w, ?_⟩
  change Wedge.volume b w • h.detLinearEquiv x (Wedge.wedge _ n b) = _
  rw [← map_smul, Wedge.volume_smul, e]

lemma exists_os_basis (h : M.VBOfRank n) (x : X) :
    Nonempty (Basis (Fin n) (X.Os x) (M x)) :=
  h.exists_basis x

lemma isUnit_volume_iff (v : Fin n → M x) :
    IsUnit (h.volume x v) ↔ ∃ b : Basis (Fin n) (X.Os x) (M x), ⇑b = v := by
  refine ⟨?_, by rintro ⟨b, rfl⟩; exact h.isUnit_volume_basis b⟩
  obtain ⟨b⟩ := h.exists_os_basis x
  rw [h.volume_basis b, IsUnit.mul_iff, ← b.is_basis_iff_det]
  rintro ⟨_, hi, hs⟩
  exact ⟨Basis.mk hi hs.ge, Basis.coe_mk ..⟩

end VBOfRank

namespace Map

variable {Q : ModSh Y.𝒪} {p : Y ⟶ X}

section

variable {L : X.Line} {K : Y.Line} (u : Map p.map𝒪 L.toMod K.toMod)

lemma reg_lineScalar : (K / p.lineMap L).Reg u.lineScalar := by
  rw [div_eq_mul_inv, mul_comm]
  exact fun x => twRegOn_lineCoeff ((p.map𝒪.isBC_mapLine L).lift u) (Set.mem_univ x)

lemma lineScalar_mul_mapOs (y : Y) (a : X.Os (p y)) :
    u.lineScalar y * p.mapOs y a = u.stalkOs y a := by
  rw [mul_comm]
  exact (lineCoeff_apply ((p.map𝒪.isBC_mapLine L).lift u) y _).trans
    ((p.map𝒪.isBC_mapLine L).lift_apply u y a)

end

variable (u : Map p.map𝒪 M Q) (h : M.VBOfRank n) (k : Q.VBOfRank n)

lemma reg_jacobian : (Q.detLine / p.lineMap M.detLine).Reg (u.jacobian h k) :=
  (u.detMap h k).reg_lineScalar

lemma volume_comp (y : Y) (v : Fin n → M (p y)) :
    k.volume y (u.stalkOs y ∘ v) =
      u.jacobian h k y * p.mapOs y (h.volume (p y) v) := by
  rw [jacobian, lineScalar_mul_mapOs]
  apply congrArg (k.detLinearEquiv y)
  change Wedge.wedge _ _ _ = Wedge.mapₛₗ _ (u.stalkOs y)
    ((h.detLinearEquiv (p y)).symm (h.detLinearEquiv (p y) (Wedge.wedge _ _ _)))
  rw [LinearEquiv.symm_apply_apply, Wedge.mapₛₗ_wedge]

lemma isUnit_jacobian_iff (y : Y) :
    IsUnit (u.jacobian h k y) ↔ OAI.NumberTheory.Transcendence.IsBC (p.mapOs y) (u.stalkOs y) := by
  obtain ⟨b⟩ := h.exists_os_basis (p y)
  refine ((and_iff_left ((h.isUnit_volume_basis b).map (p.mapOs y))).symm).trans ?_
  rw [← IsUnit.mul_iff,
    ← u.volume_comp h k, k.isUnit_volume_iff]
  constructor
  · rintro ⟨c, e⟩
    exact OAI.NumberTheory.Transcendence.IsBC.of_basis b c _ (congrFun e.symm)
  · intro hb
    exact ⟨hb.basis b, funext (hb.basis_apply b)⟩

variable {u}

lemma IsBC.vbOfRank (hu : u.IsBC) (h : M.VBOfRank n) : Q.VBOfRank n :=
  fun _ => hu.isPullOn.freeAt Filter.univ_mem (h _)

lemma IsBC.detLine (hu : u.IsBC) (h : M.VBOfRank n) :
    Q.detLine.Isomorphic (p.lineMap M.detLine) := by
  have k := hu.vbOfRank h
  have : IsUnit (u.jacobian h k) :=
    Pi.isUnit_iff.mpr fun y => (u.isUnit_jacobian_iff h k y).mpr (hu y)
  exact Isomorphic.symm ⟨this.unit, principal_mul_eq_iff.mpr (u.reg_jacobian h k)⟩

end Map

lemma VBOfRank.pull (h : M.VBOfRank n) (p : Y ⟶ X) :
    (p.map𝒪.pullMod M).VBOfRank n :=
  (p.map𝒪.isBC_unitMod M).vbOfRank h

lemma VBOfRank.detLine_pull (h : M.VBOfRank n) (p : Y ⟶ X) :
    (p.map𝒪.pullMod M).detLine.Isomorphic (p.lineMap M.detLine) :=
  (p.map𝒪.isBC_unitMod M).detLine h

end OAI.NumberTheory.Transcendence.ModSh
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Cotangent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cotangent bundle -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry.cotangent

variable {X Y S T : Scheme.{0}} {f : X ⟶ S}

open LogSch

lemma dx_rel (f : X ⟶ S) (x : X) (a : S.Os (f x)) :
    dx f x (f.mapOs x a) = 0 :=
  Diff.rel_dx ((unitsMap f).log.stalk x) a

lemma regAt_dx (f : X ⟶ S) {x : X} {s : X.Raw} (h : X.RegAt x s) :
    (cotangent f).RegAt x (fun y => dx f y (s y)) :=
  (family f).diff.map_dx.regAt (X.regAt_𝒪.mpr h)

variable {x : X} {ι : Type*} {z : ι → X.Os x}

lemma basis_apply (h : f.Chart x z) (i) : basis h i = dx f x (z i) :=
  (family f).strictBasis_apply (unitsMap_strict f x) h i

variable {p : Y ⟶ X} {q : T ⟶ S}

section

variable {g : Y ⟶ T}

lemma mapSquare_dx (w : p ≫ f = g ≫ q) (y : Y) (a : X.Os (p y)) :
    (mapSquare w).stalkOs y (dx f (p y) a) = dx g y (p.mapOs y a) :=
  ((familyMap w).allows y).omegaMap_dx a

lemma isBC_of_chart (w : p ≫ f = g ≫ q) {y : Y} {z : ι → X.Os (p y)}
    (hf : f.Chart (p y) z) (hg : g.Chart y (p.mapOs y ∘ z)) :
    IsBC (p.mapOs y) ((mapSquare w).stalkOs y) :=
  IsBC.of_basis (basis hf) (basis hg) _ fun i => by
    rw [basis_apply, basis_apply, mapSquare_dx]; rfl

lemma isBC_mapSquare [Smooth f] (sq : IsPullback p g f q) : (mapSquare sq.w).IsBC := by
  intro y
  obtain ⟨z, h⟩ := (f.smoothAt (p y)).exists_chart
  exact isBC_of_chart _ h (h.baseChange sq)

end

variable {g : Y ⟶ S}

lemma mapOver_dx (w : p ≫ f = g) (y : Y) (a : X.Os (p y)) :
    (mapOver w).stalkOs y (dx f (p y) a) = dx g y (p.mapOs y a) :=
  mapSquare_dx _ _ _

lemma isBC_of_etaleAt [Smooth f] (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) :
    IsBC (p.mapOs y) ((mapOver w).stalkOs y) := by
  obtain ⟨z, h⟩ := (f.smoothAt (p y)).exists_chart
  exact isBC_of_chart _ h (w ▸ h.precomp hp)

lemma isBC_mapOver [Smooth f] [Etale p] (w : p ≫ f = g) : (mapOver w).IsBC :=
  fun y => isBC_of_etaleAt w (p.etaleAt y)

end OAI.NumberTheory.Vojta.Geometry.cotangent
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_SmoothDifferentials
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact sequence of smooth differentials; canonical comparison formulas -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

open Module

private lemma exact_of_basis {R M N P ι κ : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    {u : M →ₗ[R] N} {v : N →ₗ[R] P}
    (a : Basis ι R M) (b : Basis κ R P) (c : Basis (ι ⊕ κ) R N)
    (hu : ∀ i, u (a i) = c (.inl i))
    (hz : ∀ i, v (c (.inl i)) = 0)
    (hv : ∀ j, v (c (.inr j)) = b j) :
    Function.Injective u ∧ Function.Exact u v ∧ Function.Surjective v := by
  let e := c.equiv (a.prod b) (Equiv.refl _)
  have h₁ : e.toLinearMap.comp u = LinearMap.inl R M P := a.ext fun i => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hu, Basis.equiv_apply, Basis.prod_apply]
    rfl
  have h₂ : v = (LinearMap.snd R M P).comp e.toLinearMap := c.ext fun i => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equiv_apply, Basis.prod_apply]
    cases i with
    | inl i => exact hz _
    | inr j => exact hv _
  have hx (x : M) : e (u x) = (x, 0) := DFunLike.congr_fun h₁ x
  have hy (y : N) : v y = (e y).2 := DFunLike.congr_fun h₂ y
  refine ⟨fun x x' h => congrArg Prod.fst ((hx x).symm.trans
    ((congrArg e h).trans (hx x'))), fun y => ?_, fun z => ?_⟩
  · rw [hy]
    exact ⟨fun h => ⟨(e y).1, e.injective ((hx _).trans <| Prod.ext rfl h.symm)⟩, by
      rintro ⟨x, rfl⟩; rw [hx]⟩
  · exact ⟨e.symm (0, z), by rw [hy, e.apply_symm_apply]⟩

variable {X Y S T : Scheme.{0}}

namespace cotangent

variable (f : X ⟶ S) (g : S ⟶ T)

lemma towerRight_dx (x : X) (a : X.Os x) :
    towerRight f g x (dx (f ≫ g) x a) = dx f x a :=
  (mapSquare_dx (Category.id_comp (f ≫ g)) x a).trans
    (congrArg (dx f x) (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) a))

lemma tower_exact [Smooth f] [Smooth g] (x : X) :
    Function.Injective (towerLeft f g x) ∧
    Function.Exact (towerLeft f g x) (towerRight f g x) ∧
    Function.Surjective (towerRight f g x) := by
  obtain ⟨z, h⟩ := (f.smoothAt x).exists_chart
  obtain ⟨t, k⟩ := (g.smoothAt (f x)).exists_chart
  have bc : IsBC (f.mapOs x) ((f.map𝒪.unitMod (cotangent g)).stalkOs x) :=
    f.map𝒪.isBC_unitMod _ _
  refine exact_of_basis (R := X.Os x) (bc.basis (basis k)) (basis h)
    (basis (h.comp k)) (fun i => ?_) (fun i => ?_) (fun j => ?_)
  · rw [bc.basis_apply, basis_apply, basis_apply]
    exact ((f.map𝒪.isBC_unitMod (cotangent g)).lift_apply
      (mapOver (p := f) (f := g) rfl) x _).trans (mapOver_dx rfl _ _)
  · rw [basis_apply, towerRight_dx]
    exact dx_rel f x (t i)
  · rw [basis_apply, basis_apply, towerRight_dx]
    rfl

end cotangent

open cotangent

variable {f : X ⟶ S} [Smooth f]

lemma canonical_baseChange {p : Y ⟶ X} {q : T ⟶ S}
    {g : Y ⟶ T} (sq : IsPullback p g f q) (hf : ConstRdim f) :
    (canonical g).Isomorphic (p.lineMap (canonical f)) :=
  have ⟨_, e⟩ := hf
  (isBC_mapSquare sq).detLine (vb e)

lemma canonical_precomp (p : Y ⟶ X) [Etale p] (hf : ConstRdim f) :
    (canonical (p ≫ f)).Isomorphic (p.lineMap (canonical f)) :=
  have ⟨_, e⟩ := hf
  (isBC_mapOver rfl).detLine (vb e)

lemma canonical_comp {g : S ⟶ T} [Smooth g] (hf : ConstRdim f) (hg : ConstRdim g) :
    (canonical (f ≫ g)).Isomorphic (canonical f * f.lineMap (canonical g)) := by
  obtain ⟨m, e⟩ := hf
  obtain ⟨n, d⟩ := hg
  have t := tower_exact f g
  have e' (x : X) : (f ≫ g).rdim x = n + m := by rw [f.rdim_comp, e, d, add_comm]
  rw [mul_comm]
  exact (ModSh.detLine_exact _ _ (fun x => (t x).1) (fun x => (t x).2.1) (fun x => (t x).2.2)
    ((vb d).pull f) (vb e') (vb e) rfl).trans (((vb d).detLine_pull f).mul (.refl _))

lemma canonical_etale (f : X ⟶ S) [Etale f] : (canonical f).Isomorphic 1 :=
  ModSh.detLine_zero_rank (vb f.rdim_of_etale)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_LogCotangent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Log cotangent bundle on an SNC pair -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry.logCotangent

open LogSch

variable {X Y S : Scheme.{0}} {x : X} {f : X ⟶ S} {D : Set X}

section

variable (f D)

lemma dx_α (m : MonoidAt D x) : dx f D x (α D x m) = α D x m • dlog f D x m :=
  ((family f D).diff.stalk x).dx_α m

lemma inclusion_dx (x : X) (a : X.Os x) :
    (inclusion f D).stalkOs x (cotangent.dx f x a) = dx f D x a :=
  (((familyForget f D).allows x).omegaMap_dx a).trans <|
    congrArg (dx f D x) (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) a)

end

section

variable {p : Y ⟶ X} {g : Y ⟶ S} {E : Set Y}

lemma mapOver_dx (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) (a : X.Os (p y)) :
    (mapOver w s).stalkOs y (dx f D (p y) a) = dx g E y (p.mapOs y a) :=
  ((familyMap w s).allows y).omegaMap_dx a

end

end OAI.NumberTheory.Vojta.Geometry.logCotangent
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Volume
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Volumes of coordinate tuples -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S : Scheme.{0}} {f : X ⟶ S} {p : Y ⟶ X} {g : Y ⟶ S} {n : ℕ}

namespace SmoothN

lemma exists_chart (h : SmoothN f n) (x : X) : ∃ z : Fin n → X.Os x, f.Chart x z :=
  have := h.smooth
  h.rdim x ▸ (f.smoothAt x).exists_chart

lemma precomp (h : SmoothN f n) (p : Y ⟶ X) [Etale p] : SmoothN (p ≫ f) n :=
  have := h.smooth
  ⟨inferInstance, fun y => by rw [p.rdim_comp, h.rdim, p.rdim_of_etale, zero_add]⟩

lemma volume_chart (h : SmoothN f n) {x : X} {z : Fin n → X.Os x} (c : f.Chart x z) :
    IsUnit (h.volume x z) :=
  h.cot.isUnit_volume_iff _ |>.mpr ⟨_, funext (cotangent.basis_apply c)⟩

variable (h : SmoothN f n) (k : SmoothN g n)

lemma reg_jacobian (w : p ≫ f = g) :
    (canonical g / p.lineMap (canonical f)).Reg (h.jacobian k w) :=
  (cotangent.mapOver w).reg_jacobian h.cot k.cot

lemma volume_pull (w : p ≫ f = g) (y : Y) (z : Fin n → X.Os (p y)) :
    k.volume y (p.mapOs y ∘ z) = h.jacobian k w y * p.mapOs y (h.volume (p y) z) := by
  rw [volume, volume, jacobian, ← (cotangent.mapOver w).volume_comp]
  exact congrArg (k.cot.volume y) (funext fun i => (cotangent.mapOver_dx w y (z i)).symm)

lemma isUnit_jacobian (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) :
    IsUnit (h.jacobian k w y) :=
  have := h.smooth
  ((cotangent.mapOver w).isUnit_jacobian_iff h.cot k.cot y).mpr (cotangent.isBC_of_etaleAt w hp)

lemma volume_etale (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) (z : Fin n → X.Os (p y)) :
    Associated (p.mapOs y (h.volume (p y) z)) (k.volume y (p.mapOs y ∘ z)) := by
  rw [h.volume_pull k w, mul_comm]
  exact associated_mul_unit_right _ _ (h.isUnit_jacobian k w hp)

end SmoothN

variable {K : Type} [Field K]

namespace SNCN

open logCotangent

variable {f : X ⟶ Sp K} {D : Set X}

variable (h : SNCN f D n)

lemma volume_incl (x : X) (z : Fin n → X.Os x) :
    h.volume x z = h.sectionIncl x * h.dim.volume x z := by
  refine Eq.trans ?_ (((inclusion f D).volume_comp h.dim.cot h.logCot x
    (cotangent.dx f x ∘ z)).trans (congrArg (h.sectionIncl x * ·)
      (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) (h.dim.volume x z))))
  exact congrArg (h.logCot.volume x) (funext fun i => (inclusion_dx f D x (z i)).symm)

lemma volume_dlog (x : X) (m : Fin n → MonoidAt D x) :
    h.volume x (α D x ∘ m) =
      (∏ i, α D x (m i)) * h.logCot.volume x (_root_.OAI.NumberTheory.Vojta.Geometry.logCotangent.dlog f D x ∘ m) :=
  (congrArg (h.logCot.volume x) (funext fun i => dx_α f D (m i))).trans
    ((h.logCot.volume x).map_smul_univ (α D x ∘ m) (_root_.OAI.NumberTheory.Vojta.Geometry.logCotangent.dlog f D x ∘ m))

lemma volume_chart {x : X} {z : Fin n → X.Os x} (c : IsLogChart f D x z) :
    Associated (boundarySection D x) (h.volume x z) := by
  refine (c.associated h.snc.nc.isCartier).trans ?_
  obtain ⟨m, _, e⟩ := c.freeGenerators h.snc.nc
  obtain rfl : z = α D x ∘ m := (funext e).symm
  obtain ⟨b, hb⟩ := exists_basis h.snc.nc m c
  rw [h.volume_dlog]
  exact associated_mul_unit_right _ _ ((h.logCot.isUnit_volume_iff _).mpr ⟨b, funext hb⟩)

lemma associated_sectionIncl (x : X) : Associated (boundarySection D x) (h.sectionIncl x) := by
  obtain ⟨z, c⟩ := h.snc.exists_logChart x (h.dim.rdim x)
  refine (h.volume_chart c).trans ?_
  rw [h.volume_incl]
  exact (associated_mul_unit_right _ _ (h.dim.volume_chart c.chart)).symm

lemma associated_volume (x : X) (z : Fin n → X.Os x) :
    Associated (boundarySection D x * h.dim.volume x z) (h.volume x z) := by
  rw [h.volume_incl]
  exact (h.associated_sectionIncl x).mul_right _

variable {g : Y ⟶ Sp K} {E : Set Y}

lemma volume_pull (k : SNCN g E n) (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ)
    (y : Y) (z : Fin n → X.Os (p y)) :
    k.volume y (p.mapOs y ∘ z) = (mapOver w s).jacobian h.logCot k.logCot y *
      p.mapOs y (h.volume (p y) z) := by
  rw [volume, volume, ← (mapOver w s).volume_comp]
  exact congrArg (k.logCot.volume y) (funext fun i => (mapOver_dx w s y (z i)).symm)

lemma boundary_dvd (h : SNCN f D n) (k : SNCN g E n)
    (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ)
    (y : Y) (z : Fin n → X.Os (p y)) :
    p.mapOs y (boundarySection D (p y)) ∣
      boundarySection E y * k.dim.volume y (p.mapOs y ∘ z) := by
  refine dvd_trans ?_ (k.associated_volume _ _).symm.dvd
  rw [h.volume_pull k w s]
  exact dvd_mul_of_dvd_right (map_dvd _ (dvd_trans (dvd_mul_right _ _)
    (h.associated_volume _ _).dvd)) _

end SNCN

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Discrepancy
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Sp.pt_conj _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison section of log canonical lines

For a map p between smooth schemes of equal constant dimension over a
field, with normal crossings boundary D on target and E on source, such
that E contains the inverse image of D, we obtain a section s of

  logCanonical(E) / p* logCanonical(D),

uniquely specified by p*σD · s = σE · J(p), where σ denotes boundary section
and J(p) denotes Jacobian. Indeed p*σD is regular (nonzerodivisor) since E is
a divisor. For divisibility it suffices to see p*σD divides σE · vol(p*z)
for any tuple z from target; check this étale locally, reducing to the SNC
case done in Volume. In the case of exact inverse image, σE divides p*σD,
so s is invertible wherever p is étale.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {D : Set X} {E : Set Y}

lemma dvd_of_mapOs_dvd (p : Y ⟶ X) [Flat p] (y : Y) {a b : X.Os (p y)}
    (h : p.mapOs y a ∣ p.mapOs y b) : a ∣ b := by
  let := (p.mapOs y).toAlgebra
  have : Module.FaithfullyFlat (X.Os (p y)) (Y.Os y) := p.faithfullyFlat_mapOs y
  rw [← Ideal.mem_span_singleton,
    ← (Ideal.span {a}).comap_map_eq_self_of_faithfullyFlat (B := Y.Os y),
    Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  exact h

lemma boundarySection_comap (p : Y ⟶ X) [Smooth p] (hc : (boundaryIdeal D).IsCartier)
    (y : Y) :
    Associated (p.rawMap (boundarySection D) y) (boundarySection (p ⁻¹' D) y) := by
  have h := (cuts_boundary hc).comap p
  rw [← boundaryIdeal_comap] at h
  have hc' := isCartier_boundaryIdeal_comap p hc
  obtain ⟨u, _, e⟩ := h.exists_iso (cuts_boundary hc') hc'
  rw [← e, Pi.mul_apply]
  exact associated_mul_unit_right _ _ (Pi.isUnit_iff.mp u.isUnit y)

variable {K : Type} [Field K] {f : X ⟶ Sp K} {g : Y ⟶ Sp K} {n : ℕ}

namespace NCN

open CategoryTheory.Limits

lemma exists_split (h : NCN f D n) (k : NCN g E n) (p : Y ⟶ X) (y : Y) :
    ∃ (X' Y' : Scheme.{0}) (i : X' ⟶ X) (j : Y' ⟶ Y) (q : Y' ⟶ X'),
      Etale i ∧ Etale j ∧ j ≫ p = q ≫ i ∧ y ∈ Set.range j ∧
      SNCN (i ≫ f) (i ⁻¹' D) n ∧ SNCN (j ≫ g) (j ⁻¹' E) n := by
  obtain ⟨Y₁, b, _, ⟨y₁, rfl⟩, hy⟩ := k.nc y
  obtain ⟨X', i, _, ⟨x', e⟩, hx⟩ := h.nc ((b ≫ p) y₁)
  obtain ⟨y', _, rfl⟩ := Scheme.Pullback.exists_preimage_pullback x' y₁ e
  refine ⟨X', _, i, pullback.snd i (b ≫ p) ≫ b, pullback.fst i (b ≫ p), inferInstance,
    inferInstance, by rw [Category.assoc, pullback.condition], ⟨y', rfl⟩,
    ⟨hx, h.dim.precomp _⟩, ?_, k.dim.precomp _⟩
  rw [Category.assoc]
  exact hy.precomp (pullback.snd i (b ≫ p))

lemma volume_dvd (h : NCN f D n) (k : NCN g E n) (w : p ≫ f = g)
    (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) (z : Fin n → X.Raw) :
    p.rawMap (boundarySection D) y ∣ boundarySection E y *
      k.dim.volume y (fun a => p.rawMap (z a) y) := by
  obtain ⟨X', Y', i, j, q, _, _, e, ⟨u, rfl⟩, h', k'⟩ := h.exists_split k p y
  have w' : q ≫ i ≫ f = j ≫ g := by rw [← Category.assoc, ← e, Category.assoc, w]
  have s' : Set.MapsTo q (j ⁻¹' E)ᶜ (i ⁻¹' D)ᶜ := by
    intro v hv
    change (q ≫ i) v ∈ Dᶜ
    rw [← e]
    exact s (x := j v) hv
  have comm (t : X.Raw) : j.mapOs u (p.rawMap t (j u)) =
      q.mapOs u (i.rawMap t (q u)) := by
    have eq : (j ≫ p).rawMap t u = (q ≫ i).rawMap t u := by rw [e]
    rw [Scheme.Hom.comp_rawMap, Scheme.Hom.comp_rawMap] at eq
    exact eq
  apply dvd_of_mapOs_dvd j u
  rw [comm, map_mul]
  refine dvd_trans ((boundarySection_comap i h.nc.isCartier _).map _).dvd ?_
  refine dvd_trans (h'.boundary_dvd k' w' s' _ (fun a => i.rawMap (z a) (q u)))
    (mul_dvd_mul (boundarySection_comap j k.nc.isCartier u).symm.dvd ?_)
  refine dvd_trans ?_ (k.dim.volume_etale k'.dim rfl (j.etaleAt u) _).symm.dvd
  exact dvd_of_eq (congrArg (k'.dim.volume u) (funext fun a => (comm (z a)).symm))

variable (h : NCN f D n) (k : NCN g E n)

lemma jacobian_dvd (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) :
    p.rawMap (boundarySection D) y ∣ boundarySection E y * h.dim.jacobian k.dim w y := by
  obtain ⟨z, c⟩ := h.dim.exists_chart (p y)
  choose t _ e using fun a => X.exists_regAt (z a)
  obtain rfl : z = fun a => t a (p y) := (funext e).symm
  refine dvd_trans ?_ (associated_mul_unit_right _ _
    ((h.dim.volume_chart c).map (p.mapOs y))).symm.dvd
  rw [mul_assoc, ← h.dim.volume_pull k.dim w]
  exact h.volume_dvd k w s y t

open scoped nonZeroDivisors

include h k in
lemma regular_pull (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) :
    p.rawMap (boundarySection D) y ∈ (Y.Os y)⁰ := by
  have := k.dim.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian g
  have hc := (cuts_boundary h.nc.isCartier).comap p
  refine hc.regular (k.nc.isCartier.of_support_le ?_ (fun _ => ⟨_, hc.stalk _⟩)) y
  intro u hu
  rw [mem_support_comap, mem_support_boundaryIdeal h.nc.isClosed] at hu
  rw [mem_support_boundaryIdeal k.nc.isClosed]
  by_contra hn
  exact s hn hu

lemma exists_discrepancy (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) :
    ∃ t : Y.Raw, (logCanonical g E / p.lineMap (logCanonical f D)).Reg t ∧
      p.rawMap (boundarySection D) * t = boundarySection E * h.dim.jacobian k.dim w := by
  choose t e using h.jacobian_dvd k w s
  have eq : p.rawMap (boundarySection D) * t = boundarySection E * h.dim.jacobian k.dim w :=
    funext fun y => (e y).symm
  refine ⟨t, ((cuts_boundary h.nc.isCartier).comap p).reg.div (h.regular_pull k s) ?_, eq⟩
  rw [eq, logCanonical, logCanonical, map_mul, ← div_div, mul_div_cancel,
    mul_comm (canonical g), mul_div_assoc]
  exact (cuts_boundary k.nc.isCartier).reg.mul (h.dim.reg_jacobian k.dim w)

open Scheme.IdealSheafData

include h k in
lemma discrepancy (w : p ≫ f = g) (e : E = p ⁻¹' D) :
    ∃ t : Y.Raw,
      (logCanonical g E / p.lineMap (logCanonical f D)).Reg t ∧
      ∀ y, p.EtaleAt y → IsUnit (t y) := by
  subst E
  obtain ⟨t, ht, eq⟩ := h.exists_discrepancy k w (fun _ h => h)
  refine ⟨t, ht, fun y hp => ?_⟩
  have hle : (boundaryIdeal D).comap p ≤ boundaryIdeal (p ⁻¹' D) :=
    le_boundaryIdeal_iff.mpr fun y hy => (mem_support_comap _ _ _).mpr
      ((mem_support_boundaryIdeal h.nc.isClosed).mpr hy)
  have hc := cuts_boundary k.nc.isCartier
  obtain ⟨u, hu⟩ := (hc.dvd_iff ((cuts_boundary h.nc.isCartier).comap p) y).mpr (stalk_mono hle y)
  have e : u * t y = h.dim.jacobian k.dim w y :=
    (mul_cancel_left_mem_nonZeroDivisors (hc.regular k.nc.isCartier y)).mp (by
      rw [← mul_assoc, ← hu]
      exact congrFun eq y)
  exact (IsUnit.mul_iff.mp (e.symm ▸ h.dim.isUnit_jacobian k.dim w hp)).2

end NCN

lemma NC.discrepancy (p : Y ⟶ X) [Smooth f] [Smooth (p ≫ f)]
    (h : NC f D) (k : NC (p ≫ f) (p ⁻¹' D))
    (hf : ConstRdim f) (hg : ConstRdim (p ≫ f)) :
    ∃ t : Y.Raw,
      (logCanonical (p ≫ f) (p ⁻¹' D) / p.lineMap (logCanonical f D)).Reg t ∧
      ∀ y, p.EtaleAt y → IsUnit (t y) := by
  by_cases he : ∃ y, p.EtaleAt y
  · obtain ⟨y, hy⟩ := he
    obtain ⟨n, e⟩ := hf
    obtain ⟨m, d⟩ := hg
    have hn : SmoothN f n := ⟨inferInstance, e⟩
    obtain ⟨z, c⟩ := hn.exists_chart (p y)
    obtain rfl : m = n := (d y).symm.trans ((c.precomp hy).rdim.trans (by simp))
    exact NCN.discrepancy ⟨h, hn⟩ ⟨k, inferInstance, d⟩ rfl rfl
  · exact ⟨0, LineBundle.reg_zero _, fun y hp => (he ⟨y, hp⟩).elim⟩

theorem canonicalSpec : CanonicalSpec where
  canonical_baseChange := canonical_baseChange
  canonical_precomp p := canonical_precomp p
  canonical_comp := canonical_comp
  canonical_etale := canonical_etale
  discrepancy p := by
    intro f _ D h k
    have := k.smooth
    exact h.discrepancy p k.nc

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_LocalFormula
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dlog local generator formula -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k}
    {n : ℕ} {D : Set X} {x : X}

namespace SmoothN

open cotangent KaehlerDifferential

lemma volume_det (h : SmoothN π n) (x : X) :
    letI := (π.spOs x).toAlgebra
    ∃ (b : Module.Basis (Fin n) (X.Os x) Ω[X.Os x⁄k]) (c : X.Os x),
      IsUnit c ∧ ∀ z, h.volume x z = c * b.det (KaehlerDifferential.D k (X.Os x) ∘ z) := by
  let := (π.spOs x).toAlgebra
  have hh (a : k) : dx π x (π.spOs x a) = 0 := by
    have e := π.comp_spCoord (𝟙 _) a
    rw [Category.comp_id] at e
    rw [π.spOs_apply, e, π.rawMap_apply, dx_rel]
  obtain ⟨u, hu⟩ : ∃ u : Ω[X.Os x⁄k] →ₗ[X.Os x] cotangent π x,
      ∀ a, u (KaehlerDifferential.D k (X.Os x) a) = dx π x a :=
    Diff.exists_ofKaehler (B := X.Os x) (A := k) (E := (family π).diff.stalk x) hh
  obtain ⟨z, hz⟩ := h.exists_chart x
  have hc := (Sp.chart_iff.mp hz).2
  rw [π.pt_ptOs_sp, Sp.toRingHom_pt] at hc
  change (algebraMap k (X.Os x)).FormalChart z at hc
  let w := (h.cot.volume x).compLinearMap u
  have he (t) : w (KaehlerDifferential.D k (X.Os x) ∘ t) = h.volume x t :=
    congrArg (h.cot.volume x) (funext fun i => hu (t i))
  refine ⟨hc.basis, w hc.basis, ?_, ?_⟩
  · have : ⇑hc.basis = KaehlerDifferential.D k (X.Os x) ∘ z :=
      funext hc.basis_apply
    rw [this, he]
    exact h.volume_chart hz
  · intro t
    rw [← he]
    exact DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det hc.basis w) _

open Topology Filter LineBundle

lemma frame_log (h : SmoothN π n) (hc : (boundaryIdeal D).IsCartier) (z : Fin n → X.Raw)
    (hz : ∀ i, X.RegAt x (z i)) (c : IsLogChart π D x (fun i => z i x)) :
    ∃ u : X.Rawˣ, (logCanonical π D).RegAt x u.val ∧ ∀ᶠ y in 𝓝 x,
      (∏ i, z i y) * u.val y = h.volume y (fun i => z i y) * boundarySection D y := by
  let v : X.Raw := fun y => h.volume y (fun i => z i y)
  have hv : (canonical π).RegAt x v :=
    h.cot.regAt_volume fun i => regAt_dx π (hz i)
  obtain ⟨a, ha⟩ := (c.associated hc).symm
  obtain ⟨u, hu, e⟩ := exists_unit_frame (logCanonical π D)
    ((h.volume_chart c.chart).mul a.isUnit)
  have ht : X.RegAt x (∏ i, z i) := (X.regAtSubring x).prod_mem fun _ _ => hz _
  have htu : (logCanonical π D).RegAt x ((∏ i, z i) * u.val) :=
    ht.smul (M := (logCanonical π D).toMod) hu
  refine ⟨u, hu, ?_⟩
  have he : ((∏ i, z i) * u.val) x = (v * boundarySection D) x := by
    rw [Pi.mul_apply, Pi.mul_apply, e, Finset.prod_apply, ← ha, mul_left_comm]
  filter_upwards [Sheets.RegAt.eventuallyEq htu (hv.mul ((cuts_boundary hc).reg x)) he] with y hy
  rw [← Finset.prod_apply]
  exact hy

variable [IsIntegral X]

lemma genericVolume_det (h : SmoothN π n) :
    letI := π.spFn.toAlgebra
    ∃ (b : Module.Basis (Fin n) X.Fn Ω[X.Fn⁄k]) (c : X.Fn),
      IsUnit c ∧ ∀ z, h.genericVolume z =
        c * b.det (KaehlerDifferential.D k X.Fn ∘ z) :=
  h.volume_det (genericPoint X)

lemma frame_atGen (h : SmoothN π n) (hc : (boundaryIdeal D).IsCartier)
    {z : Fin n → X.Os x} (c : IsLogChart π D x z) :
    ∃ u : X.Rawˣ, (logCanonical π D).RegAt x u.val ∧
      (∏ i, X.toFn x (z i)) * X.atGen u.val =
        h.genericVolume (X.toFn x ∘ z) * X.atGen (boundarySection D) := by
  choose s hs e using fun i => X.exists_regAt (z i)
  obtain rfl : z = (fun i => s i x) := (funext e).symm
  obtain ⟨u, hu, he⟩ := h.frame_log hc s hs c
  refine ⟨u, hu, ?_⟩
  simp only [Function.comp_def, (hs _).toFn]
  have hg : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  exact (he.filter_mono hg).self_of_nhds

end SmoothN

theorem chartGeneratorThm : ChartGeneratorThm := by
  intro k _ X _ π D h
  let := π.spFn.toAlgebra
  have := h.smooth
  obtain ⟨n, e⟩ := constRdim π
  have hn : SmoothN π n := ⟨h.smooth, e⟩
  obtain ⟨b, c, hc, hb⟩ := hn.genericVolume_det
  have hd : X.atGen (boundarySection D) ≠ 0 :=
    nonZeroDivisors.ne_zero ((cuts_boundary h.isCartier).regular h.isCartier (genericPoint X))
  refine ⟨n, b, _, e, mul_ne_zero hd hc.ne_zero, ?_⟩
  intro x z hz
  obtain ⟨u, hu, he⟩ := hn.frame_atGen h.isCartier hz
  refine ⟨u, hu, ?_⟩
  rw [hb] at he
  rw [b.det.map_smul_univ, Finset.prod_inv_distrib, smul_eq_mul, mul_left_comm,
    eq_inv_mul_iff_mul_eq₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => hz.toFn_ne_zero i)),
    he, mul_comm _ (X.atGen _), ← mul_assoc]
  rfl

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_RationalReduction
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduction to rational targets

The rational log-Jacobian estimate yields the bounded-degree estimate through
an arithmetic limit and the slope inequality for tangent tensors.
-/

namespace OAI.NumberTheory.Vojta.Geometry

/-- From the Jacobian bound on rational targets to Theorem A (closed-point formulation). -/
theorem closedPointBound_of_integerJacobian_s843_oai
    (h : Jacobian.IntegerJacobianBound) : ClosedPointTruncatedBound :=
  have rational : Boundary.RationalLogJacobianBound := Boundary.rational h
  have tensor : TensorBound := tensorBound_s843 InvariantTheory.tensorPrinciple dlogIsometry
  have nf : ArithmeticJacobian.BoundedDegreeJacobianBound :=
    ArithmeticJacobian.boundedDegreeJacobianBound dlogIsometry (arithLimitTheorem rational) tensor
  ArithmeticJacobian.Bridge.closedPointBound_of_jacobian_s843 heightSpec countSpec
    canonicalSpec chartGeneratorThm nf

end OAI.NumberTheory.Vojta.Geometry
end

theorem solution : type_of% @OAI.NumberTheory.Vojta.Geometry.closedPointBound_of_integerJacobian_s843_oai := @OAI.NumberTheory.Vojta.Geometry.closedPointBound_of_integerJacobian_s843_oai
