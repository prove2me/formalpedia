-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:34:59.33413+00:00
-- url     : https://prove2.me/submissions/95cfd212-3fc1-4f09-b5c6-5afb0f68411d

import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UnitInterval
import Definitions.hex_a2.hex_a3.Def_OAIQ841OZ006
import Definitions.hex_80.hex_66.Def_OAIQ841OZ007
import Definitions.hex_88.hex_30.Def_OAIQ841OZ008

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

section

variable [CharZero K] [CharZero L] [Algebra.IsAlgebraic ℚ L]

lemma base_surjective : Function.Surjective (base (K := L)) :=
  fun p ↦ ⟨⟨p, Classical.ofNonempty⟩, rfl⟩

instance instNonempty : Nonempty (Emb L) := base_surjective.nonempty

end

/-! ## Domination -/

section

variable {ι : Type*} {f g : Emb K → ℝ}

lemma light.const_mul (hf : light f) (a : ℝ) : light (fun v ↦ a * f v) := by
  obtain ⟨F, hF, hb⟩ := hf
  refine ⟨_, hF.mul_left |a|, fun v ↦ ?_⟩
  rw [abs_mul]
  gcongr
  exact hb v

end

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

variable {f g : Emb K → ℝ}

/-! Linearity lemmas in lambda style -/

lemma mean_const_mul (c : ℝ) (f : Emb K → ℝ) :
    mean K (fun v ↦ c * f v) = c * mean K f := map_smul (mean K) c f

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_AlgHeight_Logs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local estimates and the product formula for embeddings

We use bounds of the form `v.abv x ≤ exp a` (rather than `log (v.abv x) ≤ a`,
to avoid problems at zero). This file gives elementary ways of combining
such bounds, and introduces local contributions to height.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

open Real
variable {K L ι : Type*} [Field K] [Field L] (v : Emb K)

/-! ## Local estimates -/

section

variable {x y : K} {a b : ℝ}

lemma abv_intCast_of_base (hv : v.base = none) (z : ℤ) : v.abv z = |(z : ℝ)| := by
  rcases v with ⟨_ | p, σ⟩
  · change ‖(σ z : ℂ)‖ = _
    rw [map_intCast]
    exact Complex.norm_intCast z
  · cases hv

end

/-! ## Product formula and integrality -/

/-! ## Local contributions -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_AlgHeight_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of algebraic numbers

* `{projectiveHeight,affineHeight,height}_map`: invariance under embeddings.
* `{projectiveHeight,affineHeight,height}_eq`: computation in any number field via
  Mathlib.
* `Emb.mean_logs`, `Emb.mean_logsAff`: mean local logs.
* `Emb.{projectiveHeight,affineHeight}_le`: height upper bounds via light
  majorants.
* `exists_nat_denom`, `Emb.abv_le`: denominator and (any-place) norm upper
  bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
variable {ι K L : Type*} [Field K] [Field L]

section

variable [CharZero K] {x : ι → K}

variable [CharZero L] {F : Type*} [FunLike F K L] [RingHomClass F K L]

lemma affineHeight_map (f : F) (x : ι → K) :
    affineHeight (fun i ↦ f (x i)) = affineHeight x := by
  unfold affineHeight
  rw [← projectiveHeight_map f]
  refine congrArg projectiveHeight (funext ?_)
  rintro (_ | i)
  · exact (map_one f).symm
  · rfl

lemma height_map (f : F) (a : K) : height (f a) = height a :=
  affineHeight_map f (fun _ : Unit ↦ a)

end

section

variable [NumberField K] {x : ι → K}

lemma projectiveHeight_eq (hx : (Set.range x).Finite) :
    projectiveHeight x = Height.logHeight x / Module.finrank ℚ K := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  exact (Place.normalized_logHeight_comp (algebraMap (jointField x) K)
    (finiteRange_jointRep hx)).symm

lemma affineHeight_eq (hx : (Set.range x).Finite) :
    affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 x) / Module.finrank ℚ K :=
  projectiveHeight_eq (finiteRange_option hx 1)

lemma height_eq (a : K) : height a = Height.logHeight₁ a / Module.finrank ℚ K := by
  let e : Option Unit ≃ Fin 2 :=
    ⟨fun o ↦ o.elim 1 (fun _ ↦ 0), ![some (), none], by rintro (_|_) <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  rw [height, affineHeight_eq Set.finite_range_const, Height.logHeight₁_eq_logHeight,
    ← Height.logHeight_comp_equiv e]
  exact congrArg (fun x : Option Unit → K ↦ Height.logHeight x / Module.finrank ℚ K)
    (funext (by rintro (_|_) <;> rfl))

end

/-! ## Mean logs -/

/-! ## Local bounds and denominators -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_AlgHeight_Int
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.affineHeight_zero _root_.OAI.NumberTheory.Transcendence.Arith.height_zero _root_.OAI.NumberTheory.Transcendence.Arith.projectiveHeight_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_AlgHeight_Operations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

section Powers

@[simp] lemma height_inv (a : K) : height a⁻¹ = height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_inv₀,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_inv]

end Powers

/-! ## Arithmetic -/

namespace Emb

namespace Budget

variable {f g : Emb K → ℝ} {a b : ℝ}

lemma mul (hf : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v ↦ b * f v) (b * a) :=
  ⟨hf.light.const_mul b, fun v ↦ mul_nonneg hb (hf.nonneg v),
    (mean_const_mul b f).trans_le (mul_le_mul_of_nonneg_left hf.cost hb)⟩

end Budget

end Emb

/-! ## Lower bounds -/

/-! ## Bounds via integrality -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Gauge_AbsoluteLaws
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauge system laws and heights over algebraic extensions
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct


variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {ι : Type*}

instance instLawsEmb : Laws (Emb K) where
  light_arch c := by simp only [arch_emb]; exact Emb.light_arch c
  light_log := Emb.light_log
  light_of_le hg := Emb.light.mono hg
  light_add hf hg := Emb.light.add hf hg
  light_mul c _ hf := Emb.light.const_mul hf c
  mean_arch c := by simp only [arch_emb]; exact Emb.mean_arch c
  product_formula := Emb.product_formula
  mean_mono hf hg := Emb.mean_mono hf hg
  mean_add _ _ := Emb.mean_add ..
  mean_mul _ _ _ := Emb.mean_const_mul ..

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.frameCost_self _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

lemma arch_const_mul (v : P) (a b : ℝ) : arch v (a * b) = a * arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]

lemma arch_nonneg (v : P) {a : ℝ} (h : 0 ≤ a) : 0 ≤ arch v a :=
  (arch_zero _).symm.trans_le (arch_mono v h)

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

lemma light_squeeze {h : P → ℝ} (hf : Light f) (hg : Light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : Light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  rw [abs_of_nonneg (by positivity : 0 ≤ |f v| + |g v|), abs_le]
  exact ⟨le_trans (by linear_combination abs_nonneg (g v) + neg_le_abs (f v)) (hl v),
    (hr v).trans (by linear_combination abs_nonneg (f v) + le_abs_self (g v))⟩

lemma mean_zero : mean (fun _ : P => 0) = 0 := by simpa using (mean_arch (P := P) 0)

lemma mean_nonneg (hf : Light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean f :=
  mean_zero.symm.trans_le (mean_mono light_zero hf h)

lemma mean_neg (hf : Light f) : mean (fun v => -f v) = -mean f := by
  simpa using mean_mul (-1) hf

end

theorem Light.hasMean {f : P → ℝ} (hf : Light f) : HasMean f (mean f) := ⟨hf, rfl⟩

section

variable [Laws P] {f g : P → ℝ} {a b : ℝ}

theorem HasMean.le (hf : HasMean f a) (hg : HasMean g b)
    (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact mean_mono hf.light hg.light h

theorem hasMean_arch (c : ℝ) : HasMean (fun v : P => arch v c) c :=
  ⟨light_arch c, mean_arch c⟩

theorem hasMean_log (x : K) : HasMean (fun v : P => log (abv v x)) 0 :=
  ⟨light_log _, product_formula _⟩

theorem hasMean_zero : HasMean (fun _ : P => 0) 0 := ⟨light_zero, mean_zero⟩

theorem HasMean.neg (hf : HasMean f a) : HasMean (fun v => -f v) (-a) :=
  ⟨hf.light.neg, by rw [mean_neg hf.light, hf.eq]⟩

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

lemma light_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) : Light (fun v => ∑ i ∈ s, f i v) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).light

lemma exists_light_bound [Finite ι] {f : ι → P → ℝ}
    (h : ∀ i, Light (f i)) :
    ∃ g, Light g ∧ (∀ v, 0 ≤ g v) ∧ ∀ v i, f i v ≤ g v := by
  cases nonempty_fintype ι
  refine ⟨_, light_sum (s := Finset.univ) (fun i _ => (h i).abs),
    fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v i => ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j v|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

end

/-! ## Local seminorms -/

theorem isSeminorm_abv (v : P) : IsSeminorm v (abv v) where
  nonneg := (abv v).nonneg
  add_le := (abv v).add_le
  smul := map_mul (abv v)
  nonarch := System.nonarch v

variable {v : P}

namespace IsSeminorm

variable {g : V → ℝ} (hg : IsSeminorm v g)
include hg

theorem map_zero : g 0 = 0 := by simpa using hg.smul 0 0

theorem map_neg (x : V) : g (-x) = g x := by simpa using hg.smul (-1) x

theorem comp (f : W →ₗ[K] V) : IsSeminorm v (fun x => g (f x)) where
  nonneg _ := hg.nonneg _
  add_le x y := by rw [map_add]; exact hg.add_le ..
  smul a x := by rw [map_smul, hg.smul]
  nonarch hv x y := by simp only [map_add]; exact hg.nonarch hv _ _

theorem scale {c : ℝ} (hc : 0 ≤ c) : IsSeminorm v (fun x => c * g x) where
  nonneg x := mul_nonneg hc (hg.nonneg x)
  add_le x y := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hg.add_le ..) hc
  smul a x := by rw [hg.smul, mul_left_comm]
  nonarch hv x y := by
    beta_reduce
    rw [← mul_max_of_nonneg _ _ hc]
    exact mul_le_mul_of_nonneg_left (hg.nonarch hv _ _) hc

theorem sum_le (s : Finset ι) (f : ι → V) :
    g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hg.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.add_le ..).trans (add_le_add le_rfl ih)

theorem sum_bound_nonarch (hv : ¬IsArch v) {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) : g (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hg.map_zero] using hC
  exact ((hg.nonarch hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

theorem sum_bound {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) :
    g (∑ i ∈ s, f i) ≤ exp (arch v (log s.card)) * C := by
  by_cases hv : IsArch v
  · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [arch_eq hv, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
  · simpa only [arch_eq_zero hv, exp_zero, one_mul] using hg.sum_bound_nonarch hv hC h

theorem sum_bound' [Fintype ι] {f : ι → V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, g (f i) ≤ C) :
    g (∑ i, f i) ≤ exp (arch v (log (Fintype.card ι))) * C :=
  hg.sum_bound hC (fun i _ => h i)

end IsSeminorm

theorem isSeminorm_iSup {g : ι → V → ℝ} (hg : ∀ i, IsSeminorm v (g i))
    (hb : ∀ x, BddAbove (Set.range (fun i => g i x))) :
    IsSeminorm v (fun x => ⨆ i, g i x) := by
  have h0 (x : V) : 0 ≤ ⨆ i, g i x := iSup_nonneg fun i => (hg i).nonneg x
  refine ⟨h0, fun x y => Real.iSup_le ?_ (add_nonneg (h0 _) (h0 _)),
    fun a x => ?_, fun hv x y => Real.iSup_le ?_ ((h0 _).trans (le_max_left ..))⟩
  · exact fun i => ((hg i).add_le x y).trans (add_le_add (le_ciSup (hb x) i) (le_ciSup (hb y) i))
  · rw [mul_iSup_of_nonneg ((abv v).nonneg _)]
    exact iSup_congr (fun i => (hg i).smul a x)
  · exact fun i => ((hg i).nonarch hv x y).trans (max_le_max (le_ciSup (hb x) i) (le_ciSup (hb y) i))

/-! ## Local gauges -/

namespace IsGauge

variable {g : V → ℝ} (hg : IsGauge v g)
include hg

theorem zero_iff (x : V) : g x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact hg.map_zero⟩
  by_contra hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨C, hc⟩ := hg.bound f
  specialize hc x
  norm_num [h, hf] at hc

theorem pos {x : V} (hx : x ≠ 0) : 0 < g x :=
  (hg.nonneg _).lt_of_ne' ((hg.zero_iff _).not.mpr hx)

theorem bound_exp (f : V →ₗ[K] K) : ∃ c : ℝ, ∀ x, abv v (f x) ≤ exp c * g x := by
  obtain ⟨C, h⟩ := hg.bound f
  exact ⟨log C, fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_exp_log _) (hg.nonneg _))⟩

theorem bound_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ c : ℝ, ∀ x i, abv v (f i x) ≤ exp c * g x := by
  choose c h using fun i => hg.bound_exp (f i)
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, fun x i => (h i x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| hd <| Set.mem_range_self i) (hg.nonneg _))⟩

theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    IsGauge v (fun x => g (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨hg.toIsSeminorm.comp _, fun l => ?_⟩
  obtain ⟨C, h⟩ := hg.bound (l.comp r)
  refine ⟨C, fun x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h (f x)

end IsGauge

/-! ## Global gauges -/

namespace Good

variable {g : P → V → ℝ} (hg : Good g)
include hg

theorem isGauge (v) : IsGauge v (g v) := by
  refine ⟨hg.seminorm v, fun f => ?_⟩
  obtain ⟨E, -, h⟩ := hg.lower f
  exact ⟨_, h v⟩

theorem nonneg (v) (x) : 0 ≤ g v x := (hg.seminorm v).nonneg x

theorem pos (v) {x} (hx : x ≠ 0) : 0 < g v x := (hg.isGauge v).pos hx

theorem map_zero (v) : g v 0 = 0 := (hg.seminorm v).map_zero

theorem smul (v) (a : K) (x) : g v (a • x) = abv v a * g v x :=
  (hg.seminorm v).smul ..

theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    Good (fun v x => g v (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨fun v => (hg.seminorm v).comp _, fun _ => hg.upper _, fun l => ?_⟩
  obtain ⟨E, hE, h⟩ := hg.lower (l.comp r)
  refine ⟨E, hE, fun v x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h v (f x)

theorem submodule (S : Submodule K V) : Good (fun v (x : S) => g v x) :=
  hg.comp S.subtype_injective

variable [Laws P]

theorem upper_finite [Finite ι] (x : ι → V) :
    ∃ E, Light E ∧ ∀ v i, g v (x i) ≤ exp (E v) := by
  choose E hE h using fun i => hg.upper (x i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v i => (h i v).trans (exp_le_exp.mpr <| h' v i)⟩

theorem lower_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x i, abv v (f i x) ≤ exp (E v) * g v x := by
  choose E hE h using fun i => hg.lower (f i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v x i => (h i v x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| h' v i) (hg.nonneg ..))⟩

theorem of_compare {h : P → V → ℝ} (hs : ∀ v, IsSeminorm v (h v))
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v x, g v x ≤ exp (E v) * h v x)
    (hf : ∀ v x, h v x ≤ exp (F v) * g v x) : Good h := by
  refine ⟨hs, fun x => ?_, fun f => ?_⟩
  · obtain ⟨A, hA, ha⟩ := hg.upper x
    refine ⟨_, hF.add hA, fun v => (hf _ _).trans ?_⟩
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (ha _) (exp_pos _).le
  · obtain ⟨A, hA, ha⟩ := hg.lower f
    refine ⟨_, hA.add hE, fun v x => (ha _ _).trans ?_⟩
    rw [exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (he _ _) (exp_pos _).le

theorem light_log (x : V) : Light fun v => log (g v x) := by
  by_cases hx : x = 0
  · simpa only [hx, hg.map_zero, log_zero] using (light_zero (P := P))
  obtain ⟨A, hA, ha⟩ := hg.upper x
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨B, hB, hb⟩ := hg.lower f
  refine light_squeeze hB.neg hA (fun v => ?_) (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (ha v))
  rw [← exp_le_exp, exp_log (hg.pos v hx), exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _), mul_comm]
  simpa [hf] using hb v x

theorem hasMean_height (x : V) : HasMean (fun v => log (g v x)) (height g x) :=
  (hg.light_log _).hasMean

theorem height_smul {a : K} (ha : a ≠ 0) (x : V) :
    height g (a • x) = height g x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  have e v : log (g v (a • x)) = log (abv v a) + log (g v x) := by
    rw [hg.smul, log_mul (by simpa) (hg.pos v hx).ne']
  unfold height
  simp_rw [e]
  exact (((hasMean_log _).add (hg.hasMean_height _)).eq).trans (zero_add _)

theorem neg_le_height {x : V} {a : K} (ha : a ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, abv v a ≤ exp (E v) * g v x) :
    - mean E ≤ height g x := by
  rw [neg_le_iff_add_nonneg']
  refine (hasMean_log a).le (hE.hasMean.add (hg.hasMean_height _)) (fun v => ?_)
  exact (log_le_iff_le_exp ((abv v).pos ha)).mpr ((h v).trans (by
    rw [exp_add]; exact mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le))

end Good

/-! ## Sup and test gauges -/

theorem isGauge_abv (v : P) : IsGauge v (abv v) where
  toIsSeminorm := isSeminorm_abv v
  bound f := by
    refine ⟨abv v (f 1), fun x => ?_⟩
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

theorem good_abv [Laws P] : Good (fun v : P => abv v) where
  seminorm := isSeminorm_abv
  upper x := ⟨_, light_log x, fun _ => le_exp_log _⟩
  lower f := by
    refine ⟨_, light_log (f 1), fun v x => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp_log _) ((abv v).nonneg _))
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

omit [AddCommGroup V] [Module K V] in
theorem copies_le {g : V → ℝ} {x : ι → V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, g (x i) ≤ c) : copies g x ≤ c := Real.iSup_le h hc

omit [AddCommGroup V] [Module K V] in
theorem le_copies [Finite ι] (g : V → ℝ) (x : ι → V) (i : ι) :
    g (x i) ≤ copies g x := le_ciSup (Set.finite_range (fun i => g (x i))).bddAbove i

theorem IsSeminorm.copies [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g) :
    IsSeminorm v (copies (ι := ι) g) :=
  isSeminorm_iSup (fun i => hg.comp (LinearMap.proj (φ := fun _ => V) i))
    (fun _ => (Set.finite_range _).bddAbove)

theorem IsSeminorm.copies_single [Finite ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) (i : ι) (x : V) : Gauge.copies g (Pi.single i x) = g x := by
  apply le_antisymm
  · refine copies_le (hg.nonneg _) fun j => ?_
    by_cases h : j = i
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, hg.map_zero]; exact hg.nonneg _
  · simpa using le_copies g (Pi.single i x) i

theorem IsSeminorm.bound_on_copies [Fintype ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) {h : W → ℝ} (hh : IsSeminorm v h)
    (f : (ι → V) →ₗ[K] W) {c : ℝ}
    (hf : ∀ y i, h (f (Pi.single i y)) ≤ exp c * g y) (x) :
    h (f x) ≤ exp (arch v (log (Fintype.card ι)) + c) * Gauge.copies g x := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  rw [exp_add, mul_assoc]
  exact hh.sum_bound' (mul_nonneg (exp_pos _).le (hg.copies.nonneg _))
    (fun i => (hf _ i).trans <| mul_le_mul_of_nonneg_left (le_copies g x i) (exp_pos _).le)

theorem IsGauge.copies [Finite ι] {g : V → ℝ} (hg : IsGauge v g) :
    IsGauge v (copies (ι := ι) g) := by
  refine ⟨hg.toIsSeminorm.copies, fun f => ?_⟩
  cases nonempty_fintype ι
  obtain ⟨c, hc⟩ := hg.bound_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
  exact ⟨_, hg.bound_on_copies (isSeminorm_abv _) f (c := c) hc⟩

theorem Good.copies [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => copies (ι := ι) (g v)) := by
  refine ⟨fun v => (hg.seminorm v).copies, fun x => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.upper_finite x
    exact ⟨E, hE, fun v => copies_le (exp_pos _).le (h v)⟩
  · cases nonempty_fintype ι
    obtain ⟨E, hE, h⟩ := hg.lower_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
    exact ⟨_, (light_arch _).add hE,
      fun v => (hg.seminorm v).bound_on_copies (isSeminorm_abv _) f (c := E v) (h v)⟩

theorem sup_nonneg (v : P) (x : ι → K) : 0 ≤ sup v x :=
  iSup_nonneg (fun _ => (abv v).nonneg _)

theorem sup_le {x : ι → K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, abv v (x i) ≤ c) :
    sup v x ≤ c := Real.iSup_le h hc

theorem le_sup [Finite ι] (v : P) (x : ι → K) (i : ι) :
    abv v (x i) ≤ sup v x := le_copies _ _ _

theorem isGauge_sup [Finite ι] (v : P) : IsGauge v (sup (ι := ι) v) :=
  (isGauge_abv v).copies

theorem good_sup [Laws P] [Finite ι] : Good (sup (P := P) (ι := ι)) :=
  good_abv.copies

@[simp]
theorem sup_single [Finite ι] [DecidableEq ι] (v : P) (i : ι) (x : K) :
    sup v (Pi.single i x) = abv v x :=
  (isSeminorm_abv v).copies_single i x

theorem le_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) (x : V) (i : ι) :
    abv v (f x i) ≤ test v f x := le_sup v (f x) i

theorem test_le {f : V →ₗ[K] (ι → K)} {x : V} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, abv v (f x i) ≤ c) : test v f x ≤ c :=
  sup_le hc h

theorem isSeminorm_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) :
    IsSeminorm v (test v f) :=
  (isGauge_sup v).toIsSeminorm.comp f

theorem good_test [Laws P] [Finite ι] {f : V →ₗ[K] (ι → K)}
    (hf : Function.Injective f) : Good (fun v : P => test v f) :=
  good_sup.comp hf

/-! ## Estimates via a basis -/

theorem good_repr [Laws P] [Finite ι] (b : Basis ι K V) :
    Good (fun v : P => fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (good_sup (P := P)).comp (f := b.equivFun.toLinearMap) b.equivFun.injective

@[simp]
theorem sup_repr_self [Finite ι] (v : P) (b : Basis ι K V) (i) :
    sup v (b.repr (b i)) = 1 := by simp [Finsupp.single_eq_pi_single]

theorem IsSeminorm.le_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {x : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, abv v (b.repr x i) * g (b i) ≤ C) :
    g x ≤ exp (arch v (log (finrank K V))) * C := by
  cases nonempty_fintype ι
  rw [← b.sum_repr x, Module.finrank_eq_card_basis b]
  exact hg.sum_bound' hC (fun i => by rw [hg.smul]; exact h i)

theorem IsSeminorm.le_repr [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {c : ℝ} (h : ∀ i, g (b i) ≤ exp c) (x : V) :
    g x ≤ exp (arch v (log (finrank K V)) + c) * sup v (b.repr x) := by
  rw [exp_add, mul_assoc, mul_comm (exp c)]
  exact hg.le_of_basis b (mul_nonneg (sup_nonneg ..) (exp_pos _).le)
    (fun i => mul_le_mul (le_sup v _ i) (h i) (hg.nonneg _) (sup_nonneg ..))

theorem good_of_basis [Laws P] [Finite ι] {g : P → V → ℝ}
    (hg : ∀ v, IsSeminorm v (g v)) (b : Basis ι K V)
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v i, g v (b i) ≤ exp (E v))
    (hf : ∀ v x i, abv v (b.repr x i) ≤ exp (F v) * g v x) : Good g :=
  (good_repr b).of_compare hg hF ((light_arch _).add hE)
    (fun v x => sup_le (mul_nonneg (exp_pos _).le ((hg v).nonneg _)) (hf v x))
    (fun v x => (hg v).le_repr b (he v) x)

theorem IsGauge.lower_basis [Finite ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    ∃ c : ℝ, ∀ x i, abv v (b.repr x i) ≤ exp c * g x :=
  hg.bound_finite b.coord

theorem Good.lower_basis [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) (b : Basis ι K V) :
    ∃ E, Light E ∧ ∀ v x i, abv v (b.repr x i) ≤ exp (E v) * g v x :=
  hg.lower_finite b.coord

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Gauge_Det
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local and global determinant cost

* tests (bounds for the determinant of linear forms),
* change of basis and reindexing,
* height bounds and monotonicity,
* pivoting; existence of near-Auerbach bases.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ : Type*} {v : P}

/-! ## Evaluation matrices and determinant bounds -/

theorem evalMatrix_coord (b : Basis ι K V) (x : κ → V) :
    evalMatrix b.coord x = b.toMatrix x := rfl

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem evalMatrix_coord_self (b : Basis ι K V) :
    evalMatrix b.coord b = 1 := by simp [evalMatrix_coord]

section

variable {L : Type*} [Field L] [Algebra K L]

omit [DecidableEq ι] in
theorem evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : κ → V) :
    evalMatrix f b * (b.toMatrix x).map (algebraMap K L) = evalMatrix f x := by
  ext i j
  simp only [Matrix.mul_apply, evalMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply]
  simp_rw [mul_comm (f i _), ← Algebra.smul_def, ← map_smul, ← map_sum, Basis.sum_repr]

theorem det_evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : ι → V) :
    (evalMatrix f b).det * algebraMap K L (b.det x) = (evalMatrix f x).det := by
  rw [← evalMatrix_mul b f x, Matrix.det_mul, Basis.det_apply, RingHom.map_det]
  rfl

private theorem log_factorial_le (n : ℕ) : log n.factorial ≤ n * log n := by
  rw [log_le_iff_le_exp (by exact_mod_cast n.factorial_pos), exp_nat_mul]
  exact le_trans (by exact_mod_cast n.factorial_le_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n)
    (pow_le_pow_left₀ (by positivity) (le_exp_log _) _)

variable {α : AbsoluteValue L ℝ}

theorem abv_algebraMap (hα : IsSeminorm v α) (x : K) : α (algebraMap K L x) = abv v x := by
  simpa [Algebra.smul_def] using hα.smul x 1

theorem abv_det_le (hα : IsSeminorm v α) (M : Matrix ι ι L) (r c : ι → ℝ)
    (h : ∀ i j, α (M i j) ≤ exp (r i + c j)) :
    α M.det ≤ exp ((∑ i, r i) + (∑ j, c j) +
      Fintype.card ι * arch v (log (Fintype.card ι))) := by
  rw [Matrix.det_apply]
  refine (hα.sum_bound' (C := exp ((∑ i, r i) + (∑ j, c j)))
    (exp_pos _).le (fun σ => ?_)).trans ?_
  · rw [α.map_units_int_smul, map_prod]
    refine (Finset.prod_le_prod (fun _ _ => α.nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [← exp_sum, Finset.sum_add_distrib, Equiv.sum_comp σ]
  · rw [← exp_add, exp_le_exp, Fintype.card_perm, add_comm, ← arch_const_mul]
    exact add_le_add le_rfl (arch_mono _ (log_factorial_le _))

end

/-! ## Local lower bound -/

theorem le_logDet {g : V → ℝ} {b : Basis ι K V} {c : ℝ}
    (h : ∀ a, c ≤ frameCost v g b a) : c ≤ logDet v g b :=
  have : Nonempty (Basis ι K V) := ⟨b⟩
  le_ciInf h

theorem exists_frame (v : P) (g : V → ℝ) (b : Basis ι K V) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, frameCost v g b a ≤ logDet v g b + ε := by
  by_contra! h
  exact (le_logDet fun a => (h a).le).not_gt (lt_add_of_pos_right _ hε)

theorem det_pos (v : P) (b a : Basis ι K V) : 0 < abv v (b.det a) :=
  (abv v).pos (b.isUnit_det a).ne_zero

section

variable {L : Type*} [Field L] [Algebra K L] {α : AbsoluteValue L ℝ} {g : V → ℝ}

theorem tests_le_frameCost (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) (a : Basis ι K V) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  have h (i j) : α (evalMatrix f a i j) ≤ exp (-w i + log (g (a j))) := by
    rw [exp_add]
    exact (hf _ i).trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
  have H := abv_det_le hα (evalMatrix f a) (fun i => -w i) (fun j => log (g (a j))) h
  have hp := α.pos hd
  have hp' := det_pos v b a
  rw [Finset.sum_neg_distrib, ← Module.finrank_eq_card_basis b,
    ← det_evalMatrix_mul b f a, map_mul, abv_algebraMap hα,
    ← log_le_iff_le_exp (mul_pos hp hp'), log_mul hp.ne' hp'.ne'] at H
  unfold frameCost
  linear_combination H

end

section

variable {g : V → ℝ}

theorem le_frameCost_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) (a) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  simpa [evalMatrix_coord_self] using tests_le_frameCost
    (g := g) (isSeminorm_abv v) b.coord w h b (by simp [evalMatrix_coord_self]) a

theorem le_logDet_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (le_frameCost_of_repr b w h)

theorem le_logDet_of_repr_const (b : Basis ι K V) (c : ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) :
    - (finrank K V * (c + arch v (log (finrank K V)))) ≤ logDet v g b := by
  have H := le_logDet_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  rw [Finset.sum_const, Finset.card_univ, ← Module.finrank_eq_card_basis b, nsmul_eq_mul] at H
  linear_combination H

namespace IsGauge

variable (hg : IsGauge v g)
include hg

theorem bddBelow (b : Basis ι K V) : BddBelow (Set.range (frameCost v g b)) := by
  obtain ⟨c, hc⟩ := hg.lower_basis b
  have h := le_frameCost_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  exact ⟨_, Set.forall_mem_range.mpr h⟩

theorem logDet_le_frameCost (b a : Basis ι K V) :
    logDet v g b ≤ frameCost v g b a :=
  ciInf_le (hg.bddBelow b) a

theorem logDet_le_sum (b : Basis ι K V) : logDet v g b ≤ ∑ i, log (g (b i)) := by
  rw [← frameCost_self v]
  exact hg.logDet_le_frameCost ..

theorem logDet_le_of_basis (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ i, g (b i) ≤ exp (w i)) : logDet v g b ≤ ∑ i, w i :=
  (hg.logDet_le_sum b).trans <| Finset.sum_le_sum
    fun i _ => (log_le_iff_le_exp (hg.pos (b.ne_zero i))).mpr (h _)

theorem logDet_le_zero (b : Basis ι K V) (h : ∀ i, g (b i) ≤ 1) : logDet v g b ≤ 0 := by
  simpa using hg.logDet_le_of_basis b (fun _ => 0) (by simpa)

end IsGauge

end

/-! ## Change of basis -/

section

variable (v : P) (g : V → ℝ) (h : W → ℝ)

theorem frameCost_change (b b' a : Basis ι K V) :
    frameCost v g b' a = frameCost v g b a + log (abv v (b.det b')) := by
  unfold frameCost
  rw [← Basis.det_mul_det b b' a, map_mul,
    log_mul (det_pos ..).ne' (det_pos ..).ne']
  ring

variable [Fintype κ] [DecidableEq κ]

theorem frameCost_reindex (e : ι ≃ κ) (b a : Basis ι K V) :
    frameCost v g (b.reindex e) (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.det_reindex, show a.reindex e ∘ e = ⇑a from funext (by simp)]
  rw [← Equiv.sum_comp e]
  simp

theorem logDet_reindex (e : ι ≃ κ) (b : Basis ι K V) :
    logDet v g (b.reindex e) = logDet v g b := by
  have hs : Function.Surjective (fun a : Basis ι K V => a.reindex e) :=
    fun a => ⟨a.reindex e.symm, by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_reindex v g e b)

end

theorem IsGauge.logDet_change {g : V → ℝ} (hg : IsGauge v g) (b b' : Basis ι K V) :
    logDet v g b' = logDet v g b + log (abv v (b.det b')) := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    exact le_logDet (fun a => sub_le_iff_le_add.mpr
      ((hg.logDet_le_frameCost b' a).trans_eq (frameCost_change v g b b' a)))
  exact le_logDet (fun a => (add_le_add_left (hg.logDet_le_frameCost b a) _).trans_eq
    (frameCost_change v g b b' a).symm)

/-! ## Monotonicity -/

section

variable {g h : V → ℝ}

lemma log_le_of_le_exp_mul {x y c : ℝ} (hx : 0 < x) (h : x ≤ exp c * y) :
    log x ≤ log y + c := by
  rw [log_le_iff_le_exp hx, add_comm, exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)

namespace IsGauge

variable (hg : IsGauge v g)
include hg

theorem logDet_le_add (c : ℝ) (hle : ∀ x, g x ≤ exp c * h x) (b : Basis ι K V) :
    logDet v g b ≤ logDet v h b + finrank K V * c := by
  rw [← sub_le_iff_le_add]
  refine le_logDet fun a => sub_le_iff_le_add.mpr ((hg.logDet_le_frameCost b a).trans ?_)
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    log_le_of_le_exp_mul (hg.pos (a.ne_zero i)) (hle _))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hf
  unfold frameCost
  rw [Module.finrank_eq_card_basis a]
  linear_combination hf

end IsGauge

end

/-! ## Global cost -/

namespace Good

variable [Laws P] {g h : P → V → ℝ} (hg : Good g)
include hg

theorem light_logDet (b : Basis ι K V) : Light fun v => logDet v (g v) b := by
  obtain ⟨E, hE, he⟩ := hg.lower_basis b
  refine light_squeeze ((hE.add (light_arch _)).const_mul _).neg
    (light_sum (s := Finset.univ) (fun i _ => hg.light_log (b i)))
    (fun v => le_logDet_of_repr_const b (E v) (he v)) ?_
  exact fun v => (hg.isGauge v).logDet_le_sum b

theorem cost_eq (b : Basis ι K V) : cost g = mean (fun v => logDet v (g v) b) := by
  have : FiniteDimensional K V := b.equivFun.symm.finiteDimensional
  rw [cost, dite_eq_left this]
  let a := Module.finBasis K V
  let b' := b.reindex (b.indexEquiv a)
  have e v : logDet v (g v) b = logDet v (g v) a + log (abv v (a.det b')) :=
    (logDet_reindex ..).symm.trans ((hg.isGauge v).logDet_change a b')
  simp_rw [e]
  rw [mean_add (hg.light_logDet a) (Laws.light_log _), product_formula, add_zero]

theorem hasMean_logDet (b : Basis ι K V) :
    HasMean (fun v => logDet v (g v) b) (cost g) :=
  ⟨hg.light_logDet b, (hg.cost_eq b).symm⟩

variable [FiniteDimensional K V]

theorem cost_le_add (hh : Good h) {E : P → ℝ} (hE : Light E)
    (hle : ∀ v x, g v x ≤ exp (E v) * h v x) : cost g ≤ cost h + finrank K V * mean E :=
  (hg.hasMean_logDet (Module.finBasis K V)).le
    ((hh.hasMean_logDet (Module.finBasis K V)).add (hE.hasMean.const_mul _))
    (fun v => (hg.isGauge v).logDet_le_add _ (hle v) _)

end Good

/-! ## Zero and rank one -/

theorem logDet_subsingleton [Subsingleton V] (v : P) (g : V → ℝ) (b : Basis ι K V) :
    logDet v g b = 0 := by
  have : IsEmpty ι := ⟨fun i => b.ne_zero i (Subsingleton.elim ..)⟩
  have : Nonempty (Basis ι K V) := ⟨b⟩
  simp [logDet, frameCost]

theorem cost_subsingleton [Laws P] [Subsingleton V] (g : P → V → ℝ) : cost g = 0 := by
  simp [cost, logDet_subsingleton, mean_zero]

theorem IsGauge.logDet_line [Unique ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    logDet v g b = log (g (b default)) := by
  have : Nonempty (Basis ι K V) := ⟨b⟩
  refine (iInf_congr (fun a => ?_)).trans ciInf_const
  have he := b.sum_repr (a default)
  have he' : (b.det a) • b default = a default := by
    rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    rwa [Fintype.sum_unique] at he
  unfold frameCost
  rw [Fintype.sum_unique, ← he', hg.smul, log_mul (det_pos ..).ne' (hg.pos (b.ne_zero _)).ne']
  ring

theorem Good.cost_line [Laws P] {g : P → V → ℝ} (hg : Good g) (hr : finrank K V = 1)
    {x : V} (hx : x ≠ 0) : cost g = height g x := by
  have : FiniteDimensional K V := .of_finrank_pos (by rw [hr]; decide)
  let b := Module.finBasisOfFinrankEq K V hr
  have h := b.sum_repr x
  rw [Fintype.sum_unique] at h
  have hne : b.repr x default ≠ 0 := by
    intro hn
    rw [hn, zero_smul] at h
    exact hx h.symm
  conv_rhs => rw [← h]
  rw [hg.height_smul hne, hg.cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_line b]
  rfl

/-! ## The standard sup gauge -/

theorem logDet_sup_le_zero (v : P) :
    logDet v (sup v) (Pi.basisFun K ι) ≤ 0 :=
  (isGauge_sup v).logDet_le_zero _ (fun _ => by simp)

theorem le_logDet_sup (v : P) :
    - (Fintype.card ι * arch v (log (Fintype.card ι))) ≤
      logDet v (sup v) (Pi.basisFun K ι) := by
  have h (x : ι → K) (i) :
      abv v ((Pi.basisFun K ι).repr x i) ≤ exp 0 * sup v x := by
    rw [Pi.basisFun_repr, exp_zero, one_mul]
    exact le_sup ..
  simpa only [Module.finrank_pi, zero_add] using le_logDet_of_repr_const _ 0 h

omit [Fintype ι] [DecidableEq ι] in
theorem cost_sup_le_zero [Finite ι] [Laws P] :
    cost (sup (P := P) (ι := ι)) ≤ 0 := by
  cases nonempty_fintype ι
  exact (good_sup.hasMean_logDet _).le hasMean_zero logDet_sup_le_zero

omit [DecidableEq ι] in
theorem le_cost_sup [Laws P] :
    - (Fintype.card ι * log (Fintype.card ι)) ≤ cost (sup (P := P) (ι := ι)) :=
  ((hasMean_arch _).const_mul _).neg.le (good_sup.hasMean_logDet _) le_logDet_sup

/-! ## Pivoting -/

open Function (update)

theorem det_update (a : Basis ι K V) (i) (x) :
    a.det (update (⇑a) i x) = a.repr x i := by
  rw [Basis.det_apply, Basis.toMatrix_update, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]

theorem exists_basis_det (b : Basis ι K V) {x : ι → V} (h : b.det x ≠ 0) :
    ∃ a : Basis ι K V, ⇑a = x :=
  let h' := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
  ⟨_, Basis.coe_mk h'.1 h'.2.ge⟩

theorem frameCost_perm (v : P) (g : V → ℝ) (b a : Basis ι K V) (e : ι ≃ ι) :
    frameCost v g b (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.coe_reindex, AlternatingMap.map_perm _ _ e.symm,
    AbsoluteValue.map_units_int_smul]
  exact congrArg (· - _) (e.symm.sum_comp (fun i => log (g (a i))))

theorem frame_update (v : P) (g : V → ℝ) (b a : Basis ι K V)
    {i} {x} (h : a.repr x i ≠ 0) :
    ∃ a' : Basis ι K V, ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' = frameCost v g b a +
        (log (g x) - (log (abv v (a.repr x i)) + log (g (a i)))) := by
  obtain ⟨a', he⟩ := exists_basis_det (x := update (⇑a) i x) a (by rwa [det_update])
  refine ⟨a', he, ?_⟩
  rw [frameCost_change v g a b a', frameCost_change v g a b a,
    frameCost_self, frameCost, he, det_update]
  have e :
      (∑ j, log (g (update (⇑a) i x j))) - (∑ j, log (g (a j))) =
        log (g x) - log (g (a i)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i, Function.update_self]
    intro j hj
    rw [Function.update_of_ne hj, sub_self]
  linear_combination e

namespace IsGauge

variable {g : V → ℝ} (hg : IsGauge v g)
include hg

theorem auerbach {b a : Basis ι K V} {ε : ℝ}
    (h : frameCost v g b a ≤ logDet v g b + ε) :
    Auerbach v g a ε := by
  intro x i
  by_cases hx : x = 0
  · simp [hx, hg.map_zero]
  by_cases hd : a.repr x i = 0
  · rw [hd, map_zero, zero_mul]
    exact mul_nonneg (exp_pos _).le (hg.nonneg _)
  obtain ⟨a', -, e⟩ := frame_update v g b a hd
  have h' := hg.logDet_le_frameCost b a'
  suffices log (abv v (a.repr x i)) + log (g (a i)) ≤ ε + log (g x) by
    rwa [← exp_le_exp, exp_add, exp_add, exp_log ((abv v).pos hd),
      exp_log (hg.pos (a.ne_zero _)), exp_log (hg.pos hx)] at this
  rw [e] at h'
  linear_combination h + h'

theorem exists_auerbach [FiniteDimensional K V] {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis (Fin (finrank K V)) K V, Auerbach v g a ε := by
  obtain ⟨a, ha⟩ := exists_frame v g (Module.finBasis K V) hε
  exact ⟨a, hg.auerbach ha⟩

/-- Pivoting with controlled cost. -/
theorem exists_exchange (b a : Basis ι K V) {x : V} (hx : x ≠ 0) :
    ∃ i, a.repr x i ≠ 0 ∧ ∃ a' : Basis ι K V,
      ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' ≤ frameCost v g b a + arch v (log (finrank K V)) := by
  have : Nonempty ι := by
    by_contra! h
    exact hx (by simpa using (a.sum_repr x).symm)
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => abv v (a.repr x i) * g (a i))
  have h := hg.le_of_basis a (mul_nonneg ((abv v).nonneg _) (hg.nonneg _)) hi
  have hd : a.repr x i ≠ 0 := by
    intro he
    rw [he, map_zero, zero_mul, mul_zero] at h
    exact (hg.pos hx).not_ge h
  obtain ⟨a', he, e⟩ := frame_update v g b a hd
  refine ⟨i, hd, a', he, ?_⟩
  have hl := log_le_of_le_exp_mul (hg.pos hx) h
  rw [log_mul ((abv v).pos hd).ne' (hg.pos (a.ne_zero _)).ne'] at hl
  rw [e]
  linear_combination hl

end IsGauge

omit [Fintype ι] [DecidableEq ι] in
theorem Auerbach.repr_le {g : V → ℝ} {a : Basis ι K V} {ε : ℝ}
    (h : Auerbach v g a ε) (hg : IsGauge v g) (x i) :
    abv v (a.repr x i) ≤ exp (ε - log (g (a i))) * g x := by
  rw [exp_sub, exp_log (hg.pos (a.ne_zero _)), div_mul_eq_mul_div,
    le_div_iff₀ (hg.pos (a.ne_zero _))]
  exact h x i

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Gauge_Operations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quotient, dual and tensor gauges
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v : P}

open Function (Surjective)

/-! ## Quotient -/

section

variable {p : V →ₗ[K] W} {g : V → ℝ}

theorem le_quotient (hp : Surjective p) {y : W} {c : ℝ}
    (h : ∀ x, p x = y → c ≤ g x) : c ≤ quotient g p y :=
  le_csInf (Set.Nonempty.image _ (hp y)) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem le_mul_quotient (hp : Surjective p) {y : W} {c t : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, p x = y → t ≤ c * g x) : t ≤ c * quotient g p y := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨x, hx⟩ := hp y
    simpa using h x hx
  rw [← div_le_iff₀' hc]
  exact le_quotient hp (fun x hx => (div_le_iff₀' hc).mpr (h x hx))

theorem exists_lift_lt (hp : Surjective p) {y : W} {c : ℝ}
    (h : quotient g p y < c) : ∃ x, p x = y ∧ g x < c := by
  by_contra! hn
  exact h.not_ge (le_quotient hp hn)

namespace IsSeminorm

variable (hg : IsSeminorm v g)
include hg

theorem quotient_le (p : V →ₗ[K] W) (x) : _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.quotient g p (p x) ≤ g x :=
  csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hg.nonneg _⟩ ⟨x, rfl, rfl⟩

theorem quotient (hp : Surjective p) : IsSeminorm v (quotient g p) := by
  let q := Gauge.quotient g p
  have h0 (y) : 0 ≤ q y := le_quotient hp (fun _ _ => hg.nonneg _)
  show IsSeminorm v q
  refine ⟨h0, fun y z => ?_, fun a y => ?_, fun hv y z => ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_quotient hp ?_
    rintro x rfl
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_quotient hp ?_
    rintro w rfl
    rw [sub_le_iff_le_add', ← map_add]
    exact (hg.quotient_le p _).trans (hg.add_le ..)
  · have H (a : K) (y : W) : q (a • y) ≤ abv v a * q y := by
      apply le_mul_quotient hp ((abv v).nonneg _)
      rintro x rfl
      rw [← map_smul, ← hg.smul]
      exact hg.quotient_le ..
    apply le_antisymm (H ..)
    by_cases ha : a = 0
    · rw [ha, _root_.map_zero, zero_mul]; exact h0 _
    have h := H a⁻¹ (a • y)
    rw [inv_smul_smul₀ ha, map_inv₀, ← div_eq_inv_mul] at h
    exact (le_div_iff₀' ((abv v).pos ha)).mp h
  · by_contra h
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (lt_of_not_ge h)
    obtain ⟨x, rfl, hx⟩ := exists_lift_lt hp h₁
    obtain ⟨w, rfl, hw⟩ := exists_lift_lt hp h₂
    exact (lt_irrefl _) (((hg.quotient_le p (x + w)).trans (hg.nonarch hv _ _)).trans_lt
      (by rw [map_add]; exact max_lt hx hw))

end IsSeminorm

theorem IsGauge.quotient (hg : IsGauge v g) (hp : Surjective p) :
    IsGauge v (quotient g p) := by
  refine ⟨hg.toIsSeminorm.quotient hp, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp (f.comp p)
  refine ⟨exp c, fun y => le_mul_quotient hp (exp_pos _).le ?_⟩
  rintro x rfl
  exact hc x

theorem IsGauge.exists_lift (hg : IsGauge v g) (hp : Surjective p)
    (y) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, p x = y ∧ g x ≤ exp ε * Gauge.quotient g p y := by
  by_cases hy : y = 0
  · exact ⟨0, by rw [map_zero, hy], by rw [hy, hg.map_zero, (hg.quotient hp).map_zero, mul_zero]⟩
  obtain ⟨x, hpx, hx⟩ := exists_lift_lt hp
    (lt_mul_of_one_lt_left ((hg.quotient hp).pos hy) (one_lt_exp_iff.mpr hε))
  exact ⟨x, hpx, hx.le⟩

theorem Good.quotient {g : P → V → ℝ} (hg : Good g) (hp : Surjective p) :
    Good (fun v => quotient (g v) p) := by
  refine ⟨fun v => (hg.seminorm v).quotient hp, fun y => ?_, fun f => ?_⟩
  · obtain ⟨x, rfl⟩ := hp y
    obtain ⟨E, hE, h⟩ := hg.upper x
    exact ⟨E, hE, fun v => ((hg.seminorm v).quotient_le p _).trans (h v)⟩
  · obtain ⟨E, hE, h⟩ := hg.lower (f.comp p)
    refine ⟨E, hE, fun v y => le_mul_quotient hp (exp_pos _).le ?_⟩
    rintro x rfl
    exact h v x

end

/-! ## Dual -/

/-! ## Tensor seminorm -/

section

variable {g : V → ℝ} {h : W → ℝ}

private lemma tensor_eq : tensor v g h = fun z => ⨆ r : Candidates v g h, r.val z := by
  funext z
  unfold tensor iSup
  congr 1
  ext a
  constructor
  · rintro ⟨r, h₁, h₂, ha⟩; exact ⟨⟨r,h₁,h₂⟩, ha⟩
  · rintro ⟨⟨r,h₁,h₂⟩, ha⟩; exact ⟨r,h₁,h₂,ha⟩

private lemma tensor_bdd (z : V ⊗[K] W) :
    BddAbove (Set.range (fun r : Candidates v g h => r.val z)) := by
  induction z with
  | zero =>
    refine ⟨g 0 * h 0, ?_⟩
    rintro _ ⟨r, rfl⟩
    have := r.2.2 0 0
    rwa [TensorProduct.zero_tmul] at this
  | tmul x y => exact ⟨g x * h y, by rintro _ ⟨r, rfl⟩; exact r.2.2 ..⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact (r.2.1.add_le ..).trans (add_le_add (ha ⟨r,rfl⟩) (hb ⟨r,rfl⟩))

theorem isSeminorm_tensor (v : P) (g : V → ℝ) (h : W → ℝ) : IsSeminorm v (tensor v g h) := by
  rw [tensor_eq]
  exact isSeminorm_iSup (fun r => r.2.1) tensor_bdd

theorem tensor_nonneg (v : P) (g : V → ℝ) (h : W → ℝ) (z) :
    0 ≤ tensor v g h z :=
  (isSeminorm_tensor v g h).nonneg _

namespace IsSeminorm

theorem tensor_tmul_le (hg : IsSeminorm v g) (hh : IsSeminorm v h) (x y) :
    tensor v g h (x ⊗ₜ y) ≤ g x * h y := by
  rw [tensor_eq]
  exact Real.iSup_le (fun r => r.2.2 ..) (mul_nonneg (hg.nonneg _) (hh.nonneg _))

theorem le_tensor {r : V ⊗[K] W → ℝ} (hr : IsSeminorm v r)
    (hb : ∀ x y, r (x ⊗ₜ y) ≤ g x * h y) (z) :
    r z ≤ tensor v g h z := by
  rw [tensor_eq]
  exact le_ciSup (tensor_bdd _) ⟨r,hr,hb⟩

/-- Universal property. -/
theorem le_mul_tensor {r : V ⊗[K] W → ℝ} (hr : IsSeminorm v r)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x y, r (x ⊗ₜ y) ≤ C * (g x * h y)) (z) :
    r z ≤ C * tensor v g h z := by
  rcases hC.eq_or_lt with rfl | hC
  · simp only [zero_mul] at hb ⊢
    induction z with
    | zero => exact (hr.map_zero).le
    | tmul x y => exact hb ..
    | add x y hx hy => exact (hr.add_le ..).trans (add_nonpos hx hy)
  rw [← inv_mul_le_iff₀ hC]
  exact (hr.scale (inv_pos.mpr hC).le).le_tensor
    (fun x y => (inv_mul_le_iff₀ hC).mpr (hb x y)) z

theorem map_le_mul_tensor
    {U : Type*} [AddCommGroup U] [Module K U]
    {r : U → ℝ} (hr : IsSeminorm v r) (f : V ⊗[K] W →ₗ[K] U)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, r (f (x ⊗ₜ y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v g h z :=
  (hr.comp f).le_mul_tensor hC hf z

end IsSeminorm

variable {ι κ : Type*}

/-- A bound on tensor coordinates under separate bounds on the two coordinate forms. -/
theorem tensor_repr_le (b : Basis ι K V) (c : Basis κ K W)
    {i : ι} {j : κ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ x, abv v (b.repr x i) ≤ C * g x)
    (hc : ∀ y, abv v (c.repr y j) ≤ D * h y) (z) :
    abv v ((b.tensorProduct c).repr z (i,j)) ≤ (C * D) * tensor v g h z := by
  refine (isSeminorm_abv v).map_le_mul_tensor ((b.tensorProduct c).coord (i,j))
    (mul_nonneg hC hD) (fun x y => ?_) z
  rw [Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
    mul_comm (c.repr y j), map_mul, mul_mul_mul_comm C D]
  exact mul_le_mul (hb _) (hc _) ((abv v).nonneg _) (((abv v).nonneg _).trans (hb _))

end

theorem Good.tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) :
    Good (fun v => tensor v (g v) (h v)) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  obtain ⟨D, hD, hd⟩ := hg.lower_basis b
  obtain ⟨E, hE, he⟩ := hh.lower_basis c
  obtain ⟨B, hB, hb⟩ := hg.upper_finite b
  obtain ⟨F, hF, hf⟩ := hh.upper_finite c
  apply good_of_basis (fun _ => isSeminorm_tensor ..) (b.tensorProduct c)
    (hB.add hF) (hD.add hE)
  · rintro v ⟨i, j⟩
    rw [exp_add, Basis.tensorProduct_apply]
    exact ((hg.seminorm v).tensor_tmul_le (hh.seminorm v) ..).trans
      (mul_le_mul (hb ..) (hf ..) (hh.nonneg ..) (exp_pos _).le)
  · rintro v z ⟨i, j⟩
    rw [exp_add]
    exact tensor_repr_le b c (exp_pos _).le (exp_pos _).le
      (fun x => hd v x i) (fun y => he v y j) z

/-! ## Contractions -/

theorem evalLeft_right (f : V →ₗ[K] K) (l : W →ₗ[K] K) (z : V ⊗[K] W) :
    l (evalLeft f z) = f (evalRight l z) := by
  induction z with
  | zero => first | simp | rfl
  | tmul => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem sum_evalLeft {ι : Type*} [Fintype ι] (b : Basis ι K V) (z : V ⊗[K] W) :
    ∑ i, (b i ⊗ₜ evalLeft (b.coord i) z) = z := by
  induction z with
  | zero => first | simp | rfl
  | tmul =>
    simp only [evalLeft_tmul, Basis.coord_apply, ← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul, Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]

theorem sum_evalRight {ι : Type*} [Fintype ι] (b : Basis ι K W) (z : V ⊗[K] W) :
    ∑ i, (evalRight (b.coord i) z ⊗ₜ b i) = z := by
  induction z with
  | zero => first | simp | rfl
  | tmul =>
    simp only [evalRight_tmul, Basis.coord_apply, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum, Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]

variable {g : V → ℝ} {h : W → ℝ}

theorem IsSeminorm.evalRight_le (hg : IsSeminorm v g) (f : W →ₗ[K] K)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y, abv v (f y) ≤ C * h y) (z) :
    g (evalRight f z) ≤ C * tensor v g h z := by
  refine hg.map_le_mul_tensor _ hC (fun x y => ?_) z
  rw [evalRight_tmul, hg.smul, mul_comm (g x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf y) (hg.nonneg _)

/-! ## Descent to a tensor of quotients -/

theorem map_le_tensor_quotient
    (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    {p : V →ₗ[K] V'} {q : W →ₗ[K] W'}
    (hp : Surjective p) (hq : Surjective q)
    {U : Type*} [AddCommGroup U] [Module K U]
    {r : U → ℝ} (hr : IsSeminorm v r) (f : V' ⊗[K] W' →ₗ[K] U)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, r (f (p x ⊗ₜ q y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v (quotient g p) (quotient h q) z := by
  refine hr.map_le_mul_tensor _ hC (fun x' y' => ?_) z
  rw [mul_comm (quotient g p x'), ← mul_assoc]
  apply le_mul_quotient hp (mul_nonneg hC ((hh.quotient hq).nonneg _))
  rintro x rfl
  rw [mul_right_comm]
  apply le_mul_quotient hq (mul_nonneg hC (hg.nonneg _))
  rintro y rfl
  rw [mul_assoc]
  exact hf x y

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Gauge_Exact
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cost and exact sequences

For induced gauges (restriction and quotient), the cost of the middle term
is at most the sum of costs, and conversely up to a dimension loss at infinity
(affecting only the archimedean places). The latter uses a pivot exchange argument.

Applications include the `Detect` lower bound and its stability under tensor product.

We also prove the cost formulas for tensor product, dual and copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

open Function (Exact Injective Surjective)

variable {U : Type*} [AddCommGroup U] [Module K U] {ι κ : Type*} {v : P}

section
variable {i : U →ₗ[K] V} {p : V →ₗ[K] W}

/-! ## Compatible determinants -/

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem exists_compatibleDet (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (b : Basis ι K U) (c : Basis κ K W) : ∃ d, CompatibleDet i p b c d := by
  obtain ⟨s, hs⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨e, rfl, rfl⟩ := hip.splitInjectiveEquiv hp ⟨s,hs⟩
  refine ⟨(b.prod c).map e.symm, fun x y => ?_⟩
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_fromBlocks_zero₂₁ _ (b.toMatrix (fun j => (e (y j)).1))]
  congr 1
  ext (j|j) (k|k) <;> simp [Basis.toMatrix_apply, Basis.map_repr]

/-! ## Upper bound -/

/-- Helper to pass to an inequality with zero error. -/
lemma le_of_small_loss (C : ℝ) {x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + C * ε) : x ≤ y := by
  apply le_of_forall_pos_le_add
  intro t ht
  rcases le_or_gt C 0 with hc | hc
  · linear_combination h 1 one_pos + hc + ht
  simpa only [mul_div_cancel₀ _ hc.ne'] using h (t / C) (by positivity)

variable {b : Basis ι K U} {c : Basis κ K W} {d : Basis (ι ⊕ κ) K V} {g : V → ℝ}

theorem IsGauge.logDet_exact_le (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hp : Surjective p) :
    logDet v g d ≤ logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c := by
  apply le_of_small_loss (2 + Fintype.card κ)
  intro ε hε
  let q := Gauge.quotient g p
  obtain ⟨a, ha⟩ := exists_frame v (fun x => g (i x)) b hε
  obtain ⟨a', ha'⟩ := exists_frame v q c hε
  choose y hy he using fun j => hg.exists_lift hp (a' j) hε
  have hd := h a y
  rw [show p ∘ y = ⇑a' from funext hy] at hd
  obtain ⟨A, hA⟩ := exists_basis_det (x := Sum.elim (i ∘ a) y) d
    (by rw [hd]; exact mul_ne_zero (b.isUnit_det a).ne_zero (c.isUnit_det a').ne_zero)
  refine (hg.logDet_le_frameCost d A).trans ?_
  rw [frameCost, hA, hd, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne',
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  have hpos j : y j ≠ 0 := by
    have := A.ne_zero (.inr j)
    rwa [hA, Sum.elim_inr] at this
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    log_le_of_le_exp_mul (hg.pos (hpos j)) (he j))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold frameCost at ha ha'
  linear_combination hs + ha + ha'

/-! ## Lower bound -/

private theorem IsGauge.adapt (hg : IsGauge v g) (hi : Injective i) (b : Basis ι K U)
    (d e : Basis (ι ⊕ κ) K V) (s : Finset ι) :
    ∃ A : Basis (ι ⊕ κ) K V, (∀ j ∈ s, A (.inl j) ∈ Set.range i) ∧
      frameCost v g d A ≤ frameCost v g d e + s.card * arch v (log (finrank K V)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨e, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨A, hA, hc⟩ := ih
    let f : U →ₗ[K] (s → K) := LinearMap.pi fun k => (A.coord (.inl k)).comp i
    have := b.equivFun.symm.finiteDimensional
    have hf : LinearMap.ker f ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_pi, Fintype.card_coe, Module.finrank_eq_card_basis b]
      exact Finset.card_lt_univ_of_notMem hj
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    obtain ⟨l, hl, a, ha, hca⟩ := hg.exists_exchange d A (x := i x) ((map_ne_zero_iff i hi).mpr hx0)
    refine ⟨a.reindex (Equiv.swap (.inl j) l), ?_, ?_⟩
    · intro k hk
      rw [Basis.reindex_apply, Equiv.symm_swap, ha]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [Equiv.swap_apply_left, Function.update_self]
        exact Set.mem_range_self _
      · have hkl : Sum.inl k ≠ l := by
          rintro rfl
          exact hl (congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩)
        have hkj : k ≠ j := fun he => hj (he ▸ hk)
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa) hkl, Function.update_of_ne hkl]
        exact hA k hk
    · rw [frameCost_perm, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      linear_combination hc + hca

theorem IsGauge.le_logDet_exact (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hi : Injective i) (hp : Surjective p) :
    logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c
      ≤ logDet v g d + finrank K U * arch v (log (finrank K V)) := by
  rw [← sub_le_iff_le_add, Module.finrank_eq_card_basis b]
  refine le_logDet fun e => sub_le_iff_le_add.mpr ?_
  obtain ⟨A, hA, he⟩ := hg.adapt hi b d e Finset.univ
  rw [Finset.card_univ] at he
  apply le_trans _ he
  choose x hx using fun j => hA j (Finset.mem_univ j)
  let y := fun j => A (.inr j)
  have hd := h x y
  rw [show Sum.elim (i ∘ x) y = ⇑A from funext <| Sum.forall.mpr ⟨hx, fun _ => rfl⟩] at hd
  have hn := (d.isUnit_det A).ne_zero
  rw [hd, mul_ne_zero_iff] at hn
  obtain ⟨a, rfl⟩ := exists_basis_det b hn.1
  obtain ⟨a', ha⟩ := exists_basis_det c hn.2
  have hq := hg.quotient hp
  apply (add_le_add ((hg.comp hi).logDet_le_frameCost b a) (hq.logDet_le_frameCost c a')).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show log (Gauge.quotient g p (a' j)) ≤ log (g (A (.inr j))) from
      Real.log_le_log (hq.pos (a'.ne_zero j)) (by rw [ha]; exact hg.quotient_le p _))
  unfold frameCost
  rw [hd, ← ha, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne', Fintype.sum_sum_type]
  simp only [hx]
  linear_combination hs

end

/-! ## Global estimates -/

namespace Good

variable [Laws P] [FiniteDimensional K V] {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable {g : P → V → ℝ} (hg : Good g)
include hg

theorem cost_exact_le (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost g ≤ cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (hg.hasMean_logDet d).le
    (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _))
    (fun v => (hg.isGauge v).logDet_exact_le hd hp)

theorem le_cost_exact (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p)
      ≤ cost g + finrank K U * log (finrank K V) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _)).le
    ((hg.hasMean_logDet d).add ((hasMean_arch _).const_mul _))
    (fun v => (hg.isGauge v).le_logDet_exact hd hi hp)

theorem le_cost_submodule_quotient (S : Submodule K V) :
    cost (fun v (x : S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ)
      ≤ cost g + finrank K S * log (finrank K V) :=
  hg.le_cost_exact (i := S.subtype) (p := S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)

variable {h : P → W → ℝ} {r : P → U → ℝ} {E F : P → ℝ}

/-- Lower bound using maps from the kernel (bounded inverse) and onto
the target (bounded direct image). -/
theorem le_cost_exact_of_bound
    (hr : Good r) (hh : Good h) (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (hE : Light E) (hF : Light F)
    (he : ∀ v x, r v x ≤ exp (E v) * g v (i x))
    (hf : ∀ v y, h v (p y) ≤ exp (F v) * g v y) :
    cost r + cost h ≤ cost g + finrank K U * (mean E + log (finrank K V))
      + finrank K W * mean F := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  have hf' (v) (z) : h v z ≤ exp (F v) * Gauge.quotient (g v) p z := by
    apply le_mul_quotient hp (exp_pos _).le
    rintro y rfl
    exact hf ..
  linear_combination hr.cost_le_add (hg.comp hi) hE he +
    hh.cost_le_add (hg.quotient hp) hF hf' + hg.le_cost_exact hi hp hip

/-- Upper bound using maps from the kernel (bounded direct image) and onto
the target (bounded lifts, or just a bound for the quotient gauge). -/
theorem cost_exact_le_of_bound
    (hr : Good r) (hh : Good h) (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (hE : Light E) (hF : Light F)
    (he : ∀ v x, g v (i x) ≤ exp (E v) * r v x)
    (hf : ∀ v z, Gauge.quotient (g v) p z ≤ exp (F v) * h v z) :
    cost g ≤ cost r + cost h + finrank K U * mean E + finrank K W * mean F := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  linear_combination (hg.comp hi).cost_le_add hr hE he +
    (hg.quotient hp).cost_le_add hh hF hf + hg.cost_exact_le hi hp hip

end Good

/-! ## Detection -/

variable {g : P → V → ℝ} {h : P → W → ℝ} {E F : P → ℝ}

private lemma nonbot_map {p : W →ₗ[K] V} (hp : Injective p)
    {S : Submodule K W} (hS : S ≠ ⊥) : S.map p ≠ ⊥ := by
  intro he
  apply hS
  exact Submodule.map_injective_of_injective hp (he.trans (Submodule.map_bot p).symm)

namespace Detect

variable (d : Detect g E)
include d

theorem comp {p : W →ₗ[K] V} (hp : Injective p) : Detect (fun v x => g v (p x)) E := by
  intro S hS
  obtain ⟨f, ⟨_, ⟨x,hx,rfl⟩, hf⟩, hb⟩ := d _ (nonbot_map hp hS)
  exact ⟨f.comp p, ⟨x,hx,hf⟩, fun v y hy => hb v _ ⟨y,hy,rfl⟩⟩

theorem submodule (S : Submodule K V) : Detect (fun v (x : S) => g v x) E :=
  d.comp S.subtype_injective

theorem neg_le_height [Laws P] (hg : Good g) (hE : Light E) {x : V} (hx : x ≠ 0) :
    - mean E ≤ height g x := by
  obtain ⟨f, ⟨y,hy,hyf⟩, hf⟩ := d _ (Submodule.span_singleton_eq_bot.not.mpr hx)
  have hne : f x ≠ 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    intro h
    exact hyf (by rw [map_smul, h, smul_zero])
  exact hg.neg_le_height hne hE (fun v => hf v _ (Submodule.mem_span_singleton_self x))

end Detect

namespace Detect

variable [FiniteDimensional K V]

/-- One can find a line by which to quotient while preserving detection with no loss. -/
theorem exists_line [Nontrivial V] (d : Detect g E) :
    ∃ S : Submodule K V, finrank K S = 1 ∧
      Detect (fun v => quotient (g v) S.mkQ) E := by
  let P' (S : Submodule K V) := ∀ T : Submodule K V, ¬ T ≤ S →
    ∃ f : V →ₗ[K] K, S ≤ LinearMap.ker f ∧ ¬ T ≤ LinearMap.ker f ∧
      ∀ v, ∀ x ∈ T, abv v (f x) ≤ exp (E v) * g v x
  obtain ⟨S, ⟨hS, hP⟩, hmin⟩ := (measure (fun S : Submodule K V => finrank K S)).wf.has_min
    {S | S ≠ ⊥ ∧ P' S} ⟨⊤, top_ne_bot, fun _ h => (h le_top).elim⟩
  refine ⟨S, le_antisymm ?_ (Submodule.one_le_finrank_iff.mpr hS), ?_⟩
  · obtain ⟨f, ⟨x,hx,hxf⟩, hf⟩ := d S hS
    let R := S ⊓ LinearMap.ker f
    have hRS : R < S := lt_of_le_not_ge inf_le_left (fun he => hxf (he hx).2)
    have hbot : R = ⊥ := by
      by_contra hn
      refine hmin R ⟨hn, ?_⟩ (Submodule.finrank_lt_finrank_of_lt hRS)
      intro T hT
      by_cases ht : T ≤ S
      · exact ⟨f,inf_le_right,fun h => hT (le_inf ht h), fun _ _ hy => hf _ _ (ht hy)⟩
      · obtain ⟨f',hf',h⟩ := hP T ht
        exact ⟨f',hRS.le.trans hf',h⟩
    have hin : Injective (f.comp S.subtype) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hy' : y.val ∈ R := ⟨y.prop, hy⟩
      rw [hbot, Submodule.mem_bot] at hy'
      exact Subtype.ext hy'
    simpa using LinearMap.finrank_le_finrank_of_injective hin
  · intro T hT
    have hn : ¬ T.comap S.mkQ ≤ S := by
      intro h
      apply hT
      rw [← le_bot_iff]
      intro y hy
      obtain ⟨x,rfl⟩ := S.mkQ_surjective y
      have hx : x ∈ LinearMap.ker S.mkQ := by rw [Submodule.ker_mkQ]; exact h hy
      rw [Submodule.mem_bot]; exact hx
    obtain ⟨f,hS,hf,h⟩ := hP _ hn
    refine ⟨S.liftQ f hS, ?_, ?_⟩
    · by_contra! he
      exact hf (fun x hx => he (S.mkQ x) hx)
    · intro v y hy
      apply le_mul_quotient S.mkQ_surjective (exp_pos _).le
      rintro x rfl
      exact h v x hy

open scoped QuotientGroup

private theorem bound_aux [Laws P] (d : Detect g E) (hg : Good g) (hE : Light E)
    (N : ℕ) (hN : finrank K V ≤ N) :
    -(finrank K V * (mean E + log N)) ≤ cost g := by
  induction n : finrank K V using Nat.strong_induction_on generalizing V with
  | h n' ih =>
    cases subsingleton_or_nontrivial V
    · simp [cost_subsingleton, ← n, Module.finrank_zero_of_subsingleton]
    obtain ⟨S,hS,hd⟩ := d.exists_line
    have hr := S.finrank_quotient_add_finrank
    rw [hS] at hr
    have hq := ih _ (show finrank K (V ⧸ S) < n' by omega) hd (hg.quotient S.mkQ_surjective)
      (by omega) rfl
    have := Module.nontrivial_of_finrank_pos (show 0 < finrank K S by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    have hx' := (d.submodule S).neg_le_height (hg.submodule S) hE hx
    have he := hg.le_cost_submodule_quotient S
    rw [(hg.submodule S).cost_line hS hx, hS, Nat.cast_one, one_mul] at he
    have hl := Real.log_le_log (by exact_mod_cast Module.finrank_pos (R := K) (M := V))
      (Nat.cast_le (α := ℝ) |>.mpr hN)
    rw [← n, ← hr, Nat.cast_add, Nat.cast_one]
    linear_combination hq + hx' + he + hl

theorem le_cost [Laws P] (d : Detect g E) (hg : Good g) (hE : Light E) :
    -(finrank K V * (mean E + log (finrank K V))) ≤ cost g :=
  d.bound_aux hg hE _ le_rfl

end Detect

/-! ## Tensor detection -/

lemma le_of_le_all_exp_mul {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ ε, 0 < ε → x ≤ exp ε * y) : x ≤ y := by
  by_contra! hx
  rcases hy.eq_or_lt with e | hy
  · have h' := h 1 one_pos
    rw [← e, mul_zero] at h'
    exact hx.not_ge (h'.trans e.le)
  have hl := le_of_forall_pos_le_add (fun ε he =>
    log_le_of_le_exp_mul (hy.trans hx) (h ε he))
  exact hl.not_gt (Real.log_lt_log hy hx)

/-- Evaluation estimate given a bound on the left functional *only*
where needed for this tensor. -/
theorem evalLeft_le_of_components [FiniteDimensional K W]
    {g : V → ℝ} {h : W → ℝ} (hg : IsSeminorm v g) (hh : IsGauge v h)
    (f : V →ₗ[K] K) {C : ℝ} (hC : 0 ≤ C)
    (z : V ⊗[K] W) (hf : ∀ l : W →ₗ[K] K,
      abv v (f (evalRight l z)) ≤ C * g (evalRight l z)) :
    h (evalLeft f z) ≤
      exp (arch v (log (finrank K W))) * (C * tensor v g h z) := by
  have h0 := mul_nonneg hC (tensor_nonneg v g h z)
  apply le_of_le_all_exp_mul (mul_nonneg (exp_pos _).le h0)
  intro ε hε
  obtain ⟨a,ha⟩ := hh.exists_auerbach hε
  rw [mul_left_comm]
  refine hh.le_of_basis a (mul_nonneg (exp_pos _).le h0) (fun i => ?_)
  rw [← Basis.coord_apply, evalLeft_right]
  have hi := hh.pos (a.ne_zero i)
  rw [← le_div_iff₀ hi, mul_left_comm, mul_div_assoc]
  apply (hf _).trans (mul_le_mul_of_nonneg_left _ hC)
  have hb := hg.evalRight_le (a.coord i) (exp_pos _).le (fun y => ha.repr_le hh y i) z
  rwa [exp_sub, exp_log hi, div_mul_eq_mul_div] at hb

theorem Detect.tensor [FiniteDimensional K W] (d : Detect g E) (d' : Detect h F)
    (hg : Good g) (hh : Good h) :
    Detect (fun v => tensor v (g v) (h v))
      (fun v => E v + F v + arch v (log (finrank K W))) := by
  intro S hS
  let T := ⨆ l : W →ₗ[K] K, S.map (evalRight l)
  have hT' (l : W →ₗ[K] K) (z) (hz : z ∈ S) : evalRight l z ∈ T :=
    (le_iSup (fun l => S.map (evalRight l)) l) ⟨z,hz,rfl⟩
  have hT : T ≠ ⊥ := by
    obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    intro he
    have h0 (l : W →ₗ[K] K) : evalRight l z = 0 := by simpa [he] using hT' l z hz
    exact hz0 (by simpa [h0] using (sum_evalRight (Module.finBasis K W) z).symm)
  obtain ⟨f,⟨x,hx,hx0⟩,hf⟩ := d _ hT
  have hn : S.map (evalLeft f) ≠ ⊥ := by
    intro he
    have ht : T ≤ LinearMap.ker f := by
      refine iSup_le fun l => ?_
      rintro _ ⟨z,hz,rfl⟩
      have h0 : evalLeft f z = 0 := by
        have : evalLeft f z ∈ S.map (evalLeft f) := ⟨z,hz,rfl⟩
        simpa [he] using this
      rw [LinearMap.mem_ker, ← evalLeft_right, h0, map_zero]
    exact hx0 (ht hx)
  obtain ⟨l,⟨_,⟨z,hz,rfl⟩,hzl⟩,hl⟩ := d' _ hn
  refine ⟨l.comp (evalLeft f), ⟨z,hz,hzl⟩, fun v y hy => ?_⟩
  apply (hl v _ ⟨y,hy,rfl⟩).trans
  have hy' := evalLeft_le_of_components (hg.seminorm v) (hh.isGauge v) f (exp_pos _).le
    y (fun l => hf v _ (hT' l y hy))
  refine (mul_le_mul_of_nonneg_left hy' (exp_pos _).le).trans_eq ?_
  rw [exp_add, exp_add]
  ring

/-! ## Tensor and related cost formulas -/

variable [Fintype ι] [DecidableEq ι]

theorem IsGauge.framed {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    Framed v g b (logDet v g b) := by
  intro ε hε
  cases isEmpty_or_nonempty ι
  · have : Nonempty (Basis ι K V) := ⟨b⟩
    exact ⟨b,0, isEmptyElim, fun _ => isEmptyElim, by simp [logDet, frameCost]⟩
  obtain ⟨a, ha⟩ := exists_frame v g b hε
  let c := (frameCost v g b a - logDet v g b) / Fintype.card ι
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  have hn' := zero_lt_one.trans_le hn
  have hc0 := sub_nonneg.mpr (hg.logDet_le_frameCost b a)
  have hc : 0 ≤ c := div_nonneg hc0 hn'.le
  have hc' : c ≤ ε := (div_le_self hc0 hn).trans (sub_le_iff_le_add'.mpr ha)
  refine ⟨a, fun i => log (g (a i)) - c, fun i => ?_, fun x i => ?_, ?_⟩
  · exact (le_exp_log _).trans (exp_le_exp.mpr (by linear_combination hc'))
  · exact ((hg.auerbach ha).repr_le hg x i).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr <| by linear_combination hc) (hg.nonneg _))
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold c
    rw [mul_div_cancel₀ _ hn'.ne', frameCost]
    ring

theorem IsGauge.logDet_of_framed {g : V → ℝ} (hg : IsGauge v g)
    {b : Basis ι K V} {t} (h : Framed v g b t) :
    logDet v g b ≤ t ∧
    t ≤ logDet v g b + finrank K V * arch v (log (finrank K V)) := by
  constructor <;> apply le_of_small_loss (Fintype.card ι) <;> intro ε hε
  · obtain ⟨a,w,hg',-,he⟩ := h ε hε
    have h' := hg.logDet_le_of_basis a _ hg'
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' + he
  · obtain ⟨a,w,-,hr,he⟩ := h ε hε
    have h' := le_logDet_of_repr (g := g) (v := v) a (fun i => w i - ε) (by simpa)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' - he

theorem Good.cost_of_framed [Laws P] (hg : Good g) {b : Basis ι K V}
    {T : P → ℝ} {t} (hm : HasMean T t)
    (h : ∀ v, Framed v (g v) b (T v)) :
    cost g ≤ t ∧ t ≤ cost g + finrank K V * log (finrank K V) := by
  have h' v := (hg.isGauge v).logDet_of_framed (h v)
  have hc := hg.hasMean_logDet b
  exact ⟨hc.le hm (fun v => (h' v).1),
    hm.le (hc.add ((hasMean_arch _).const_mul _)) (fun v => (h' v).2)⟩

variable [Fintype κ] [DecidableEq κ]

theorem det_tensorProduct (b a : Basis ι K V) (c d : Basis κ K W) :
    (b.tensorProduct c).det (a.tensorProduct d) =
      b.det a ^ Fintype.card κ * c.det d ^ Fintype.card ι := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_kronecker]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Basis.toMatrix_apply, Basis.tensorProduct_apply,
    Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  rfl

theorem Framed.tensor {g : V → ℝ} {h : W → ℝ}
    {b : Basis ι K V} {c : Basis κ K W}
    {s t} (hs : Framed v g b s) (ht : Framed v h c t)
    (hg : IsSeminorm v g) (hh : IsSeminorm v h) :
    Framed v (tensor v g h) (b.tensorProduct c) (finrank K W * s + finrank K V * t) := by
  intro ε hε
  obtain ⟨a, u, ha, hr, rfl⟩ := hs _ (half_pos hε)
  obtain ⟨d, w, hd, hd', rfl⟩ := ht _ (half_pos hε)
  refine ⟨a.tensorProduct d, fun i => u i.1 + w i.2, ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩
    rw [Basis.tensorProduct_apply,
      show ε + (u i + w j) = (ε/2 + u i) + (ε/2 + w j) by ring, exp_add]
    exact (hg.tensor_tmul_le hh ..).trans
      (mul_le_mul (ha i) (hd j) (hh.nonneg _) (exp_pos _).le)
  · rintro z ⟨i,j⟩
    rw [show ε - (u i + w j) = (ε/2 - u i) + (ε/2 - w j) by ring, exp_add]
    exact tensor_repr_le a d (exp_pos _).le (exp_pos _).le
      (fun x => hr x i) (fun y => hd' y j) z
  · rw [det_tensorProduct, map_mul, map_pow, map_pow,
      log_mul (pow_ne_zero _ (det_pos ..).ne') (pow_ne_zero _ (det_pos ..).ne'),
      log_pow, log_pow, Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis c,
      Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring

theorem Good.cost_tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    (hg : Good g) (hh : Good h) :
    cost (fun v => Gauge.tensor v (g v) (h v)) ≤ finrank K W * cost g + finrank K V * cost h ∧
    finrank K W * cost g + finrank K V * cost h ≤
      cost (fun v => Gauge.tensor v (g v) (h v))
      + finrank K (V ⊗[K] W) * log (finrank K (V ⊗[K] W)) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  exact (hg.tensor hh).cost_of_framed
    (((hg.hasMean_logDet b).const_mul _).add ((hh.hasMean_logDet c).const_mul _))
    (fun v => ((hg.isGauge v).framed b).tensor ((hh.isGauge v).framed c)
      (hg.seminorm v) (hh.seminorm v))

theorem det_pi_basis (b a : Basis ι K V) :
    (Pi.basis (fun _ : κ => b)).det (Pi.basis (fun _ : κ => a)) =
      b.det a ^ Fintype.card κ := by
  let e := (Equiv.sigmaEquivProd κ ι).trans (Equiv.prodComm ..)
  have he : (Pi.basis (fun _ : κ => b)).toMatrix (Pi.basis (fun _ : κ => a)) =
      (Matrix.blockDiagonal (fun _ : κ => b.toMatrix a)).submatrix e e := by
    ext ⟨i,k⟩ ⟨j,l⟩
    rw [Basis.toMatrix_apply, Pi.basis_repr, Pi.basis_apply, Matrix.submatrix_apply]
    change (b.repr ((Pi.single j (a l) : κ → V) i)) k = Matrix.blockDiagonal _ (k,i) (l,j)
    by_cases h : i = j
    · rw [h, Pi.single_eq_same, Matrix.blockDiagonal_apply_eq, Basis.toMatrix_apply]
    · rw [Pi.single_eq_of_ne h, map_zero, Matrix.blockDiagonal_apply_ne _ _ _ h]
      rfl
  rw [Basis.det_apply, he, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal,
    Finset.prod_const, Finset.card_univ, Basis.det_apply]

theorem Framed.copies {g : V → ℝ} {b : Basis ι K V} {t}
    (ht : Framed v g b t) (hg : IsSeminorm v g) :
    Framed v (copies g) (Pi.basis (fun _ : κ => b)) (Fintype.card κ * t) := by
  intro ε hε
  obtain ⟨a,w,ha,hr,rfl⟩ := ht ε hε
  refine ⟨Pi.basis (fun _ : κ => a), fun i => w i.2, fun i => ?_, fun x i => ?_, ?_⟩
  · rw [Pi.basis_apply, hg.copies_single]
    exact ha _
  · rw [Pi.basis_repr]
    exact (hr ..).trans (mul_le_mul_of_nonneg_left (le_copies ..) (exp_pos _).le)
  · rw [det_pi_basis, map_pow, log_pow, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_sub]

omit [DecidableEq κ] in
theorem Good.cost_copies [Laws P] [FiniteDimensional K V] (hg : Good g) :
    cost (fun v => Gauge.copies (ι := κ) (g v)) ≤ Fintype.card κ * cost g ∧
    Fintype.card κ * cost g ≤ cost (fun v => Gauge.copies (ι := κ) (g v)) +
      finrank K (κ → V) * log (finrank K (κ → V)) := by
  let b := Module.finBasis K V
  exact hg.copies.cost_of_framed ((hg.hasMean_logDet b).const_mul _)
    (fun v => ((hg.isGauge v).framed b).copies (hg.seminorm v))

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Gauge_Pivot
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Pivot bases for a test gauge

A pivot basis consists of vectors mapped to an echelon basis of the test image.
We give an exchange lemma: update one pivot row, changing the basis by rank one.
Applications include

* a Plücker-type bound (all test entries of any pivot basis),
* existence of a small pivot basis locally,
* clipping arguments (controlling costs and rank).

Compare also the existing minor and interpolation lemmas in
`OAI.NumberTheory.Transcendence.MatrixApprox.Factor`, for a normed field/matrix formulation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {I J : Type*}

variable [Fintype I] [DecidableEq I]

private theorem basis_exchange (b : Basis I K V) (f : V →ₗ[K] (J → K))
    (i : I) (j : J) (h : f (b i) j ≠ 0) :
    ∃ a : Basis I K V,
      (∀ x, f x j = a.repr x i) ∧
      (∀ k, k ≠ i → ∀ x, b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k, b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i := by
  let t (k : I) := (f (b k) j - if k = i then 1 else 0) / f (b i) j
  let A (k : I) := b k - t k • b i
  have ho (k) (hk : k ≠ i) (l) : b.repr (A l) k = b.repr (b l) k := by
    simp [A, Finsupp.single_apply, Ne.symm hk]
  have hd : b.det A = (f (b i) j)⁻¹ := by
    have hm : b.toMatrix A =
        (b.toMatrix b).updateRow i (fun k => b.repr (A k) i) := by
      ext k l
      rw [Matrix.updateRow_apply, Basis.toMatrix_apply, Basis.toMatrix_apply]
      split
      · next he => rw [he]
      · next he => exact ho _ he _
    rw [Basis.det_apply, hm, ← Matrix.cramer_transpose_apply]
    simp [Matrix.cramer_one, A, t]
    field_simp <;> ring
  obtain ⟨a, ha⟩ := exists_basis_det b (hd.trans_ne (inv_ne_zero h))
  refine ⟨a, ?_, ?_, by rw [ha, hd], fun k => by simp [ha, A, t]⟩
  · have he : (LinearMap.proj j).comp f = a.coord i := by
      apply a.ext
      intro k
      rw [Basis.coord_apply, Basis.repr_self_apply, ha]
      simp [A, t, div_mul_cancel₀ _ h]
    exact fun x => LinearMap.congr_fun he x
  · intro k hk
    have he : b.coord k = a.coord k := by
      apply a.ext
      intro l
      rw [Basis.coord_apply, Basis.coord_apply, a.repr_self_apply, ha,
        ho _ hk, b.repr_self_apply]
    exact fun x => LinearMap.congr_fun he x

variable {f : V →ₗ[K] (J → K)} {b : Basis I K V}

theorem Pivot.exchange (hb : Pivot f b) {i : I} {j : J} (h : f (b i) j ≠ 0) :
    ∃ a : Basis I K V, Pivot f a ∧
      (∀ x, f x j = a.repr x i) ∧
      (∀ k, k ≠ i → ∀ x, b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k, b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i := by
  obtain ⟨a, ha, ho, hm⟩ := basis_exchange b f i j h
  refine ⟨a, fun k => ?_, ha, ho, hm⟩
  by_cases hk : k = i
  · subst k; exact ⟨_, ha⟩
  · obtain ⟨l, hl⟩ := hb k
    exact ⟨l, fun x => (hl x).trans (ho k hk x)⟩

omit [DecidableEq I] in
theorem exists_pivot (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a := by
  suffices ∀ s : Finset I, ∃ a : Basis I K V, ∀ i ∈ s, ∃ j, ∀ x, f x j = a.repr x i by
    simpa [Pivot] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨b, by simp⟩
  | insert i s hi ih =>
    obtain ⟨b', hb⟩ := ih
    have : ∃ j, f (b' i) j ≠ 0 := by
      by_contra! h
      exact b'.ne_zero i (hf (by rw [map_zero]; exact funext h))
    obtain ⟨j, h⟩ := this
    obtain ⟨a, ha, ho, -⟩ := basis_exchange b' f i j h
    refine ⟨a, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨_, ha⟩
    obtain ⟨l, hl⟩ := hb k hk
    exact ⟨l, fun x => (hl x).trans (ho k (by rintro rfl; contradiction) x)⟩

omit [DecidableEq I] in
theorem finite_pivot [Finite J] : Set.Finite {b : Basis I K V | Pivot f b} := by
  let T := {b : Basis I K V // Pivot f b}
  choose j hj using (fun b : T => b.property)
  have hin : Function.Injective j := by
    intro b c h
    have he (x) (i) : b.val.repr x i = c.val.repr x i := by rw [← hj, ← hj, h]
    apply Subtype.ext
    ext i
    exact b.val.ext_elem (fun k => by rw [b.val.repr_self_apply, he, c.val.repr_self_apply])
  exact Finite.of_injective _ hin

omit [DecidableEq I] in
theorem exists_pivot_small [Finite J] (α : AbsoluteValue K ℝ)
    (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ i j, α (f (a i) j) ≤ 1 := by
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _
    (fun a : Basis I K V => α (b.det a)) finite_pivot (exists_pivot b hf)
  change Pivot f a at ha
  refine ⟨a, ha, fun i j => ?_⟩
  by_cases h : f (a i) j = 0
  · rw [h, map_zero]; exact zero_le_one
  obtain ⟨c, hc, -, -, hd, -⟩ := ha.exchange h
  specialize hmin c hc
  rw [← Basis.det_mul_det b a c, hd, map_mul, map_inv₀, ← div_eq_mul_inv,
    le_div_iff₀ (α.pos h)] at hmin
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (α.pos (b.isUnit_det a).ne_zero)

theorem exists_retraction [Finite J] [DecidableEq J] (α : AbsoluteValue K ℝ)
    (f : V →ₗ[K] (J → K)) (hf : Function.Injective f) :
    ∃ p : (J → K) →ₗ[K] V, (∀ x, p (f x) = x) ∧
      (∀ j i, α (f (p (Pi.single j 1)) i) ≤ 1) ∧
      (∀ j i, α ((Pi.single j (1 : K) : J → K) i - f (p (Pi.single j 1)) i) ≤ 1) := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨a, ha, hs⟩ := exists_pivot_small α (Module.finBasis K V) hf
  choose j hj using ha
  have hin : Function.Injective j := by
    intro i k h
    by_contra hik
    have he := hj i (a i)
    rw [h, hj, Basis.repr_self_apply, Basis.repr_self_apply, ite_eq_right hik, ite_eq_left rfl] at he
    exact zero_ne_one he
  let p : (J → K) →ₗ[K] V := a.equivFun.symm.toLinearMap.comp
    (LinearMap.pi (fun i => LinearMap.proj (φ := fun _ => K) (j i)))
  have hp x i : a.repr (p x) i = x (j i) := by
    rw [← Basis.equivFun_apply]
    change a.equivFun (a.equivFun.symm (fun k => x (j k))) i = _
    rw [LinearEquiv.apply_symm_apply]
  have hr x : p (f x) = x := a.ext_elem (fun i => by rw [hp, hj])
  refine ⟨p, hr, ?_⟩
  rw [← forall_and]
  intro k
  rw [← forall_and]
  intro l
  by_cases h : k ∈ Set.range j
  · obtain ⟨i, rfl⟩ := h
    have he : p (Pi.single (j i) 1) = a i := by
      apply a.ext_elem
      intro m
      rw [hp, Basis.repr_self_apply]
      by_cases him : i = m
      · simp [him]
      rw [Pi.single_eq_of_ne (hin.ne (Ne.symm him)), ite_eq_right him]
    rw [he]
    refine ⟨hs i l, ?_⟩
    by_cases hl : l = j i
    · rw [hl, Pi.single_eq_same, hj, Basis.repr_self_apply, ite_eq_left rfl, sub_self, map_zero]
      exact zero_le_one
    · rw [Pi.single_eq_of_ne hl, zero_sub, α.map_neg]
      exact hs ..
  · have he : p (Pi.single k 1) = 0 := by
      apply a.ext_elem
      intro i
      rw [hp, Pi.single_eq_of_ne (show j i ≠ k from fun e => h ⟨i,e⟩)]
      simp
    rw [he, map_zero, Pi.zero_apply, map_zero, sub_zero]
    refine ⟨zero_le_one, ?_⟩
    by_cases hl : l = k
    · simp [hl]
    rw [Pi.single_eq_of_ne hl, map_zero]
    exact zero_le_one

/-! ## Determinant bound for free entries -/

variable [Finite J]

omit [DecidableEq I] in
theorem exists_pivot_unit (v : P) (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ i, test v f (a i) ≤ 1 := by
  obtain ⟨a, ha, hs⟩ := exists_pivot_small (abv v) b hf
  exact ⟨a, ha, fun i => test_le zero_le_one (hs i)⟩

/-! ## Tensor tests -/

theorem tensor_test_le (hf : Function.Injective f) {v : P} {h : W → ℝ}
    (hh : IsSeminorm v h) (z : V ⊗[K] W) {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ j, h (evalLeft ((LinearMap.proj j).comp f) z) ≤ C) :
    tensor v (test v f) h z ≤ exp (arch v (log (finrank K V))) * C := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨a, ha, hs⟩ := exists_pivot_unit v (Module.finBasis K V) hf
  conv_lhs => rw [← sum_evalLeft a z]
  conv_rhs => rw [Module.finrank_eq_card_basis a]
  apply (isSeminorm_tensor ..).sum_bound' hC
  intro i
  refine ((isSeminorm_test v f).tensor_tmul_le hh ..).trans ?_
  obtain ⟨j, hj⟩ := ha i
  rw [← show (LinearMap.proj j).comp f = a.coord i from LinearMap.ext hj]
  exact (mul_le_mul (hs i) (hz j) (hh.nonneg _) zero_le_one).trans_eq (one_mul _)

variable {L : Type*} [Finite L]

theorem tensor_test_test_le (hf : Function.Injective f) (g : W →ₗ[K] (L → K))
    (t : J → L → V ⊗[K] W →ₗ[K] K)
    (ht : ∀ j k x y, t j k (x ⊗ₜ y) = f x j * g y k)
    (v : P) (z : V ⊗[K] W) {C : ℝ} (hC : 0 ≤ C) (hz : ∀ j k, abv v (t j k z) ≤ C) :
    tensor v (test v f) (test v g) z ≤ exp (arch v (log (finrank K V))) * C := by
  refine tensor_test_le hf (isSeminorm_test ..) z hC (fun j => test_le hC fun k => ?_)
  have h (u : V ⊗[K] W) : g (evalLeft ((LinearMap.proj j).comp f) u) k = t j k u := by
    induction u with
    | zero => first | simp | rfl
    | tmul x y => simp [ht]
    | add x y hx hy => simp [hx, hy]
  rw [h]
  exact hz ..

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_FrameDefs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sections on a finite cover

`A.reg` is the normalization over the affine line, `A.W n` the corresponding
global sections with pole bound n at infinity (using power-series points).
A frame is an `L.R`-basis giving a splitting: sections are uniquely polynomial
combinations with known degree bounds.
We use these notions in characteristic zero, so that tame Puiseux expansions suffice.
`Frame.regBasis` is the corresponding basis over the polynomial ring and
`Frame.WBasis` a monomial basis of `A.W n`. Their coordinates extract from
`Frame.coordPoly`. Existence of frames will be proved separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial Module
variable {k : Type} [Field k]

namespace Line

variable (L : Line k)

theorem Bdd_mono : Monotone L.Bdd := fun _ _ h _ ha => by
  obtain ⟨p, hp, rfl⟩ := L.mem_Bdd.mp ha
  exact L.algebraMap_mem_Bdd.mpr fun e => (hp e).trans h

theorem Bdd_neg {n : ℤ} (hn : n < 0) : L.Bdd n = ⊥ := by
  refine le_bot_iff.mp fun a ha => ?_
  obtain ⟨p, hp, rfl⟩ := L.mem_Bdd.mp ha
  have : p = 0 := by_contra fun h => by specialize hp h; omega
  simp [this]

theorem poly_degree {n : ℤ} {a : L.R} (h : a ∈ L.Bdd n) (ha : L.poly a ≠ 0) :
    ((L.poly a).natDegree : ℤ) ≤ n :=
  L.algebraMap_mem_Bdd.mp (by rw [L.algebraMap_poly h]; exact h) ha

end Line

namespace Cover

variable {L : Line k} (A : Cover L)

open HahnSeries
open scoped LaurentSeries

variable {A} {m n : ℤ} {a b : A}

variable (A)

variable {A}

variable (A)

namespace Frame

variable {A} {ι : Type} (F : A.Frame ι)

theorem mem_reg (i : ι) : F i ∈ A.reg := (F.mem_W i).1

include F in
theorem W_neg (hn : n < 0) : A.W n = ⊥ := by
  refine le_bot_iff.mp fun a ha => ?_
  change a = 0
  apply F.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  have := F.mem_W_iff.mp ha i
  rwa [L.Bdd_neg (by omega), Submodule.mem_bot] at this

namespace BuildBasis
section
open scoped Classical
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [Finite ι] (b : ι → M) (c : M →ₗ[R] (ι → R))
  (hc : Function.Injective c) (h : ∀ i, c (b i) = Pi.single i 1)

include hc h

theorem basis_repr (x : M) (i : ι) : (basis b c hc h).repr x i = c x i := by
  rw [← Basis.equivFun_apply, basis, Basis.equivFun_ofEquivFun]
  rfl

theorem basis_apply (i : ι) : basis b c hc h i = b i := by
  apply (basis b c hc h).repr.injective
  ext j
  rw [Basis.repr_self, Finsupp.single_apply, basis_repr, h, Pi.single_apply]
  rw [eq_comm (a := i)]

end
end BuildBasis

variable (n)

@[simp] theorem WBasis_apply (s : F.WIdx n) :
    (F.WBasis n s : A) = A.t ^ (s.2 : ℕ) * F s.1 := by
  let := F.finiteIndex
  rw [WBasis, BuildBasis.basis_apply]
  rfl

theorem finrank_W [Fintype ι] :
    finrank k (A.W n) = ∑ i, (n - F.wt i + 1).toNat := by
  rw [finrank_eq_card_basis (F.WBasis n)]
  simp [WIdx]

variable {κ : Type}

variable {n}

include F in
theorem mul_mem_W_iff {p : k[X]} (hp : p ≠ 0) (ha : a ∈ A.reg) :
    algebraMap k[X] A p * a ∈ A.W n ↔ a ∈ A.W (n - p.natDegree) := by
  rw [F.mem_W_iff, F.mem_W_iff]
  apply forall_congr'
  intro i
  obtain ⟨f,hf⟩ := F.mem_reg_iff.mp ha i
  rw [IsScalarTower.algebraMap_apply k[X] L.R A, ← Algebra.smul_def,
    map_smul, Finsupp.smul_apply, smul_eq_mul, ← hf, ← map_mul,
    L.algebraMap_mem_Bdd, L.algebraMap_mem_Bdd]
  by_cases h : f = 0
  · simp [h]
  rw [imp_iff_right (mul_ne_zero hp h), imp_iff_right h, natDegree_mul hp h]
  omega

include F in
theorem mem_reg_iff_exists_mem_W : a ∈ A.reg ↔ ∃ n, a ∈ A.W n := by
  constructor
  · intro ha
    let := F.finiteIndex
    choose p hp using F.mem_reg_iff.mp ha
    obtain ⟨n, hn⟩ := (Set.finite_range (fun i => (p i).natDegree + F.wt i)).bddAbove
    refine ⟨n, F.mem_W_iff.mpr fun i => ?_⟩
    have : (p i).natDegree + F.wt i ≤ n := hn ⟨i,rfl⟩
    rw [← hp i, L.algebraMap_mem_Bdd]
    omega
  · rintro ⟨n,h⟩
    exact h.1

end Frame
end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Splitting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.WBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splittings of finite étale algebras

Given points over a fixed map R→S, evaluation at these points is a
candidate splitting. We collect criteria and formulas, particularly
with S a field. We also give a trace criterion for étaleness.

For covers, use `A.IsSplitting x` (over an arbitrary target ring) where
`x` enumerates fiber points. In particular over an algebraically closed field
use `A.isSplitting` for the identity enumeration; or over any field use
`IsSplitting.of_injective` / `isSplitting_of_card`. Methods include
`trace`, `charpoly`, `basis`, `matrix_mul` and `idempotent_zero`.
`A.traceDual b` is the dual basis for the trace pairing; `A.dual b` then
gives access to the generic API in `EtaleTrace.Dual`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Module Polynomial

variable {R A S B K : Type} [CommRing R] [CommRing A] [CommRing S]
  [CommRing B] [Field K] [Algebra R A] [Algebra S B]
  {σ : R →+* S} {τ : R →+* K}

open scoped Matrix
variable {I J : Type}

namespace EtaleTrace

namespace Dual

variable {b c : Basis I R A} (d : Dual b c)
include d

theorem symm : Dual c b := by
  classical
  rw [dual_iff] at *
  intro i j
  rw [mul_comm, d, eq_comm (a := j)]

theorem ext {a a' : A} (h : ∀ y, Algebra.trace R A (a * y) = Algebra.trace R A (a' * y)) :
    a = a' :=
  b.repr.injective <| Finsupp.ext fun i => by rw [← d.trace, ← d.trace]; exact h _

theorem unique {c' : Basis I R A} (d' : Dual b c') : c = c' := by
  ext i
  exact d.ext fun y => by rw [mul_comm, d.trace, mul_comm, d'.trace]

theorem transpose (a : A) (i j : I) :
    b.repr (a * b i) j = c.repr (a * c j) i := by
  rw [← d.trace, ← d.symm.trace, mul_right_comm]

variable [Fintype I]

theorem sum_mul : ∑ i, b i * c i = 1 := by
  classical
  refine d.ext fun y => ?_
  rw [one_mul]
  conv_lhs =>
    rw [Finset.sum_mul, map_sum]
    arg 2; ext i
    rw [mul_comm, ← mul_assoc, d.trace]
  rw [Algebra.trace_eq_matrix_trace b y]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul]

/-- Casimir commutation, tested on an arbitrary bilinear function. -/
theorem casimir {V : Type} [AddCommMonoid V] [Module R V]
    (f : A →ₗ[R] A →ₗ[R] V) (a : A) :
    ∑ i, f (a * b i) (c i) = ∑ i, f (b i) (a * c i) := by
  conv_lhs =>
    arg 2; ext i
    rw [← b.sum_repr (a * b i)]
  conv_rhs =>
    arg 2; ext i
    rw [← c.sum_repr (a * c i)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, d.transpose]
  rw [Finset.sum_comm]

open KaehlerDifferential

/-- Evaluating the Casimir tests equality of points. -/
theorem eq_mul (x y : Sol σ A) (a : A) :
    (∑ i, x (b i) * y (c i)) * x a = (∑ i, x (b i) * y (c i)) * y a := by
  let := σ.toAlgebra
  let f : A →ₗ[R] A →ₗ[R] S := LinearMap.mk₂ R (fun a b => x a * y b)
    (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by rw [Sol.map_smul, mul_assoc, Algebra.smul_def]; rfl)
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by rw [Sol.map_smul, mul_left_comm, Algebra.smul_def]; rfl)
  have e : ∑ i, x (a * b i) * y (c i) = ∑ i, x (b i) * y (a * c i) := d.casimir f a
  simpa only [Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc, mul_comm, mul_left_comm] using e

theorem dot_self (x : Sol σ A) : ∑ i, x (b i) * x (c i) = 1 := by
  simp only [← map_mul, ← map_sum, d.sum_mul, map_one]

theorem dot_zero [IsDomain S] {x y : Sol σ A} (h : x ≠ y) :
    ∑ i, x (b i) * y (c i) = 0 :=
  by_contra fun hn => h (Sol.ext fun a => mul_left_cancel₀ hn (d.eq_mul x y a))

end Dual

end EtaleTrace

namespace Sol.IsSplitting

variable [Fintype I] {x : I → Sol σ A} (h : Sol.IsSplitting x)
  {b c : Basis J R A} (d : EtaleTrace.Dual b c)

include h d

theorem dot [DecidableEq I] [Fintype J] (i i' : I) :
    ∑ j, x i (b j) * x i' (c j) = if i = i' then 1 else 0 := by
  have e := congrFun ((h.basis b).sum_repr (Pi.single i' 1)) i
  simp [Finset.sum_apply, h.repr d, Pi.single_apply] at e
  simpa only [mul_comm] using e

end Sol.IsSplitting

end OAI.NumberTheory.Transcendence

/-! ## Specialization to covers -/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Module Polynomial

variable {k K : Type} [Field k] [Field K] {L : Line k} (A : Cover L)
  {S : Type} [CommRing S] {ι : k →+* S} {z : S}
  {I J : Type}

theorem trace_traceDual (b : Basis J L.R A) (a : A) (i : J) :
    Algebra.trace L.R A (a * A.traceDual b i) = b.repr a i :=
  A.dual b a i

variable {A}

namespace IsSplitting

variable {x : I → A.Fiber ι z} (h : A.IsSplitting x)

theorem iff_isUnit_det [Fintype I] [DecidableEq I] (b : Basis I L.R A)
    (hz : IsUnit (L.d.eval₂ ι z)) :
    A.IsSplitting x ↔ IsUnit (Matrix.of fun i j => (x i).val (b j)).det :=
  ⟨fun h => (Sol.IsSplitting.iff_isUnit_det b).mp h.sol,
    fun hm => ⟨hz,(Sol.IsSplitting.iff_isUnit_det b).mpr hm⟩⟩

include h

theorem injective [Nontrivial S] : Function.Injective x :=
  fun _ _ e => h.sol.injective (congrArg _ e)

variable [Fintype I]

theorem card [Nontrivial S] : Fintype.card I = A.deg := h.sol.card

theorem trace (a : A) :
    L.eval ι z h.good (Algebra.trace L.R A a) = ∑ i, (x i).val a :=
  h.sol.trace a

theorem dot [DecidableEq I] [Fintype J] (b : Basis J L.R A) (i i' : I) :
    ∑ j, (x i).val (b j) * (x i').val (A.traceDual b j) =
      if i = i' then 1 else 0 :=
  h.sol.dot (A.dual b) i i'

end IsSplitting

section Field
variable (A) (τ : k →+* K) (z : K)

variable {A τ z}

theorem IsSplitting.bijective [Fintype I] {x : I → A.Fiber τ z}
    (h : A.IsSplitting x) : Function.Bijective x := by
  refine (Fintype.bijective_iff_injective_and_card x).mpr ⟨h.injective,
    le_antisymm (Fintype.card_le_of_injective x h.injective) ?_⟩
  rw [h.card]; exact A.card_fiber_le ..

end Field

namespace Change

variable {σ : k →+* K} {M : Line K} {B : Cover M} (e : Change σ A B)

theorem traceDual (b : Basis J L.R A) :
    B.traceDual (e.basis b) = e.basis (A.traceDual b) :=
  letI := Module.Finite.finite_basis b
  (B.dual _).unique ((A.dual b).change e.isChangeR)

end Change

end OAI.NumberTheory.Transcendence.Curves.Cover

namespace OAI.NumberTheory.Transcendence.Curves

open Polynomial

variable {k K : Type} [Field k] [Field K]
  {L : Line k} {U : Set K}

theorem Line.zero_of_eval (L : Line k) (τ : k →+* K) {a : L.R}
    (hU : U.Infinite)
    (h : ∀ z ∈ U, ∀ hz, L.eval τ z hz a = 0) : a = 0 := by
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d a
  have H : (f * L.d).map τ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hU.mono
    intro z hz
    rw [Set.mem_ofPred, IsRoot, eval_map, eval₂_mul]
    by_cases he : L.d.eval₂ τ z = 0
    · rw [he, mul_zero]
    have u := congrArg (L.eval τ z (Ne.isUnit he)) hf
    rw [map_mul, h z hz, zero_mul, L.sol_poly, L.eval_t] at u
    rw [← u, zero_mul]
  have : f = 0 := by simpa [L.ne] using H
  rw [this, map_zero] at hf
  exact (mul_eq_zero.mp hf).resolve_right (L.d_unit.pow _).ne_zero

namespace Cover

variable (A : Cover L) (τ : k →+* K) [IsAlgClosed K]

theorem eq_of_eval (hU : U.Infinite) {a b : A}
    (h : ∀ p : A.Pt τ, A.z p ∈ U → p a = p b) : a = b := by
  refine (A.dual A.basis).ext fun y => sub_eq_zero.mp
    (L.zero_of_eval τ hU (fun z hz hu => ?_))
  rw [map_sub, (A.isSplitting hu.ne_zero).trace, (A.isSplitting hu.ne_zero).trace,
    sub_eq_zero]
  exact Finset.sum_congr rfl fun p _ => by
    rw [map_mul, map_mul, h p.val (p.property.symm ▸ hz)]

theorem pt_ext {a b : A} (h : ∀ p : A.Pt τ, p a = p b) : a = b :=
  A.eq_of_eval τ Set.infinite_univ (fun p _ => h p)

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MumfordTate_Laurent_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Cusp.overfield_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Laurent series basics

* `HasOrder x n`: order **at least** `n` (`n : ℤ`).
* `mapHom`: coefficient ring hom.
* `expand`: substitute `X ↦ X^e`.
* `rescale`: substitute `X ↦ u * X`.

All based directly on Mathlib `LaurentSeries` (abbreviation `HahnSeries ℤ`).
`R⸨X⸩` notation. `HahnSeries.single i a` for monomials (annotate exponent or
result type if ambiguous); `HahnSeries.C` for constants; `HahnSeries.ofPowerSeries ℤ R`
also written coercion.

## Import convention

Please import this module and **open scoped LaurentSeries** everywhere Laurent series
are used. This scope corrects a Mathlib diamond otherwise affecting `Algebra R R⸨X⸩`
(to agree definitionally with scalar action; algebraMap = HahnSeries.C).
As in Mathlib generally, beware instantiating non-canonical algebra structures
(e.g. `Algebra R[X] R` would conflict with the canonical `Algebra R[X] R⸨X⸩`).
Use `algebraMap`, not coercion, from polynomials to Laurent series
(coercion may go through `RatFunc` for field coefficients; not definitionally equal).
-/

section
noncomputable section

namespace LaurentSeries
attribute [scoped instance low] HahnSeries.powerSeriesAlgebra
end LaurentSeries

namespace LaurentSeries

open scoped PowerSeries
open HahnSeries

variable {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]

section Algebra
open scoped Polynomial RatFunc

scoped instance instIsScalarTowerPolynomial_solutions [Algebra S R] : IsScalarTower S R[X] R⸨X⸩ :=
  .of_algebraMap_eq fun s =>
    show C (algebraMap S R s) =
      (ofPowerSeries ℤ R) (Polynomial.C (algebraMap S R s) : R[X]) from by
        rw [Polynomial.coe_C, ofPowerSeries_C]

end Algebra

/-! ## Lower bounds on the order -/

variable {x y : R⸨X⸩} {m n : ℤ}

lemma hasOrder_single_one_mul_iff :
    HasOrder (single m 1 * x) n ↔ HasOrder x (n-m) := by
  constructor
  · intro h
    have := (hasOrder_single (-m) 1).mul h
    rw [← mul_assoc, single_mul_single, neg_add_cancel, one_mul,
        show single (0:ℤ) (1:R) = 1 from rfl, one_mul] at this
    exact this.mono (by omega)
  · intro h
    exact ((hasOrder_single _ _).mul h).mono (by omega)

/-! ## Coefficient maps -/

variable (f : R →+* S)

variable {f}

lemma hasOrder_mapHom_iff (hf : Function.Injective f) :
    HasOrder (mapHom f x) n ↔ HasOrder x n := by
  simp [hasOrder_iff, map_eq_zero_iff f hf]

/-! ## Expansion `X ↦ X^e` -/

variable (e d : ℕ+)

/-! ## Rescaling `X ↦ u * X` -/

variable (u v : Rˣ)

lemma HasOrder.rescale (hx : HasOrder x n) : HasOrder (rescale u x) n :=
  RescaleAux.hasOrder_aux u hx

lemma rescale_injective : Function.Injective (rescale u) :=
  (rescaleEquiv u).injective

end LaurentSeries
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Branch
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal branches near a point (or infinity) on a finite cover

* `Line.coord x e` is $x+X^e$ for a finite center, $X^{-e}$ for infinity.
* `L.subst ι x e` evaluates the line at that coordinate, giving Laurent series.
* `A.Branch ι x e` is a point on the finite cover above that coordinate;
  evaluate as `p.val a`.
* `A.Unwinds ι x e` says we have as many such points as possible.
  `A.exists_unwinds ι x` over an algebraically closed field in characteristic 0,
  for some positive ramification index, follows from Puiseux.

This file also computes coefficients and orders of polynomials under substitution.
We then combine local tests for elements of A:
* `reg_of_branch` and `Branch.hasOrder_some`: regularity (integrality over the
  polynomial ring) iff all branches over finite points are bounded. It is enough to check
  unwinding branches over the zeros of d.
* `mem_W_iff_charpoly`: the pole-order filtration is exactly characterized by
  degree bounds for characteristic polynomial coefficients.
  `A.chi a i` is the i-th coefficient as a polynomial (for regular a).
* `Unwinds.initial`: when all branches above a fixed point have order ≥n, their
  n-th coefficients are roots of a monic polynomial with coefficients read from
  the characteristic polynomial.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open LaurentSeries HahnSeries
open Polynomial hiding C expand

variable {k K F : Type} [Field k] [Field K] [Field F]

namespace Cover

variable {L : Line k} (A : Cover L)
  (ι : k →+* K) (x : Option K) (e : ℕ+)

variable {A ι x e}

theorem IsSplitting.unwinds {I : Type} [Fintype I] {b : I → A.Branch ι x e}
    (h : A.IsSplitting b) : A.Unwinds ι x e := by
  rw [Unwinds, ← Fintype.card_congr (Equiv.ofBijective b h.bijective)]
  exact h.card

namespace Branch

variable (p : A.Branch ι x e)

theorem ext {p q : A.Branch ι x e} (h : ∀ a, p.val a = q.val a) : p = q :=
  Subtype.ext (DFunLike.ext _ _ h)

theorem expand_injective (d : ℕ+) :
    Function.Injective (fun p : A.Branch ι x e => p.expand d) := fun _ _ h =>
  ext fun a => LaurentSeries.expand_injective d
    (DFunLike.congr_fun (congrArg Subtype.val h) a)

theorem rescale_bijective (u : Kˣ) (hu) :
    Function.Bijective (fun p : A.Branch ι x e => p.rescale u hu) :=
  (Finite.injective_iff_bijective).mp fun _ _ h =>
    ext fun a => LaurentSeries.rescale_injective u
      (DFunLike.congr_fun (congrArg Subtype.val h) a)

end Branch

theorem splitting_branches_of_injective {I : Type} [Fintype I]
    {b : I → A.Branch ι x e} (hb : Function.Injective b)
    (h : Fintype.card I = A.deg) : A.IsSplitting b :=
  .of_injective (Line.eval₂_coord_ne x e ι L.ne) hb h

namespace Unwinds
variable (h : A.Unwinds ι x e)
include h

theorem splitting_expand (d : ℕ+) :
    A.IsSplitting (fun p : A.Branch ι x e => p.expand d) :=
  splitting_branches_of_injective (Branch.expand_injective d) h

theorem expand (d : ℕ+) : A.Unwinds ι x (d*e) :=
  (h.splitting_expand d).unwinds

theorem of_dvd {d : ℕ+} (hd : e ∣ d) : A.Unwinds ι x d := by
  obtain ⟨c,rfl⟩ := hd
  rw [mul_comm]
  exact h.expand c

end Unwinds

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Frame
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Existence of frames

We prove the splitting theorem surprisingly directly. Use a single fiber at a
finite point x that has not been removed. Evaluation is defined using raw
coordinates of an auxiliary basis (the fiber need not split over k). Lift an
evaluation basis as cheaply as possible for the W filtration. Each section in
W(n) now has its evaluation reproduced by sections of weight at most n;
the difference divides by (t-x) into W(n-1). So these lifts generate, with
the required bounds.
Frames and W spaces are absolute under scalar extension. For that we
descend invariant subspaces under automorphisms of an algebraically closed
extension. In detail, W(n) after base change is a finite-dimensional space,
separated by coordinates in any basis changed from downstairs. It is carried
to itself when these coordinates are moved by automorphisms. A pivot basis
therefore has fixed coordinates; these descend by the characteristic zero
fixed-field theorem.

Main API (in `Cover`):

* `A.frame`, `A.exists_frame_mem`: latter chooses a frame within prescribed
  spanning sets for each W(n). Another construction: `frame_of_specialization`.
* `A.finite_W`, `A.finrank_W_le`.
* `Change.frame`, `Change.span_W`, `Change.isBC_W`, `Change.isChange_reg`.
  For instance `(u.isBC_W n).basis b` base changes a basis of `A.W n`.
* `divide_d`: recognition of d times all sections of a given twist, from
  local orders at all punctures (including infinity).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Module Polynomial
variable {k K E : Type} [Field k] [Field K] [Field E]
  {L : Line k} {M : Line K} {N : Line E}
  {σ : k →+* K} {τ : k →+* E}

namespace Cover
open LaurentSeries

variable {A : Cover L} {a : A}

/-- Divide an element by a polynomial invertible in L.R, testing
vanishing at removed fibers via branches. -/
theorem divide_reg {f : k[X]} (hf : IsUnit (algebraMap k[X] L.R f))
    (hd : (L.d.map σ).Splits)
    (h : ∀ y, L.d.eval₂ σ y = 0 → ∃ e, A.Unwinds σ (some y) e ∧
      ∀ p : A.Branch σ (some y) e,
        HasOrder (p.val a) ((rootMultiplicity y (f.map σ) : ℤ) * e)) :
    ∃ b ∈ A.reg, f • b = a := by
  have hu : IsUnit (algebraMap k[X] A f) := by
    rw [IsScalarTower.algebraMap_apply k[X] L.R A]
    exact hf.map _
  obtain ⟨b,hb⟩ := hu.dvd (a := a)
  refine ⟨b, reg_of_branch hd (fun y hy => ?_), (Algebra.smul_def ..).trans hb.symm⟩
  obtain ⟨e,he,ho⟩ := h y hy
  refine ⟨e,he,fun p => ?_⟩
  specialize ho p
  rw [hb, IsScalarTower.algebraMap_apply k[X] L.R A, _root_.map_mul,
    p.algebraMap_apply] at ho
  exact cancel_order (hf.map _ |>.ne_zero) ho (by rw [Line.order_subst_some, add_zero])

variable [CharZero k]
theorem divide_d {n : ℤ} (hd : (L.d.map σ).Splits)
    (h : ∀ y, L.d.eval₂ σ y = 0 → ∃ e, A.Unwinds σ (some y) e ∧
      ∀ p : A.Branch σ (some y) e,
        HasOrder (p.val a) ((rootMultiplicity y (L.d.map σ) : ℤ) * e))
    {e : ℕ+} (he : A.Unwinds σ none e)
    (hi : ∀ p : A.Branch σ none e, HasOrder (p.val a) (-n * e)) :
    ∃ b ∈ A.W (n - L.d.natDegree), L.d • b = a := by
  obtain ⟨b,hb,rfl⟩ := divide_reg L.d_unit hd h
  exact ⟨b,(smul_W_iff L.ne hb).mp (he.mem_W_iff.mpr ⟨A.reg.smul_mem hb _, hi⟩),rfl⟩

variable [IsAlgClosed k] {x : k} {e : ℕ+}

theorem divide_at_puncture (hx : L.d.eval x = 0) (he : A.Unwinds (.id k) (some x) e)
    (ha : a ∈ A.reg) (h : ∀ p : A.Branch (.id k) (some x) e, HasOrder (p.val a) e) :
    ∃ b ∈ A.reg, (X-C x) • b = a := by
  have hu : IsUnit (algebraMap k[X] L.R (X-C x)) :=
    isUnit_of_dvd_unit (_root_.map_dvd _ (dvd_iff_isRoot.mpr hx)) L.d_unit
  refine divide_reg (σ := RingHom.id k) hu (IsAlgClosed.splits _) fun y hy => ?_
  classical
  rw [Polynomial.map_id, rootMultiplicity_X_sub_C]
  split
  · subst y
    exact ⟨e,he,by simpa using h⟩
  · obtain ⟨d,hd⟩ := A.exists_unwinds (.id k) (some y)
    exact ⟨d,hd,fun p => by simpa using p.hasOrder_some ha⟩

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary Taylor series on étale covers of punctured lines

* `A.taylor p : A.Pt ...` is the ring hom giving the series at a point
  (with respect to the pulled-back coordinate, parameter positive).
* `A.jets a l` gives jets on all sheets at `a`, truncation length `l`.
* `A.hasse n` is the corresponding Hasse derivative on `A`.
* `A.δ` is derivative w.r.t. the coordinate.
* `A.ω` identifies `A` with its Kähler differentials over the base field.

No characteristic assumption needed here.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open scoped Polynomial
open PowerSeries

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {M : Type*} [CommRing M] {ι : k →+* M}

attribute [local instance] etale_poly

section Jets
variable (a : k) (l : ℕ)

theorem jets_apply (x : A) (i) :
    A.jets a l x i = coeff (i.2 : ℕ) (A.taylor i.1.1 x) := rfl

theorem jets_zero_iff (x : A) :
    A.jets a l x = 0 ↔
      ∀ (p : A.Fiber (.id k) a) (n : ℕ), n < l → coeff n (A.taylor p.1 x) = 0 := by
  constructor
  · intro h p n hn
    exact congrFun h (p, ⟨n, hn⟩)
  · intro h
    ext i
    exact h _ _ i.2.2

theorem fiber_taylor_poly (p : A.Fiber (.id k) a) (f : k[X]) :
    A.taylor p.1 (algebraMap _ _ f) = Polynomial.taylor a f := by
  rw [taylor_poly, Polynomial.map_id, p.2]

theorem fiber_taylor_sub (p : A.Fiber (.id k) a) :
    A.taylor p.1 (A.t - algebraMap k A a) = X := by
  rw [map_sub, taylor_t, taylor_algebraMap, p.2, RingHom.id_apply, add_sub_cancel_left]

theorem jets_shift (x : A) (m : ℕ) (i) :
    A.jets a l ((A.t - algebraMap k A a)^m * x) i =
      if m ≤ i.2 then
        A.jets a l x (i.1, ⟨i.2 - m, lt_of_le_of_lt (Nat.sub_le ..) i.2.2⟩)
      else 0 := by
  simp only [jets_apply, map_mul, map_pow, fiber_taylor_sub, coeff_X_pow_mul']

end Jets

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Different
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tame different bounds

At a finite point, a frame evaluates on branches to give a matrix with
regular entries; when all branches defined, we prove its inverse has entries of order >−1. Similarly
at infinity after the frame weight shift. Orders here are relative to the base
coordinate: multiply by the ramification index in Laurent series.

The key is that the reduction of the evaluation matrix modulo the local
base parameter is injective on **constant** vectors by our frame properties.
Averaging rotations then lets us recognize constant terms of regular vectors,
controlling the inverse matrix.

Multiplying the trace-dual basis by d therefore makes it regular at all
finite points, with a controlled twist at infinity. This forces each weight
to be at most deg d.
We apply the results locally at zero to the cusp algebra, in particular
to show integrality of idempotents against any frame. Then we analyze
differentiation: a primitive whose derivative has at most a simple pole
is regular, in a sense normalized to the punctured line. The resulting
dimension count will give a lower bound on the number of independent periods.

* `Frame.traceDual_some`, `Frame.traceDual_none`,
  `Frame.d_traceDual_W`, `Frame.wt_le`
* `Frame.local_order_iff`, `Frame.branch_order_iff`
* `Cusp.evalBranch`, `Frame.order_cusp_iff`, `Frame.mulMat_idempotent`
* `LaurentSeries.euler` log-parameter derivative
* `Branch.euler_apply`, `d_delta_mem`, `smul_delta_mem_iff`,
  `finrank_W_sub`, `irregularity_le`
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open HahnSeries LaurentSeries

namespace LocalBounds
variable {k : Type} [Field k] {e : ℕ+}

private theorem average {u : kˣ} (hu : IsPrimitiveRoot (u : k) (e : ℕ))
    {s : k⸨X⸩} (hs : HasOrder s 0) :
    HasOrder (C ((e : ℕ) * s.coeff 0) -
      ∑ i ∈ Finset.range e, rescale (u^i) s) e := by
  refine hasOrder_iff.mpr fun j hj => ?_
  simp only [coeff_sub, coeff_sum, coeff_rescale]
  rcases lt_trichotomy j 0 with h|rfl|h
  · simp [hs.coeff_eq_zero h, h.ne]
  · simp
  lift j to ℕ using h.le
  have hj' := hu.pow_ne_one_of_pos_of_lt (by omega) (Int.ofNat_lt.mp hj)
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, ← Finset.sum_mul]
  simp_rw [pow_right_comm _ _ j]
  rw [geom_sum_eq hj', pow_right_comm, hu.pow_eq_one]
  simp [show j ≠ 0 by omega]

variable [CharZero k] [IsAlgClosed k] {P I : Type} [Fintype I]
  (B : P → I → k⸨X⸩)
  (hB : ∀ p i, HasOrder (B p i) 0)
  (hrot : ∀ p (u : kˣ), u^(e:ℕ) = 1 → ∃ q, ∀ i, rescale u (B q i) = B p i)
  (hred : ∀ c : I → k, (∀ p, HasOrder (∑ i, C (c i) * B p i) e) → ∀ i, c i = 0)
include hB hrot hred

theorem detect (v : I → k⸨X⸩) (hv : ∀ i, HasOrder (v i) 0)
    (h : ∀ p, HasOrder (∑ i, v i * B p i) e)
    (i : I) : (v i).coeff 0 = 0 := by
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (e:ℕ)
  let u := Units.mk0 x (hx.ne_zero e.ne_zero)
  have hu : IsPrimitiveRoot (u : k) (e : ℕ) := hx
  have hpow : u^(e:ℕ) = 1 := Units.ext (by simp [hu.pow_eq_one])
  refine (mul_eq_zero.mp (hred (fun i => (e:ℕ) * (v i).coeff 0) ?_ i)).resolve_left (by simp)
  intro p
  have ha : HasOrder (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i) e := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine hasOrder_sum fun j _ => ?_
    obtain ⟨q,hq⟩ := hrot p (u^j) (by rw [pow_right_comm, hpow, one_pow])
    simpa only [map_sum, map_mul, hq] using (h q).rescale (u^j)
  rw [← sub_add_cancel (∑ i, C ((e:ℕ) * (v i).coeff 0) * B p i)
    (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i)]
  refine HasOrder.add ?_ ha
  rw [← Finset.sum_sub_distrib]
  refine hasOrder_sum fun i _ => ?_
  rw [← sub_mul]
  exact ((average hu (hv i)).mul (hB p i)).mono (by omega)

theorem bound (v : I → k⸨X⸩) {n : ℤ}
    (h : ∀ p, HasOrder (∑ i, v i * B p i) n) :
    ∀ i, HasOrder (v i) (n + (1-e)) := by
  suffices ∀ m, (∀ i, HasOrder (v i) m) → ∀ i, HasOrder (v i) (n + (1-e)) by
    obtain ⟨m,hm⟩ := exists_forall_hasOrder v
    exact this m hm
  intro m
  induction m using (measure (fun m => (n + (1-e) - m).toNat)).wf.induction with
  | h m ih =>
    intro hm
    rcases le_or_gt (n + (1-e)) m with hm'|hm'
    · exact fun i => (hm i).mono hm'
    have hlt : (n + (1-e) - (m+1)).toNat < (n + (1-e) - m).toNat := by omega
    refine ih (m+1) hlt (fun i => hasOrder_iff.mpr fun j hj => ?_)
    rcases lt_or_eq_of_le (show j ≤ m by omega) with hj'|rfl
    · exact (hm i).coeff_eq_zero hj'
    have hzero := detect B hB hrot hred (fun i => single (-j) 1 * v i)
      (fun i => hasOrder_single_one_mul_iff.mpr (by simpa using hm i)) (by
        intro p
        simp only [mul_assoc, ← Finset.mul_sum, hasOrder_single_one_mul_iff]
        exact (h p).mono (by omega)) i
    simpa only [coeff_single_mul, one_mul, zero_sub, neg_neg] using hzero

end LocalBounds
open Polynomial hiding C expand
variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {I : Type}

theorem Branch.ordinary {x : K} {e : ℕ+}
    (p : A.Branch ι (some x) e)
    (hx : L.d.eval₂ ι x ≠ 0) (a : A) :
    HasOrder (p.val a) 0 := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg a
  have h := p.hasOrder_some hn
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul] at h
  refine cancel_order (mt (L.subst_poly_eq_zero ..).mp (pow_ne_zero _ L.ne)) h ?_
  rw [Line.order_subst_some, rootMultiplicity_eq_zero]
  · simp
  · rw [IsRoot, eval_map, eval₂_pow]
    exact pow_ne_zero _ hx
namespace Frame

variable (F : A.Frame I) {x : Option K} {e : ℕ+}

theorem regular_localEntry (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localEntry p i) 0 := by
  rw [localEntry, hasOrder_single_one_mul_iff]
  cases x with
  | some x => simpa [shift] using p.hasOrder_some (F.mem_reg i)
  | none => simpa [shift] using p.hasOrder_none (F.mem_W i)

theorem rescale_localEntry (p : A.Branch ι x e) (i : I) (u : Kˣ)
    (hu : u^(e:ℕ) = 1) :
    rescale u (F.localEntry p i) =
      F.localEntry (p.rescale u hu) i := by
  rw [localEntry, localEntry, map_mul, rescale_single, zpow_mul', zpow_natCast, hu]
  simp

theorem local_dot [Fintype I] [DecidableEq (A.Branch ι x e)]
    (he : A.Unwinds ι x e) (p q : A.Branch ι x e) :
    ∑ i, F.localDual q i * F.localEntry p i = if p = q then 1 else 0 := by
  rw [← he.isSplitting.dot F.toBasis p q]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localDual, localEntry, mul_mul_mul_comm, single_mul_single, neg_add_cancel, mul_one,
    show single 0 (1:K) = (1:K⸨X⸩) from rfl, one_mul, mul_comm]

private theorem repr_sum [Fintype I] (r : I → L.R) (i : I) :
    F.repr (∑ j, r j • F j) i = r i := by
  classical
  simp [Finsupp.single_apply]
section Closed

variable [CharZero k] [IsAlgClosed k] [Fintype I]

private theorem red_some (x : k) (hx : L.d.eval x = 0)
    (he : A.Unwinds (.id k) (some x) e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) (some x) e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  let a := ∑ j, algebraMap k[X] L.R (Polynomial.C (c j)) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  obtain ⟨b,hb,hba⟩ := divide_at_puncture hx he ha (by
    intro p
    simp only [a, map_sum, Branch.smul, Line.subst_poly, eval₂_C]
    simpa [localEntry,shift] using h p)
  have hpol : Polynomial.C (c i) = (X - Polynomial.C x) * F.coordPoly i b := by
    apply L.injective
    rw [_root_.map_mul, F.algebraMap_coordPoly hb, ← smul_eq_mul, ← Finsupp.smul_apply,
      ← map_smul, IsScalarTower.algebraMap_smul, hba]
    unfold a
    rw [repr_sum]
  simpa using congrArg (eval x) hpol
omit [IsAlgClosed k] in
private theorem red_none
    (he : A.Unwinds (.id k) none e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) none e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  obtain ⟨n,hn⟩ := (Set.finite_range F.wt).bddAbove
  have hn (j) : F.wt j ≤ n := hn ⟨j,rfl⟩
  let f (j) := Polynomial.C (c j) * X ^ (n - F.wt j)
  let a := ∑ j, algebraMap k[X] L.R (f j) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  have hp (p : A.Branch (.id k) none e) :
      p.val a = single (-(n : ℤ)*e) 1 * ∑ j, C (c j) * F.localEntry p j := by
    simp only [a, map_sum, Branch.smul, Line.subst_poly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, localEntry, shift, single_pow, hn, ← mul_assoc, single_mul_single,
      show -(((n : ℤ)-F.wt j)*e) = -((n:ℤ)*e)+F.wt j*e by ring]
  have hw : a ∈ A.W ((n : ℤ)-1) := he.mem_W_iff.mpr ⟨ha,fun p => by
    rw [hp, hasOrder_single_one_mul_iff]
    exact (h p).mono (le_of_eq (by ring))⟩
  have hi := F.mem_W_iff.mp hw i
  unfold a at hi
  rw [F.repr_sum, Line.algebraMap_mem_Bdd] at hi
  by_contra hz
  have hc : Polynomial.C (c i) ≠ 0 := C_ne_zero.mpr hz
  specialize hi (mul_ne_zero hc (pow_ne_zero _ X_ne_zero))
  unfold f at hi
  rw [natDegree_mul hc (pow_ne_zero _ X_ne_zero), natDegree_C, natDegree_X_pow] at hi
  omega
private theorem localDual_closed_split (x : Option k)
    (he : A.Unwinds (.id k) x e) (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have : DecidableEq (A.Branch (.id k) x e) := Classical.typeDecidableEq _
  by_cases hreg : ∃ y, x = some y ∧ L.d.eval y ≠ 0
  · obtain ⟨y,rfl,hy⟩ := hreg
    rw [localDual, hasOrder_single_one_mul_iff]
    exact (p.ordinary hy _).mono (by simp [shift]; have := e.pos; omega)
  rw [← zero_add ((1:ℤ)-e)]
  refine LocalBounds.bound F.localEntry F.regular_localEntry ?_ ?_ (F.localDual p)
    (fun q : A.Branch (.id k) x e => ?_) i
  · intro q u hu
    obtain ⟨r,rfl⟩ := (Branch.rescale_bijective u hu).surjective q
    exact ⟨r,fun _ => F.rescale_localEntry ..⟩
  · cases x with
    | none => exact F.red_none he
    | some x => exact F.red_some x (by_contra fun h => hreg ⟨x,rfl,h⟩) he
  · rw [F.local_dot he]
    split
    · exact hasOrder_one
    · exact hasOrder_zero _

omit [CharZero k] [IsAlgClosed k] in
theorem hasOrder_of_expand_strict {d : ℕ+} {n : ℤ} {s : k⸨X⸩}
    (h : HasOrder (expand d s) (d*n + 1)) :
    HasOrder s (n+1) := by
  refine hasOrder_iff.mpr fun j hj => ?_
  rw [← coeff_expand_mul d]
  exact h.coeff_eq_zero (Int.lt_add_one_iff.mpr
    (mul_le_mul_of_nonneg_left (by omega) (by positivity)))

private theorem localDual_closed {x : Option k}
    (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  obtain ⟨d,hd⟩ := A.exists_unwinds (.id k) x
  rw [show (1:ℤ)-e = - (e:ℤ)+1 by ring]
  apply hasOrder_of_expand_strict (d := d)
  have hh := F.localDual_closed_split x (hd.of_dvd (dvd_mul_right d e)) (p.expand d) i
  simpa [localDual, mul_assoc, mul_left_comm, sub_eq_add_neg, add_comm] using hh

end Closed
variable [CharZero k]

theorem bound_localDual (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have := F.finiteIndex
  let := Fintype.ofFinite I
  let g := algebraMap K (AlgebraicClosure K)
  let u := A.change (g.comp ι)
  have := charZero_of_injective_ringHom (g.comp ι).injective
  rw [← hasOrder_mapHom_iff g.injective]
  have hh := (u.frame F).localDual_closed
    ((u.branch (.id _) _ _).symm (p.map g)) i
  have he : (u.frame F).shift (x.map g) i = F.shift x i := by
    cases x <;> rfl
  rw [localDual, he, u.frame_toBasis, u.traceDual, u.basis_apply,
    u.branch_symm_apply, Branch.map_apply] at hh
  rwa [localDual, map_mul, mapHom_single, map_one]

theorem traceDual_some {x : K} (p : A.Branch ι (some x) e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (1-e) := by
  simpa [localDual,shift] using F.bound_localDual p i

theorem traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (((F.wt i : ℤ)-1)*e + 1) := by
  have h := F.bound_localDual p i
  rw [localDual, hasOrder_single_one_mul_iff, shift] at h
  exact h.mono (le_of_eq (by ring))

theorem d_traceDual_reg (i : I) :
    L.d • A.traceDual F.toBasis i ∈ A.reg := by
  let g := algebraMap k (AlgebraicClosure k)
  refine reg_of_branch (ι := g) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds g (some y)
  refine ⟨e,he,fun p => ?_⟩
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  refine ((hasOrder_order _).mul (F.traceDual_some p i)).mono ?_
  have h : 1 ≤ rootMultiplicity y (L.d.map g) :=
    (rootMultiplicity_pos (Polynomial.map_ne_zero L.ne)).mpr
      (by rw [IsRoot, eval_map]; exact hy)
  have := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (show 0 ≤ (e : ℤ) by positivity)
  rw [Line.order_subst_some]
  omega

theorem d_traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (L.d • A.traceDual F.toBasis i))
      (-((L.d.natDegree : ℤ)+1-F.wt i)*e + 1) := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  exact ((hasOrder_order _).mul (F.traceDual_none p i)).mono (le_of_eq (by
    rw [Line.order_subst_none]; ring))

theorem d_traceDual_W (i : I) :
    L.d • A.traceDual F.toBasis i ∈ A.W ((L.d.natDegree : ℤ)+1-F.wt i) :=
  Cover.mem_W_iff.mpr ⟨F.d_traceDual_reg i,
    fun _ _ _ _ p => (F.d_traceDual_none p i).mono (by omega)⟩

theorem wt_le (i : I) : F.wt i ≤ L.d.natDegree := by
  by_contra! h
  obtain ⟨e,he⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) none
  have hh : 0 ≤ -((L.d.natDegree : ℤ)+1-F.wt i)*e :=
    mul_nonneg (by omega) (by positivity)
  have hz := he.zero (F.d_traceDual_reg i)
    (fun p => (F.d_traceDual_none p i).mono (by omega))
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R] at hz
  exact (A.traceDual F.toBasis).ne_zero i
    (L.d_unit.smul_left_cancel.mp (hz.trans (smul_zero _).symm))

end Frame
open TensorProduct Module

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_TracePoly
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trace of sections on a finite cover

Trace on `A` of an integral element is a polynomial (integrality over k[X]).
With a frame, this is immediate from coordinates. Here we record API using that argument.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover

open Polynomial Module

variable {k : Type} [Field k] {L : Line k} (A : Cover L)

namespace Frame

variable {A} {ι : Type} (F : A.Frame ι)

include F

theorem trace_mem {u : A} {n : ℤ} (hu : u ∈ A.W n) : Algebra.trace L.R A u ∈ L.Bdd n := by
  classical
  have := F.finiteIndex
  let := Fintype.ofFinite ι
  rw [Algebra.trace_eq_matrix_trace F.toBasis]
  apply (L.Bdd n).sum_mem
  intro i _
  simpa [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply] using F.mem_W_iff.mp (mul_mem_W hu (F.mem_W i)) i

theorem algebraMap_tracePoly {u : A} (hu : u ∈ A.reg) :
    algebraMap k[X] L.R (A.tracePoly u) = Algebra.trace L.R A u := by
  obtain ⟨_, hn⟩ := F.mem_reg_iff_exists_mem_W.mp hu
  exact L.algebraMap_poly (F.trace_mem hn)

theorem tracePoly_degree {u : A} {n : ℤ} (hu : u ∈ A.W n) (h : A.tracePoly u ≠ 0) :
    ((A.tracePoly u).natDegree : ℤ) ≤ n :=
  L.poly_degree (F.trace_mem hu) h

variable {R : Type*} [CommRing R] {σ : k →+* R}

theorem eval₂_tracePoly (p : Sol σ L.R) {u : A} (hu : u ∈ A.reg) :
    (A.tracePoly u).eval₂ σ (p L.t) = p (Algebra.trace L.R A u) := by
  rw [← L.sol_poly, F.algebraMap_tracePoly hu]

end Frame
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_TraceSplit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trace-polynomial identities over split fibers
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover

open Polynomial Module

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : Type}
variable {R : Type} [CommRing R] {σ : k →+* R} {z : R}
variable {I : Type} [Fintype I]

theorem IsSplitting.eval₂_tracePoly {x : I → A.Fiber σ z} (h : A.IsSplitting x)
    (F : A.Frame ι) {u : A} (hu : u ∈ A.reg) :
    (A.tracePoly u).eval₂ σ z = ∑ i, (x i).1 u := by
  rw [← h.trace, ← F.eval₂_tracePoly _ hu]
  simp

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_TaylorSplit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor expansion of a splitting and trace identities
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover

open scoped Polynomial
open PowerSeries

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : Type}
variable {R : Type} [CommRing R] {σ : k →+* R} {z : R}
variable {I : Type} [Fintype I]

namespace IsSplitting
variable {x : I → A.Fiber σ z} (h : A.IsSplitting x)
include h

variable [Nontrivial R]

theorem taylor : A.IsSplitting (fun i => fiberTaylor (x i)) := by
  classical
  have hz : IsUnit (L.d.eval₂ (C.comp σ) (C z + X)) := by
    rw [isUnit_iff_constantCoeff, Polynomial.hom_eval₂, ← RingHom.comp_assoc]
    simpa using h.good
  let b := (Module.finBasisOfFinrankEq L.R A h.card.symm).reindex (Fintype.equivFin I).symm
  rw [iff_isUnit_det b hz, isUnit_iff_constantCoeff, RingHom.map_det]
  convert (iff_isUnit_det b h.good).mp h using 2
  all_goals try with_reducible_and_instances rfl
  ext i j
  exact A.constantCoeff_taylor _ _

end IsSplitting

theorem coe_taylor_map (f : k[X]) :
    (Polynomial.taylor z (f.map σ) : R⟦X⟧) = f.eval₂ (C.comp σ) (C z + X) := by
  suffices Polynomial.coeToPowerSeries.ringHom.comp ((Polynomial.taylorAlgHom z).toRingHom.comp
      (Polynomial.mapRingHom σ)) = Polynomial.eval₂RingHom (C.comp σ) (C z + X) from
    DFunLike.congr_fun this f
  apply Polynomial.ringHom_ext <;> simp [add_comm]

namespace IsSplitting
variable {x : I → A.Fiber σ z} (h : A.IsSplitting x)
variable [Nontrivial R]
include h

/-- More flexible than `tracePoly_taylor`: the element need not be integral. -/
theorem trace_taylor_poly {u : A} {f : k[X]}
    (hf : algebraMap k[X] L.R f = Algebra.trace L.R A u) :
    (Polynomial.taylor z (f.map σ) : R⟦X⟧) =
      ∑ i, A.taylor (x i).1 u := by
  have := h.taylor.trace u
  rw [← hf, L.sol_poly, L.eval_t, ← coe_taylor_map] at this
  exact this

theorem coordPoly_taylor (F : A.Frame ι)
    {u : A} (hu : u ∈ A.reg) (j : ι) :
    (Polynomial.taylor z ((F.coordPoly j u).map σ) : R⟦X⟧) =
      ∑ i, A.taylor (x i).1 u * A.taylor (x i).1 (A.traceDual F.toBasis j) := by
  simp_rw [← map_mul]
  apply h.trace_taylor_poly
  rw [A.trace_traceDual, F.algebraMap_coordPoly hu]

end IsSplitting

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_Wjets
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restriction to ordinary jets of sections
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover

open Polynomial Module

variable {k : Type} [Field k] {L : Line k} {A : Cover L}
variable {m n : ℤ} {u : A}

section scalar
variable (A)

theorem mul_poly_injective {f : k[X]} (hne : f ≠ 0) :
    Function.Injective ((algebraMap k[X] A f) * ·) := by
  rw [IsScalarTower.algebraMap_apply k[X] L.R A]
  simp_rw [← Algebra.smul_def]
  exact smul_right_injective A ((map_ne_zero_iff _ L.injective).mpr hne)

theorem Wpoly_injective {f : k[X]} (hf : f.natDegree + m ≤ n)
    (hne : f ≠ 0) :
    Function.Injective (A.Wpoly m n f hf) :=
  fun _ _ h => Subtype.ext <| A.mul_poly_injective hne (congrArg Subtype.val h)

theorem algebraMap_shift (c : k) (l : ℕ) :
    algebraMap k[X] A ((X - C c)^l) =
      (A.t - algebraMap k A c)^l := by
  rw [map_pow, map_sub, ← t_eq, ← algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

theorem shift_mem (c : k) (l : ℕ) :
    (A.t - algebraMap k A c)^l ∈ A.W l := by
  rw [← A.algebraMap_shift]
  exact A.polynomial_mem_W (fun _ => by simp)

@[simp] theorem Wshift_val (c : k) (l : ℕ) (hlt : l + m ≤ n)
    (u : A.W m) :
    (A.Wshift c l hlt u : A) = (A.t - algebraMap k A c)^l * (u : A) := by
  rw [Wshift, Wpoly_val, algebraMap_shift]

theorem Wshift_injective (c : k) (l : ℕ) (hlt : l + m ≤ n) :
    Function.Injective (A.Wshift c l hlt) :=
  A.Wpoly_injective _ (pow_ne_zero l (X_sub_C_ne_zero _))

end scalar

theorem Wjets_apply (c : k) (l : ℕ) (x : A.W m) :
    A.Wjets m c l x = A.jets c l x := rfl

variable {ι : Type} {c : k} {l : ℕ}

theorem jets_shift_zero (c : k) (l : ℕ) (u : A) :
    A.jets c l ((A.t - algebraMap k A c)^l * u) = 0 := by
  ext i
  rw [jets_shift, ite_eq_right (not_le.mpr i.2.isLt)]
  rfl

namespace Frame
variable (F : A.Frame ι) (hs : A.IsSplitting (fun p : A.Fiber (.id k) c => p))
include hs

theorem dvd_coordPoly_of_jets_zero (hu : u ∈ A.reg) (hz : A.jets c l u = 0) (i : ι) :
    (X - C c)^l ∣ F.coordPoly i u := by
  have hd : PowerSeries.X ^ l ∣ (Polynomial.taylor c (F.coordPoly i u) : PowerSeries k) := by
    rw [← Polynomial.map_id (p := F.coordPoly i u), hs.coordPoly_taylor F hu]
    exact Finset.dvd_sum (fun p _ => dvd_mul_of_dvd_left
      (PowerSeries.X_pow_dvd_iff.mpr ((A.jets_zero_iff ..).mp hz p)) _)
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  simpa [taylor_apply] using PowerSeries.X_pow_dvd_iff.mp hd
include F

theorem jets_zero_iff (hu : u ∈ A.W m) :
    A.jets c l u = 0 ↔
      ∃ v ∈ A.W (m - l), u = (A.t - algebraMap k A c)^l * v := by
  constructor
  · intro hz
    have := F.finiteIndex
    let := Fintype.ofFinite ι
    choose f hf using F.dvd_coordPoly_of_jets_zero hs hu.1 hz
    let v := ∑ i, f i • F i
    have hv : v ∈ A.reg :=
      A.reg.sum_mem (fun i _ => A.reg.smul_mem (F.mem_reg i) _)
    have h : algebraMap k[X] A ((X - C c)^l) * v = u := by
      simp only [v, ← Algebra.smul_def, Finset.smul_sum, smul_smul, ← hf]
      exact F.sum_coordPoly hu.1
    refine ⟨v, ?_, (A.algebraMap_shift c l ▸ h.symm)⟩
    have := (F.mul_mem_W_iff (pow_ne_zero l (X_sub_C_ne_zero c)) hv).mp (h.symm ▸ hu)
    simpa using this
  · rintro ⟨v, _, rfl⟩; exact jets_shift_zero ..

theorem zero_of_jets_zero (hlt : m < l) (hu : u ∈ A.W m) (hz : A.jets c l u = 0) :
    u = 0 := by
  obtain ⟨v, hv, rfl⟩ := (F.jets_zero_iff hs hu).mp hz
  rw [F.W_neg (by omega), Submodule.mem_bot] at hv
  rw [hv, mul_zero]

theorem Wjets_injective (hlt : m < l) :
    Function.Injective (A.Wjets m c l) :=
  (injective_iff_map_eq_zero _).mpr fun x hx =>
    Subtype.ext (F.zero_of_jets_zero hs hlt x.property hx)

theorem ker_Wjets (he : l + n = m) :
    LinearMap.ker (A.Wjets m c l) =
      LinearMap.range (A.Wshift c l he.le) := by
  ext x : 1
  rw [LinearMap.mem_ker, Wjets_apply, F.jets_zero_iff hs x.property,
    show m - l = n by omega, LinearMap.mem_range]
  simp only [Subtype.ext_iff, Wshift_val, Subtype.exists]
  simp [eq_comm]

theorem finrank_range_Wjets (m : ℤ) (l : ℕ) :
    finrank k (LinearMap.range (A.Wjets m c l)) + finrank k (A.W (m - l)) =
      finrank k (A.W m) := by
  have := F.finite_W m
  have := (A.Wjets m c l).finrank_range_add_finrank_ker
  rwa [F.ker_Wjets hs (n := m - l) (by omega),
    LinearMap.finrank_range_of_inj (A.Wshift_injective ..)] at this

omit hs in
theorem finrank_add_deg (hlt : ∀ i, (F.wt i : ℤ) + l ≤ m + 1) :
    finrank k (A.W (m - l)) + A.deg * l = finrank k (A.W m) := by
  have := F.finiteIndex
  let := Fintype.ofFinite ι
  have e : A.deg * l = ∑ _i : ι, l := by
    simp [deg, finrank_eq_card_basis F.toBasis]
  rw [F.finrank_W, F.finrank_W, e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  specialize hlt i
  omega

theorem Wjets_surjective (hlt : ∀ i, (F.wt i : ℤ) + l ≤ m + 1) :
    Function.Surjective (A.Wjets m c l) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, hs.card]
  have := F.finrank_add_deg hlt
  have := F.finrank_range_Wjets hs m l
  omega

end Frame
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_LocalJet
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Annihilator of a window of section jets

The annihilator of the window W_{m−1}, jets through m, under the
"residue pairing" (coefficient of degree m) can be described explicitly.
It consists of jets of sections of the dual normalization of twist 0,
identified by trace. These dual sections need not lie in the normalization,
but after multiplication by the boundary polynomial they do.

As a consequence, given f in W_{m+j−1}, its jet tail (j through j+m),
modulo that window, can be expressed from its first j jets using
the above dual sections.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Cover PowerSeries
open scoped Polynomial

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {c : k}

theorem jet_apply (p : Sheet A c) (i : ℕ) (f : A) :
    jet p i f = coeff i (A.taylor p.val f) := rfl

theorem jet_shift (p : Sheet A c) (i j : ℕ) (f : A) :
    jet p i ((A.t - algebraMap k A c)^j * f) =
      if j ≤ i then jet p (i-j) f else 0 := by
  simp only [jet_apply, map_mul, map_pow, A.fiber_taylor_sub, coeff_X_pow_mul']

section Formula

variable {ι : Type} [Fintype ι] (F : A.Frame ι) (r : ι → k[X])

theorem witness_sum (hd : ∀ i,
      L.d • A.traceDual F.toBasis i ∈ A.W (D L - (F.wt i : ℤ)))
    (hr : ∀ i, (r i).natDegree ≤ F.wt i) :
    Witness (∑ i, r i • A.traceDual F.toBasis i) where
  clear := by
    rw [Finset.smul_sum]
    refine (A.W _).sum_mem (fun i _ => ?_)
    rw [smul_comm, Algebra.smul_def]
    exact A.W_mono (show F.wt i + (D L - (F.wt i : ℤ)) ≤ D L by omega)
      (mul_mem_W (A.polynomial_mem_W (fun _ => by exact_mod_cast hr i)) (hd i))
  test {f n} hf := by
    rw [Finset.mul_sum, map_sum]
    refine (L.Bdd _).sum_mem (fun i _ => ?_)
    rw [mul_smul_comm, ← IsScalarTower.algebraMap_smul (R := k[X]) L.R,
      map_smul, smul_eq_mul, trace_traceDual]
    exact L.Bdd_mono (show F.wt i + (n - F.wt i) ≤ n by omega)
      (L.mul_mem_Bdd
        (L.algebraMap_mem_Bdd.mpr (fun _ => by exact_mod_cast hr i))
        (F.mem_W_iff.mp hf i))

private theorem reconstruct (hs : Ordinary A c)
    (z : Sheet A c → k⟦X⟧) (p : Sheet A c) :
    ∑ i, (∑ q : Sheet A c, z q * A.taylor q.1 (F i)) *
      A.taylor p.1 (A.traceDual F.toBasis i) = z p := by
  classical
  have h (q : Sheet A c) :
      ∑ i, A.taylor q.1 (F i) * A.taylor p.1 (A.traceDual F.toBasis i) =
        if q = p then 1 else 0 :=
    hs.taylor.dot F.toBasis q p
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h]
  simp

end Formula

/-- The dual window given a collection of series killing the section window
under the residue pairing. -/
theorem witnesses (hs : Ordinary A c) (hF : Framed A)
    {m : ℕ} {z : Sheet A c → k⟦X⟧}
    (h : ∀ f ∈ A.W (m - 1 : ℤ),
      coeff m (∑ p, z p * A.taylor p.1 f) = 0) :
    ∃ g : A, Witness g ∧ ∀ p i, i ≤ m → jet p i g = coeff i (z p) := by
  obtain ⟨F, _, hd⟩ := hF
  let b (i : Fin A.deg) := ∑ p, z p * A.taylor p.1 (F i)
  let r (i : Fin A.deg) := Polynomial.taylor (-c) (trunc (m+1) (b i))
  refine ⟨_, witness_sum F r hd ?_, ?_⟩
  · intro i
    rw [Polynomial.natDegree_taylor, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_trunc]
    split
    · have e := h _ (A.W_mono (by omega)
        (mul_mem_W (A.shift_mem c (m-n)) (F.mem_W i)))
      simp_rw [map_mul, map_pow, A.fiber_taylor_sub,
        mul_left_comm (z _) (X ^ _), ← Finset.mul_sum] at e
      rwa [coeff_X_pow_mul', ite_eq_left (by omega), show m-(m-n) = n by omega] at e
    · rfl
  · intro p j hj
    rw [← reconstruct F hs z p, jet_apply, ← sub_eq_zero, ← map_sub]
    refine (X_pow_dvd_iff (n := m+1)).mp ?_ j (by omega)
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun i _ => ?_)
    rw [Algebra.smul_def, map_mul, ← sub_mul, fiber_taylor_poly]
    apply dvd_mul_of_dvd_left
    change X ^ (m+1) ∣ (Polynomial.taylor c (r i) : k⟦X⟧) - b i
    refine X_pow_dvd_iff.mpr (fun k hk => ?_)
    simp [r, Polynomial.taylor_taylor, coeff_trunc, hk]

theorem Witness.zero_coeff (hs : Ordinary A c) {g : A} (hg : Witness g)
    {f : A} {n : ℕ} (hf : f ∈ A.W (n - 1 : ℤ)) :
    coeff n (∑ p : Sheet A c, A.taylor p.1 f * A.taylor p.1 g) = 0 := by
  obtain ⟨r, hr, e⟩ := L.mem_Bdd.mp (hg.test hf)
  simp_rw [← map_mul]
  rw [← hs.trace_taylor_poly e, Polynomial.map_id, Polynomial.coeff_coe]
  by_cases hz : r = 0
  · simp [hz]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Polynomial.natDegree_taylor]
  specialize hr hz
  omega

private theorem coeff_mul_split (f g : k⟦X⟧) (m j : ℕ) :
    coeff (j+m) (f*g) =
      (∑ i : Fin j, coeff (j+m-i.val) g * coeff i.val f) +
        (∑ i : Fin (m+1), coeff (m-i.val) g * coeff (j+i.val) f) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show (j+m).succ = j+(m+1) from rfl, Finset.sum_range_add _ j (m+1), ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  simp [mul_comm, show ∀ i, j+m-(j+i) = m-i by omega]

/-- Action of a dual row on the tail determined by the head. -/
theorem Witness.pair (hs : Ordinary A c) {g : A} (hg : Witness g)
    {m j : ℕ} {f : A} (hf : f ∈ A.W (m - 1 + (j : ℤ))) :
    row c m g ⬝ᵥ tail c (m+1) j f =
      -∑ i : J A c j, jet i.1 (j + m - i.2.val) g * A.jets c j f i := by
  have h := hg.zero_coeff hs (n := j + m)
    (A.W_mono (by omega) hf)
  simp_rw [map_sum, coeff_mul_split, Finset.sum_add_distrib] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact h

/-- Representation of any window-annihilating row by a dual section. -/
theorem witness_row (hs : Ordinary A c) (hF : Framed A)
    {m : ℕ} (r : J A c (m+1) → k)
    (h : ∀ f ∈ A.W (m - 1 : ℤ), r ⬝ᵥ A.jets c (m+1) f = 0) :
    ∃ g : A, Witness g ∧ row c m g = r := by
  let z (p : Sheet A c) :=
    mk (fun n => r (p, ⟨m-n, by omega⟩))
  have hz (p : Sheet A c) (i : Fin (m+1)) :
      coeff (m-i.val) (z p) = r (p, i) := by
    rw [coeff_mk]
    congr
    omega
  obtain ⟨g, hg, e⟩ := witnesses hs hF (m := m) (z := z) (by
    intro f hf
    rw [map_sum, ← h f hf, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [mul_comm]
    simpa [hz, jets_apply] using coeff_mul_split (A.taylor p.1 f) (z p) m 0)
  refine ⟨g, hg, ?_⟩
  funext ⟨p, i⟩
  exact (e p _ (Nat.sub_le m i.val)).trans (hz p i)

end RCost
end OAI.NumberTheory.Transcendence.Curves

/-!
## A local loss budget and growth of a dual jet window
-/

namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost

open Cover PowerSeries

variable {k : Type} [Field k]

variable {α : AbsoluteValue k ℝ} {N : ℕ} {r M : ℝ}

namespace Carry
variable (h : Carry α N r)
include h

theorem nonneg : 0 ≤ r := zero_le_one.trans h.one

theorem mono {N' : ℕ} {r' : ℝ} (hN : N' ≤ N) (hr : r ≤ r') :
    Carry α N' r' :=
  ⟨h.one.trans hr, h.size.imp_right (fun h => (Nat.cast_le.mpr hN).trans (h.trans hr))⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → k} (hs : s.card ≤ N)
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, α (f i) ≤ M) :
    α (∑ i ∈ s, f i) ≤ r*M := by
  rcases h.size with hv | hN
  · refine le_trans ?_ (le_mul_of_one_le_left hM h.one)
    rcases Finset.eq_empty_or_nonempty s with rfl | ht
    · simpa using hM
    exact (hv.apply_sum_le_sup ht).trans (Finset.sup'_le _ _ hf)
  · refine (α.sum_le s f).trans ((Finset.sum_le_sum hf).trans ?_)
    simpa using mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hs).trans hN) hM

theorem add {x y : k} (hN : 2 ≤ N) (hx : α x ≤ M) (hy : α y ≤ M) :
    α (x + y) ≤ r*M := by
  simpa using h.sum (f := ![x,y]) (s := Finset.univ) (by simpa using hN)
    ((α.nonneg _).trans hx) (by intro i _; fin_cases i <;> assumption)

theorem sub {x y : k} (hN : 2 ≤ N) (hx : α x ≤ M) (hy : α y ≤ M) :
    α (x - y) ≤ r*M := by
  rw [sub_eq_add_neg]
  exact h.add hN hx (by rwa [α.map_neg])

end Carry

variable {l : ℕ}

namespace ShortPS

theorem mono {l' : ℕ} {M' : ℝ} {f : k⟦X⟧} (hf : ShortPS α l f M)
    (hl : l' ≤ l) (hM : M ≤ M') : ShortPS α l' f M' :=
  fun i hi => (hf i (hi.trans_le hl)).trans hM

theorem mul {f g : k⟦X⟧} {m : ℝ}
    (hf : ShortPS α l f m) (hg : ShortPS α l g M) (h : Carry α N r) (hl : l ≤ N) :
    ShortPS α l (f*g) (r*(m*M)) := by
  intro i hi
  have hm := (α.nonneg _).trans (hf i hi)
  have hM := (α.nonneg _).trans (hg i hi)
  rw [coeff_mul]
  apply h.sum (by simpa using (Nat.succ_le_of_lt (hi.trans_le hl))) (by positivity)
  rintro ⟨a,b⟩ hab
  have : a+b = i := by simpa using hab
  rw [map_mul]
  exact mul_le_mul (hf a (by omega)) (hg b (by omega)) (α.nonneg _) hm

end ShortPS

variable {L : Line k} {A : Cover L} {c : k} {f : A}

namespace ShortJet

theorem mono {l' : ℕ} {M' : ℝ} (hf : ShortJet α c l f M)
    (hl : l' ≤ l) (hM : M ≤ M') : ShortJet α c l' f M' :=
  fun p i hi => (hf p i (hi.trans_le hl)).trans hM

theorem jets (hf : ShortJet α c l f M) (i : J A c l) :
    α (A.jets c l f i) ≤ M :=
  hf i.1 _ i.2.isLt

theorem of_jets (hf : ∀ i, α (A.jets c l f i) ≤ M) : ShortJet α c l f M :=
  fun p i hi => hf (p, ⟨i, hi⟩)

theorem of_row {m : ℕ} (hf : ∀ i, α (row c m f i) ≤ M) : ShortJet α c (m+1) f M := by
  intro p i hi
  rw [← show m - (m-i) = i by omega]
  exact hf (p, ⟨m-i, by omega⟩)

theorem ps (hf : ShortJet α c l f M) (p : Sheet A c) :
    ShortPS α l (A.taylor p.1 f) M :=
  hf p

theorem shift {l' : ℕ} (hf : ShortJet α c l f M) (hM : 0 ≤ M) (j : ℕ)
    (hl : l' ≤ j + l) :
    ShortJet α c l' ((A.t - algebraMap k A c)^j * f) M := by
  intro p i hi
  rw [jet_shift]
  split
  · exact hf p _ (by omega)
  · simpa

theorem of_shift {l' : ℕ} {j : ℕ}
    (hf : ShortJet α c l ((A.t - algebraMap k A c)^j * f) M)
    (hl : j + l' ≤ l) : ShortJet α c l' f M := by
  intro p i hi
  simpa [jet_shift] using hf p (i+j) (by omega)

end ShortJet

theorem taylor_boundary (p : Sheet A c) (a : k) (f : A) :
    A.taylor p.1 (a • L.d • f) = boundary L c a * A.taylor p.1 f := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
    taylor_algebraMap, fiber_taylor_poly, RingHom.id_apply, ← mul_assoc]
  rfl

namespace Boundary
variable {a : k} (hb : Boundary α L c a l r)
include hb

theorem mono {l' : ℕ} {r' : ℝ} (hl : l' ≤ l) (hr : r ≤ r') :
    Boundary α L c a l' r' :=
  ⟨hb.unit, hb.short.mono hl hr, hb.inv.mono hl hr⟩

theorem forward (h : Carry α N r) (hl : l ≤ N) (hf : ShortJet α c l f M) :
    ShortJet α c l (a • L.d • f) (r*(r*M)) := by
  intro p i hi
  rw [jet_apply, taylor_boundary]
  exact hb.short.mul (hf.ps p) h hl i hi

theorem backward (h : Carry α N r) (hl : l ≤ N) (hf : ShortJet α c l (a • L.d • f) M) :
    ShortJet α c l f (r*(r*M)) := by
  intro p i hi
  have := hb.inv.mul (hf.ps p) h hl i hi
  rwa [taylor_boundary, ← mul_assoc, PowerSeries.inv_mul_cancel _ (hb.unit.map constantCoeff).ne_zero,
    one_mul] at this

end Boundary

namespace Local
variable (h : Local α A c l r)
include h

theorem one : 1 ≤ r := h.carry.one

theorem nonneg : 0 ≤ r := h.carry.nonneg

theorem carry_l : Carry α l r :=
  h.carry.mono (by rw [Nat.mul_add, Nat.mul_one]; omega) le_rfl

theorem carry_j {j : ℕ} (hj : j ≤ l) :
    Carry α (Fintype.card (J A c j)) r := by
  refine h.carry.mono ?_ le_rfl
  rw [Fintype.card_prod, Fintype.card_fin, h.ord.card, Nat.mul_comm]
  exact Nat.mul_le_mul hj (by omega)

theorem witness (hl : D L < l) {g : A} (hg : Witness g) (hM : 0 ≤ M)
    (hs : ShortJet α c (D L + 1) g M) :
    ShortJet α c l g (r^5*M) := by
  obtain ⟨a, hb⟩ := h.boundary
  have := (hb.mono hl le_rfl).forward h.carry_l hl hs
  have hr := h.nonneg
  have := h.grow hl ((A.W _).smul_mem _ hg.clear) (by positivity) this
  exact (hb.backward h.carry_l le_rfl this).mono le_rfl (by apply le_of_eq; ring)

/-- Tail estimate, in dual form. If the first j jet vectors are small,
the next m+1 jets are close to the window for W_{m-1}. -/
theorem dual_tail {m j : ℕ} (hm : D L ≤ m) (hl : j + m < l)
    (hf : f ∈ A.W (m - 1 + (j : ℤ))) (hM : 0 ≤ M) (hs : ShortJet α c j f M)
    {t : J A c (m+1) → k}
    (ht : ∀ x ∈ A.W (m-1 : ℤ), t ⬝ᵥ A.jets c (m+1) x = 0)
    (hb : ∀ i, α (t i) ≤ 1) :
    α (t ⬝ᵥ tail c (m+1) j f) ≤ r^6*M := by
  obtain ⟨g, hg, rfl⟩ := witness_row h.ord h.frame t ht
  have hgs : ShortJet α c l g (r^5) := by
    simpa only [mul_one] using h.witness (by omega) hg zero_le_one
      ((ShortJet.of_row hb).mono (Nat.succ_le_succ hm) le_rfl)
  rw [hg.pair h.ord hf, α.map_neg, show r^6*M = r*(r^5*M) by ring]
  have hr := h.nonneg
  refine (h.carry_j (j := j) (by omega)).sum (by simp) (by positivity)
    (fun i _ => ?_)
  rw [map_mul]
  exact mul_le_mul (hgs _ _ (by omega)) (hs.jets i) (α.nonneg _) (by positivity)

end Local
end RCost
end OAI.NumberTheory.Transcendence.Curves

/-!
## Boundary Taylor bounds on puncture-free disks
-/

/-!
## Retractions and lifts
-/

namespace OAI.NumberTheory.Transcendence.Curves.RCost

open Cover
open scoped Classical

section Retraction

variable {k V I : Type} [Field k] [AddCommGroup V] [Module k V]

namespace Retraction

theorem exists_of_injective [Finite I] (α : AbsoluteValue k ℝ) (f : V →ₗ[k] (I → k))
    (hf : Function.Injective f) : Nonempty (Retraction α f) := by
  obtain ⟨p, hp, hb, hd⟩ := Arith.Gauge.exists_retraction α f hf
  exact ⟨p, hp, hb, hd⟩

variable {α : AbsoluteValue k ℝ} {f : V →ₗ[k] (I → k)} (p : Retraction α f)

variable [Fintype I]

theorem mul (x : I → k) (i : I) :
    p.mat i ⬝ᵥ x = f (p.back x) i := by
  conv_rhs => rw [show x = ∑ j, x j • Pi.single j (1:k) by
    ext; simp [Finset.sum_apply, Pi.single_apply]]
  simp [Finset.sum_apply, mat, dotProduct, mul_comm]

theorem diff_mul (x : I → k) (i : I) :
    p.diffMat i ⬝ᵥ x = x i - f (p.back x) i := by
  rw [← p.mul]
  simp [diffMat, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem kill (x : V) (i : I) :
    p.diffMat i ⬝ᵥ f x = 0 := by
  rw [p.diff_mul, p.left, sub_self]

theorem error_le {x y : I → k} {r M : ℝ}
    (h : Carry α (Fintype.card I) r) (hM : 0 ≤ M)
    (hy : ∀ i, α (x i - y i) ≤ M) (i : I) :
    α (f (p.back x) i - f (p.back y) i) ≤ r*M := by
  rw [← p.mul, ← p.mul, ← dotProduct_sub, dotProduct]
  apply h.sum (by simp) hM
  intro j _
  rw [map_mul]
  exact (mul_le_of_le_one_left (α.nonneg _) (p.bound j i)).trans (hy j)

end Retraction
end Retraction

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {c : k}

theorem Framed.window_injective (hF : Framed A) (hs : Ordinary A c) (m : ℕ) :
    Function.Injective (window A c m) := by
  obtain ⟨F, _⟩ := hF
  exact F.Wjets_injective hs (by omega)

namespace Local
variable {α : AbsoluteValue k ℝ} {l m j : ℕ} {r M : ℝ}
variable (h : Local α A c l r)
include h

theorem tail_error (p : Retraction α (window A c m)) (hm : D L ≤ m) (hl : j + m < l)
    {f : A} (hf : f ∈ A.W (m - 1 + (j : ℤ))) (hM : 0 ≤ M) (hs : ShortJet α c j f M)
    (i : J A c (m+1)) :
    α (tail c (m+1) j f i - window A c m (p.back (tail c (m+1) j f)) i) ≤ r^6*M := by
  rw [← p.diff_mul]
  exact h.dual_tail hm hl hf hM hs (fun x hx => p.kill ⟨x, hx⟩ i) (fun k => p.diff k i)

private theorem lift_core (p : Retraction α (window A c m))
    (hm : D L ≤ m) (hl : j + m < l)
    (y : J A c j → k) (hM : 0 ≤ M) (hy : ∀ i, α (y i) ≤ M) :
    ∃ x ∈ A.W (m - 1 + (j : ℤ)), A.jets c j x = y ∧ ShortJet α c l x (r^7*M) := by
  obtain ⟨F, hw, _⟩ := h.frame
  obtain ⟨f, he⟩ := F.Wjets_surjective (m := m - 1 + (j : ℤ)) h.ord
    (by intro i; have := hw i; omega) y
  rw [Wjets_apply] at he
  have hs : ShortJet α c j (f : A) M := ShortJet.of_jets (by rwa [he])
  let g := p.back (tail c (m+1) j (f : A))
  let x := (f : A) - (A.t - algebraMap k A c)^j * (g : A)
  have hx : x ∈ A.W (m - 1 + (j : ℤ)) :=
    Submodule.sub_mem _ f.property (A.W_mono (by omega)
      (mul_mem_W (A.shift_mem c j) g.property))
  have he' : A.jets c j x = y := by
    simp [x, jets_shift_zero, he]
  refine ⟨x, hx, he', ?_⟩
  rw [show r^7*M = r*(r^6*M) by ring]
  refine h.grow hl (A.W_mono (by omega) hx) (by have := h.nonneg; positivity) ?_
  intro q i hi
  dsimp [x]
  rw [map_sub, jet_shift]
  split
  · have := h.tail_error p hm hl f.property hM hs (q, ⟨i-j, by omega⟩)
    change α (jet q (j + (i-j)) f - jet q (i-j) g) ≤ _ at this
    rwa [show j + (i-j) = i by omega] at this
  · rw [sub_zero]
    exact (hs q i (by omega)).trans (le_mul_of_one_le_left hM (one_le_pow₀ h.one))

theorem retraction (m : ℕ) : Nonempty (Retraction α (window A c m)) :=
  Retraction.exists_of_injective α _ (h.frame.window_injective h.ord m)

/-- Quantitative lift from arbitrary jets, without iterating one-jet lifts. -/
theorem lift {n : ℤ} (hl : j + D L < l)
    (hn : L.d.natDegree + (j : ℤ) ≤ n)
    (y : J A c j → k) (hM : 0 ≤ M) (hy : ∀ i, α (y i) ≤ M) :
    ∃ x ∈ A.W n, A.jets c j x = y ∧ ShortJet α c l x (r^7*M) := by
  obtain ⟨p⟩ := h.retraction (D L)
  obtain ⟨x, hx, hxx⟩ := h.lift_core p le_rfl hl y hM hy
  exact ⟨x, A.W_mono (by unfold D; omega) hx, hxx⟩

end Local
end OAI.NumberTheory.Transcendence.Curves.RCost
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_SplitDiagonal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsScalarTowerSubtypeMemValuationSubringIntegers_1 _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wshift_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Split covers and sections on the diagonal

* `Cover.Splits.of_fiber`: testing splitting at one fiber.
* `Cover.Splits.casimir`: the family is orthogonal in trace coordinates.
* `RCost.Short.diag`: diagonal pullback on the tensor product of sections.
* The diagonal image contains all multiples of the puncture polynomial of
  a given growth (using bounds on the dual frame).

The exactness in term two of the resulting piece of Koszul complex
will instead follow from bounded division later.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Module Function
open scoped TensorProduct

variable {k : Type} [Field k] {L : Line k} {A T : Cover L}

namespace Cover

section Casimir
variable {J : Type} [Fintype J] (b : Basis J L.R A)

theorem casimir_self (g : A →ₐ[L.R] T) : casimir b g g = 1 :=
  (A.dual b).dot_self (Sol.equivAlgHom.symm g)

theorem point_casimir_zero_iff {K : Type} [CommRing K] [IsDomain K]
    {ι : k →+* K} {z : K} (p : T.Fiber ι z) (g g' : A →ₐ[L.R] T) :
    p.val (casimir b g g') = 0 ↔ pullFiber g p ≠ pullFiber g' p := by
  have hz : IsUnit (L.d.eval₂ ι z) := p.property ▸ T.eval_isUnit p.val
  let e := A.fiberEquiv z hz
  rw [← e.injective.ne_iff]
  simp only [casimir, map_sum, map_mul]
  change ∑ j, (e (pullFiber g p)) (b j) * (e (pullFiber g' p)) (A.traceDual b j)
    = 0 ↔ _
  constructor
  · intro h h'
    rw [h', (A.dual b).dot_self] at h
    exact one_ne_zero h
  · exact (A.dual b).dot_zero

end Casimir

variable {I : Type*} {f : I → A →ₐ[L.R] T}

theorem Splits.casimir [DecidableEq I] (h : Splits f)
    {J : Type} [Fintype J] (b : Basis J L.R A) (i i' : I) :
    ∑ j, f i (b j) * f i' (A.traceDual b j) = if i = i' then 1 else 0 := by
  split
  next e => subst i'; exact casimir_self ..
  next e =>
    apply T.pt_ext (algebraMap k (AlgebraicClosure k))
    intro p
    rw [map_zero]
    exact (point_casimir_zero_iff b ⟨p,rfl⟩ ..).mpr ((h ⟨p,rfl⟩).injective.ne e)

end Cover

namespace RCost.Short
open Polynomial

/-!
## Twist conventions

D = total puncture degree counting multiplicity (+1 infinity).
B = 2D is stable even after subtracting that degree.
-/

section Mult
variable (A) {m n : ℕ}

theorem punct_unit : IsUnit (punct A) := by
  rw [punct, IsScalarTower.algebraMap_apply k[X] L.R A]
  exact L.d_unit.map _

theorem map_punct (f : A →ₐ[L.R] T) : f (punct A) = punct T :=
  (f.restrictScalars k[X]).commutes _

theorem mulPunct_injective (h : m + D L ≤ n) : Injective (mulPunct A h) :=
  fun _ _ e => Subtype.ext ((punct_unit A).mul_right_inj.mp (congrArg Subtype.val e))

theorem toH_surjective : Surjective (toH A) := Submodule.mkQ_surjective _

theorem map_centered (f : A →ₐ[L.R] T) (c : k) : f (centered A c) = centered T c := by
  rw [centered, centered, map_sub,
    show f A.t = T.t from f.commutes _,
    show f (algebraMap k A c) = _ from (f.restrictScalars k).commutes c]

variable (T)

-- Synthesizing additive groups of linear maps of tensors of submodules
set_option maxSynthPendingDepth 4

theorem diff_tmul (c : k) (b : ℕ) (x : A.W b) (y : T.W b) :
    diff A T c b (x ⊗ₜ y) = raise A c b x ⊗ₜ up T b y - up A b x ⊗ₜ raise T c b y := by
  rw [diff, LinearMap.sub_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]

end Mult

section Diagonal
variable {I : Type} (f : I → A →ₐ[L.R] T)

theorem diag_tmul (b : ℕ) (x : A.W b) (y : T.W b) (i) :
    (diag f b (x ⊗ₜ y) i).val = f i x * y := by
  rw [diag, TensorProduct.lift.tmul]; rfl

theorem diag_diff (c : k) (b : ℕ) (x : TW A T b) :
    diag f (b+1) (diff A T c b x) = 0 := by
  induction x using OAI.tensorInductionOn with
  | add _ _ ih ih' => rw [map_add, map_add, ih, ih', add_zero]
  | tmul x y =>
    rw [diff_tmul, map_sub, sub_eq_zero]
    ext i
    rw [diag_tmul, diag_tmul, up_apply, up_apply, raise, raise, shift_apply, shift_apply,
      pow_one, pow_one, map_mul, map_centered]
    ac_rfl

theorem diag_sum {S : Type} (b : ℕ) (s : Finset S)
    (z : S → TW A T b) (i) :
    (diag f b (∑ j ∈ s, z j) i).val = ∑ j ∈ s, (diag f b (z j) i).val := by
  rw [map_sum, Finset.sum_apply, Submodule.coe_sum]

/-- All products of the right total degree occur in the diagonal image,
even if the degree in T is higher than b. -/
theorem exists_diag_mul {S : Type} (G : T.Frame S)
    (b : ℕ) (hw : ∀ s, G.wt s ≤ b)
    {m : ℕ} (hm : m ≤ b) {a : A} (ha : a ∈ A.W m)
    {y : T} (hy : y ∈ T.W ((b:ℤ)+b-m)) :
    ∃ z : TW A T b, ∀ i, (diag f b z i).val = f i a * y := by
  let n := (b:ℤ)+b-m
  have := G.finiteIndex
  let := Fintype.ofFinite S
  let e := G.WBasis n
  have monomial (s : G.WIdx n) :
      ∃ z : TW A T b, ∀ i, (diag f b z i).val = f i a * (e s).val := by
    obtain ⟨s,j⟩ := s
    let l := min j.val (b-m)
    let r := j.val - l
    have hl : (l:ℤ) + m ≤ b := by unfold l; omega
    have hr : (r:ℤ) + G.wt s ≤ b := by
      have := hw s
      have hj := j.isLt
      unfold r l
      unfold n at *
      omega
    have hj : l+r = j.val := by unfold r l; omega
    let u : A.W b := ⟨A.t ^ l * a, A.W_mono hl
      (Cover.mul_mem_W (A.t_pow_mem_W l) ha)⟩
    let v : T.W b := ⟨T.t ^ r * G s, T.W_mono hr
      (Cover.mul_mem_W (T.t_pow_mem_W r) (G.mem_W s))⟩
    refine ⟨u ⊗ₜ v, fun i => ?_⟩
    rw [diag_tmul, G.WBasis_apply]
    change f i (A.t ^ l * a) * (T.t ^ r * G s) = f i a * (T.t ^ j.val * G s)
    rw [map_mul, map_pow, show f i A.t = T.t from (f i).commutes _, ← hj, pow_add]
    ac_rfl
  choose z hz using monomial
  let c := e.repr ⟨y,hy⟩
  refine ⟨∑ s, c s • z s, fun i => ?_⟩
  rw [diag_sum]
  calc
    _ = f i a * (∑ s, c s • e s).val := by
      rw [Submodule.coe_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, Pi.smul_apply, Submodule.coe_smul_of_tower, hz,
        Submodule.coe_smul_of_tower, mul_smul_comm]
    _ = _ := by rw [e.sum_repr]

theorem contains_of_splits [Fintype I] (hf : Cover.Splits f)
    {S R : Type} {F : A.Frame S} {G : T.Frame R} (hF : GoodFrame F) (hG : GoodFrame G) :
    Contains f := by
  classical
  have := F.finiteIndex
  let := Fintype.ofFinite S
  have hdb : D L ≤ B L := Nat.le_add_right ..
  intro y
  let a := A.traceDual F.toBasis
  let v (j : I) (s : S) := f j (punct A * a s) * (y j).val
  have hv j s : v j s ∈ T.W ((B L:ℤ) + B L - F.wt s) :=
    T.W_mono (by show (D L:ℤ) - F.wt s + mid L ≤ _; unfold mid B; omega)
      (Cover.mul_mem_W (Cover.map_mem_W (f j) (hF.dual s)) (y j).property)
  choose z hz using fun j s => exists_diag_mul f G (B L)
    (fun r => (hG.weight r).trans hdb) ((hF.weight s).trans hdb) (F.mem_W s) (hv j s)
  refine ⟨∑ j, ∑ s, z j s, ?_⟩
  ext i
  simp_rw [diag_sum, hz]
  calc
    _ = ∑ j, (if i = j then 1 else 0) * (punct T * (y j).val) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hf.casimir F.toBasis i j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold v a
      rw [map_mul, map_punct]
      ac_rfl
    _ = _ := by simp [mulHigh]; rfl

set_option maxSynthPendingDepth 6

namespace Contains
variable {f} (hc : Contains f)

theorem bulk_apply (y : I → T.W (mid L)) (i) :
    (hc.bulk y).val i = mulHigh T (y i) := rfl

theorem bulk_injective : Injective hc.bulk :=
  fun _ _ e => funext fun i => mulPunct_injective _ (by unfold mid top B; omega)
    (congrFun (congrArg Subtype.val e) i)

theorem toEdge_surjective : Surjective hc.toEdge := Submodule.mkQ_surjective _

theorem zero_left (x : A.W (D L)) (y : T.W (B L)) :
    hc.toEdge (onto f (mulLow A x ⊗ₜ y)) = 0 := by
  rw [toEdge, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let z : I → T.W (mid L) := fun i => ⟨f i x * y,
    T.W_mono (show (D L:ℤ)+B L ≤ mid L by unfold mid; omega)
      (Cover.mul_mem_W (Cover.map_mem_W (f i) x.property) y.property)⟩
  refine ⟨z, Subtype.ext ?_⟩
  ext i
  rw [bulk_apply]
  change punct T * (f i x.val * y.val) = (diag f _ _ i).val
  rw [diag_tmul]
  change _ = f i (punct A * x.val) * _
  rw [map_mul, map_punct, mul_assoc]

theorem zero_right (x : A.W (B L)) (y : T.W (D L)) :
    hc.toEdge (onto f (x ⊗ₜ mulLow T y)) = 0 := by
  rw [toEdge, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let z : I → T.W (mid L) := fun i => ⟨f i x * y,
    T.W_mono (show (B L:ℤ)+D L ≤ mid L by unfold mid; omega)
      (Cover.mul_mem_W (Cover.map_mem_W (f i) x.property) y.property)⟩
  refine ⟨z, Subtype.ext ?_⟩
  ext i
  rw [bulk_apply]
  change punct T * (f i x.val * y.val) = (diag f _ _ i).val
  rw [diag_tmul]
  exact mul_left_comm _ _ _

theorem descent_tensor
    {U V X Y Z : Type}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]
    (u : U →ₗ[k] X) (v : V →ₗ[k] Y)
    (g : X ⊗[k] Y →ₗ[k] Z) (hs : Surjective g)
    (hl : ∀ a y, g (u a ⊗ₜ y) = 0) (hr : ∀ x b, g (x ⊗ₜ v b) = 0) :
    ∃ e : (X ⧸ LinearMap.range u) ⊗[k] (Y ⧸ LinearMap.range v) →ₗ[k] Z,
      Surjective e ∧ ∀ x y, e (Submodule.mkQ _ x ⊗ₜ Submodule.mkQ _ y) = g (x ⊗ₜ y) := by
  let g₁ := (LinearMap.range u).liftQ (TensorProduct.curry g) (by
    rintro _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun y => hl a y))
  let g₂ := (LinearMap.range v).liftQ g₁.flip (by
    rintro _ ⟨b,rfl⟩
    apply LinearMap.mem_ker.mpr
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    exact hr x b)
  let e := TensorProduct.lift g₂.flip
  have he (x y) : e (Submodule.mkQ _ x ⊗ₜ Submodule.mkQ _ y) = g (x ⊗ₜ y) := by
    unfold e
    rw [TensorProduct.lift.tmul]
    rfl
  refine ⟨e, fun z => ?_, he⟩
  obtain ⟨q,rfl⟩ := hs z
  refine ⟨TensorProduct.map (Submodule.mkQ _) (Submodule.mkQ _) q, ?_⟩
  induction q using OAI.tensorInductionOn with
  | tmul => rw [TensorProduct.map_tmul, he]
  | add _ _ ih ih' => rw [map_add, map_add, map_add, ih, ih']

theorem edge_descent :
    ∃ e : H A ⊗[k] H T →ₗ[k] hc.Edge, Surjective e ∧
      ∀ x y, e (toH A x ⊗ₜ toH T y) = hc.toEdge (onto f (x ⊗ₜ y)) :=
  descent_tensor (mulLow A) (mulLow T) (hc.toEdge.comp (onto f))
    (hc.toEdge_surjective.comp (LinearMap.surjective_rangeRestrict _))
    hc.zero_left hc.zero_right

end Contains
end Diagonal

/-! ## Dimension bounds -/

variable (A) [Frameable A]

scoped instance instFiniteSubtypeCarrierMemSubmoduleW (n : ℤ) : Module.Finite k (A.W n) := by
  obtain ⟨F,_⟩ := Frameable.exists_good (A := A)
  exact F.finite_W n

theorem dim_bound {n : ℕ} (hn : n < twistCap L) :
    finrank k (A.W n) ≤ cap A := by
  obtain ⟨F,_⟩ := Frameable.exists_good (A := A)
  rw [F.finrank_W]
  calc
    _ ≤ ∑ _ : Fin A.deg, twistCap L := Finset.sum_le_sum fun _ _ => by omega
    _ = _ := by simp [cap, mul_comm]

theorem dim_jump (n j : ℕ) (hn : D L ≤ n) :
    finrank k (A.W (n+j : ℕ)) = finrank k (A.W n) + j*A.deg := by
  obtain ⟨F,hF⟩ := Frameable.exists_good (A := A)
  rw [F.finrank_W, F.finrank_W, show j*A.deg = ∑ _ : Fin A.deg, j by simp [mul_comm],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by have := hF.weight i; omega

theorem dim_H : finrank k (H A) ≤ cap A :=
  le_trans (Submodule.finrank_quotient_le _) (dim_bound A (by unfold twistCap B D; omega))

variable (T) [Frameable T]

theorem dim_TW {n : ℕ} (hn : n < twistCap L) :
    finrank k (TW A T n) ≤ cap A * cap T := by
  unfold TW
  rw [finrank_tensorProduct]
  exact Nat.mul_le_mul (dim_bound A hn) (dim_bound T hn)

theorem dim_H_tensor : finrank k (H A ⊗[k] H T) ≤ cap A * cap T := by
  rw [finrank_tensorProduct]
  exact Nat.mul_le_mul (dim_H A) (dim_H T)

variable {A T} {I : Type} (f : I → A →ₐ[L.R] T)

theorem dim_image : finrank k (Image f) ≤ cap A * cap T :=
  (LinearMap.finrank_range_le _).trans (dim_TW A T (by unfold B twistCap D; omega))

theorem contains [Fintype I] (hf : Cover.Splits f) : Contains f :=
  contains_of_splits f hf Frameable.exists_good.choose_spec Frameable.exists_good.choose_spec

end RCost.Short
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_Division
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Division estimate on the diagonal

Take a tensor of sections (twist m in each variable) with small diagonal.
The jets z(i,j) then have small anti-diagonal sums.
Formally dividing by s−t in opposite directions gives candidate quotient jets;
these differ by the small diagonal. Moreover the columns of the first candidate
are close to the (m−1)-window in the column variable by the tail estimate;
dually for rows of the second. Using bounded projections, the candidate jets are
thus close to jets of a genuine tensor of lower twist.

No multiplication of losses per sheet. This local bounded-division lemma
will be used for strictness in a determinant calculation.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

namespace RCost.Short

open Cover
open scoped TensorProduct

-- For linear maps out of tensor products of submodules.
set_option maxSynthPendingDepth 6

variable {k : Type} [Field k] {L : Line k} {A T : Cover L} {c : k} {b : ℕ}


section

variable (p : Sheet A c) (q : Sheet T c)

theorem bi_eq_column (i j : ℕ) (z : TW A T b) :
    bi p q i j z = jet p i (column A b q j z) := rfl

theorem bi_tmul (i j : ℕ) (x : A.W b) (y : T.W b) :
    bi p q i j (x ⊗ₜ y) = jet p i x * jet q j y := by
  simp [bi, column, mul_comm]

theorem bi_flip (i j : ℕ) (z : TW A T b) :
    bi q p j i (flip z) = bi p q i j z := by
  unfold flip
  induction z using OAI.tensorInductionOn with
  | tmul => simp [bi_tmul, mul_comm]
  | add _ _ ih ih' => simp [ih, ih']

theorem bi_diff (i j : ℕ) (w : TW A T b) :
    bi p q i j (diff A T c b w) =
      (if 1 ≤ i then bi p q (i-1) j w else 0) -
      (if 1 ≤ j then bi p q i (j-1) w else 0) := by
  induction w using OAI.tensorInductionOn with
  | tmul =>
    simp only [diff_tmul, map_sub, bi_tmul, up_apply, raise, shift_apply, centered, jet_shift]
    split_ifs <;> simp
  | add _ _ ih ih' =>
    simp only [map_add, ih, ih']
    split_ifs <;> abel

theorem bi_zero_of_diff {w : TW A T b} (hw : diff A T c b w = 0) (i j : ℕ) :
    bi p q i j w = 0 := by
  have h (i j : ℕ) := bi_diff p q (i+1) j w
  simp [hw] at h
  induction j generalizing i with
  | zero => simpa using (h i 0).symm
  | succ j ih => simpa [ih] using (h i (j+1)).symm

theorem db_flip (z : TW A T b) (n : ℕ) :
    db q p (flip z) n = db p q z n := by
  unfold db
  simp_rw [bi_flip]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [show n+1-1-v = n-v by omega, show n-(n-v)=v by omega]

theorem part_add_flip (z : TW A T b) (i j : ℕ) :
    part p q z i j + part q p (flip z) j i = db p q z (i+j+1) := by
  unfold part db
  rw [show i+j+1+1 = (j+1)+(i+1) by omega, Finset.sum_range_add _ (j+1) (i+1)]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [bi_flip]
  congr 2 <;> omega

theorem part_succ (z : TW A T b) (i j : ℕ) :
    bi p q (i+1) (j+1) z = part p q z i (j+1) - part p q z (i+1) j := by
  rw [part, Finset.sum_range_succ, part,
    show i+(j+1)+1 - (j+1) = i+1 by omega,
    show i+(j+1) = i+1+j by omega, add_sub_cancel_left]

theorem part_zero (z : TW A T b) (i : ℕ) :
    bi p q (i+1) 0 z = part p q z i 0 := by simp [part]

theorem part_last (z : TW A T b) (j : ℕ) :
    bi p q 0 (j+1) z = db p q z (j+1) - part p q z 0 j := by
  rw [db, Finset.sum_range_succ, part, zero_add, Nat.sub_self, add_sub_cancel_left]

theorem stack_mem (z : TW A T b) (j : ℕ) :
    stack q z j ∈ A.W (b - 1 + ((j+1 : ℕ) : ℤ)) := by
  refine (A.W _).sum_mem (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  exact A.W_mono (by omega)
    (mul_mem_W (A.shift_mem c v) (column A b q v z).property)

theorem jet_stack_head (z : TW A T b) (j : ℕ) {n : ℕ} (hn : n < j+1) :
    jet p n (stack q z j) = db p q z n := by
  simp only [stack, map_sum, centered, jet_shift, ← bi_eq_column, db]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext v; simp; omega

theorem jet_stack_tail (z : TW A T b) (i j : ℕ) :
    jet p (j+1+i) (stack q z j) = part p q z i j := by
  simp only [stack, map_sum, centered, jet_shift, ← bi_eq_column, part]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [ite_eq_left (by omega), show j+1+i=i+j+1 by omega]

end

section Diagonal
variable {I : Type} (f : I → A →ₐ[L.R] T)

theorem jet_diag (z : TW A T b) (q : Sheet T c) (s : I) (n : ℕ) :
    jet q n (diag f b z s) = db (pullFiber (f s) q) q z n := by
  induction z using OAI.tensorInductionOn with
  | add _ _ ih ih' =>
    simp only [map_add, Pi.add_apply, Submodule.coe_add, ih, ih', db,
      Finset.sum_add_distrib]
  | tmul x y =>
    rw [diag_tmul, jet_apply, map_mul, ← A.taylor_pull, mul_comm,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [bi_tmul]
    exact mul_comm ..

variable {f} {α : AbsoluteValue k ℝ} {l : ℕ} {M : ℝ}

theorem DiagSmall.flip' {z : TW A T b} (h : DiagSmall α c l z M) :
    DiagSmall α c l (flip z) M := by
  intro q p n hn
  rw [db_flip]
  exact h p q n hn

theorem diagSmall_of_splits [IsAlgClosed k] (hf : Cover.Splits f)
    {z : TW A T b} (h : ∀ s, ShortJet α c l (diag f b z s : T) M) :
    DiagSmall α c l z M := by
  intro p q n hn
  obtain ⟨s, hs⟩ := (hf q).surjective p
  change pullFiber _ _ = _ at hs
  rw [← hs, ← jet_diag]
  exact h s q n hn

end Diagonal

section Estimate
variable {α : AbsoluteValue k ℝ} {l : ℕ} {r M : ℝ}

theorem exists_retLow (hA : Local α A c l r) (b : ℕ) :
    Nonempty (Retraction α (testLow A c b)) := by
  have := hA.retraction (b+1)
  rwa [window, show ((b+1 : ℕ) : ℤ) - 1 = b by omega] at this

theorem column_error (hA : Local α A c l r) (hm : D L ≤ b) (hl : b+b+1 < l)
    {z : TW A T b} (hM : 0 ≤ M) (hz : DiagSmall α c l z M)
    (p : Retraction α (window A c b)) (i : J A c (b+1)) (j : J T c (b+1)) :
    α (table z i j - window A c b (p.back (table z · j)) i) ≤ r^6*M := by
  have et : tail c (b+1) (j.2.val+1) (stack j.1 z j.2) = (table z · j) :=
    funext fun _ => jet_stack_tail ..
  have := hA.tail_error p hm (by omega) (stack_mem j.1 z j.2) hM
    (fun q n hn => by rw [jet_stack_head _ _ _ _ hn]; exact hz q j.1 n (by omega)) i
  rwa [et] at this

theorem column_error' (hA : Local α A c l r) (hm : D L ≤ b+1)
    (hl : b+1+(b+1)+1 < l)
    {z : TW A T (b+1)} (hM : 0 ≤ M) (hz : DiagSmall α c l z M) :
    ∀ (p : Retraction α (testLow A c b)) i j,
    α (table z i j - testLow A c b (p.back (table z · j)) i) ≤ r^6*M := by
  have := column_error hA hm hl hM hz
  rwa [window, show ((b+1 : ℕ) : ℤ) - 1 = b by omega] at this

open scoped Classical

theorem bi_byRows (p : Retraction α (testLow A c b)) (x : J A c (b+1+1) → T.W b)
    (i : J A c (b+1+1)) (j : J T c (b+1+1)) :
    bi i.1 j.1 i.2 j.2 (byRows p x) =
      testLow A c b (p.back (fun u => testLow T c b (x u) j)) i := by
  rw [byRows, map_sum, ← p.mul]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [bi_tmul]
  rfl

theorem rows_exist (hT : Local α T c l r) (hm : D L ≤ b+1)
    (hl : b+1+(b+1)+1 < l) {z : TW A T (b+1)} (hM : 0 ≤ M)
    (hz : DiagSmall α c l z M) (i : J A c (b+1+1)) :
    ∃ x : T.W b, ∀ j, α (table z i j - testLow T c b x j) ≤ r^7*M := by
  obtain ⟨p⟩ := exists_retLow hT b
  refine ⟨-p.back (table (flip z) · i), fun j => ?_⟩
  have hh := column_error' hT hm hl hM hz.flip' p j i
  have e : table z i j + table (flip z) j i = db i.1 j.1 z (i.2.val+j.2.val+1) :=
    part_add_flip ..
  rw [map_neg, Pi.neg_apply, eq_sub_of_add_eq e, sub_neg_eq_add,
    show ∀ a b c : k, a-b+c = a-(b-c) by intros; abel, show r^7*M = r*(r^6*M) by ring]
  exact hT.carry_l.sub (by omega) ((hz _ _ _ (by omega)).trans
    (le_mul_of_one_le_left hM (one_le_pow₀ hT.one))) hh

theorem close_table (hA : Local α A c l r) (hT : Local α T c l r)
    (hm : D L ≤ b+1)
    (hl : b+1+(b+1)+1 < l) {z : TW A T (b+1)} (hM : 0 ≤ M)
    (hz : DiagSmall α c l z M) :
    ∃ w : TW A T b, ∀ (i : J A c (b+1+1)) (j : J T c (b+1+1)),
      α (table z i j - bi i.1 j.1 i.2 j.2 w) ≤ r^9*M := by
  choose x hx using rows_exist hT hm hl hM hz
  obtain ⟨p⟩ := exists_retLow hA b
  refine ⟨byRows p x, fun i j => ?_⟩
  let y := (table z · j)
  let y' := fun u => testLow T c b (x u) j
  have hr := hA.nonneg
  have hh : α (testLow A c b (p.back y) i - testLow A c b (p.back y') i) ≤ r^8*M := by
    rw [show r^8*M = r*(r^7*M) by ring]
    exact p.error_le (hA.carry_j (by omega)) (by positivity) (fun i => hx i j) _
  rw [bi_byRows, ← sub_add_sub_cancel (table z i j) (testLow A c b (p.back y) i),
    show r^9*M = r*(r^8*M) by ring]
  exact hA.carry_l.add (by omega) ((column_error' hA hm hl hM hz p i j).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA.one (by decide)) hM)) hh

/-- Quantitative division by s−t. -/
theorem division (hA : Local α A c l r) (hT : Local α T c l r)
    (hm : D L ≤ b+1) (hl : b+1+(b+1)+1 < l)
    {z : TW A T (b+1)} (hM : 0 ≤ M) (hz : DiagSmall α c l z M) :
    ∃ w : TW A T b, ∀ (p : Sheet A c) (q : Sheet T c) i j,
      i ≤ b+1 → j ≤ b+1 →
      α (bi p q i j (z - diff A T c b w)) ≤ r^10*M := by
  obtain ⟨w,hw⟩ := close_table hA hT hm hl hM hz
  refine ⟨w, fun p q i j hi hj => ?_⟩
  have hp (u v : ℕ) (hu : u ≤ b+1) (hv : v ≤ b+1) :
      α (part p q z u v - bi p q u v w) ≤ r^9*M :=
    hw (p, ⟨u, by omega⟩) (q, ⟨v, by omega⟩)
  have hd (n : ℕ) (hn : n < l) : α (db p q z n) ≤ r^9*M :=
    (hz p q n hn).trans (le_mul_of_one_le_left hM (one_le_pow₀ hA.one))
  have hm' := le_mul_of_one_le_left
    (mul_nonneg (pow_nonneg hA.nonneg 9) hM) hA.one
  rw [map_sub, bi_diff, show r^10*M = r*(r^9*M) by ring]
  cases i <;> cases j <;> simp
  · simpa [db] using (hd 0 (by omega)).trans hm'
  · rw [part_last, show ∀ a b c : k, a-b+c = a-(b-c) by intros; abel]
    exact hA.carry_l.sub (by omega) (hd _ (by omega)) (hp _ _ hi (by omega))
  · rw [part_zero]
    exact (hp _ _ (by omega) hj).trans hm'
  · rw [part_succ, sub_sub_sub_comm]
    exact hA.carry_l.sub (by omega) (hp _ _ (by omega) hj) (hp _ _ hi (by omega))

end Estimate

/-!
## Local gauges

Three exact sequences will be used:
* evaluation to jets; the kernel is a shifted lower twist;
* division by the puncture polynomial, giving the boundary space H;
* the diagonal sequence itself.
The following lemmas give all local bounds on these sequences.
All losses are expressed as powers of a common r.
-/

open Arith.Gauge

variable {P : Type} [System P k]

variable {I : Type}

variable {f : I → A →ₐ[L.R] T}

variable {n l : ℕ} {v : P}

theorem gw_semi : IsSeminorm v (gw A c n v) := isSeminorm_test ..

theorem short_jetGauge (c : k) (l : ℕ) (v : P) (x : A.W n) :
    ShortJet (abv v) c l x.val (jetGauge A c n l v x) :=
  ShortJet.of_jets (fun i => le_test v (A.Wjets n c l) x i)

theorem short_gw (c : k) (v : P) (x : A.W n) :
    ShortJet (abv v) c (n+1) x.val (gw A c n v x) :=
  short_jetGauge c _ v x

theorem jetGauge_le {x : A.W n} {M : ℝ} (hM : 0 ≤ M)
    (hx : ShortJet (abv v) c l x.val M) :
    jetGauge A c n l v x ≤ M :=
  test_le hM hx.jets

theorem gw_le {x : A.W n} {M : ℝ} (hM : 0 ≤ M)
    (hx : ShortJet (abv v) c (n+1) x.val M) :
    gw A c n v x ≤ M := jetGauge_le hM hx

theorem jets_inj [Frameable A] (hA : Ordinary A c) (hl : n < l) :
    Function.Injective (A.Wjets n c l) := by
  obtain ⟨F, _⟩ := Frameable.exists_good (A := A)
  exact F.Wjets_injective hA (by omega)

section Good
variable (P) [Laws P]

theorem jetGauge_good [Frameable A] (hA : Ordinary A c) (hl : n < l) :
    Good (P := P) (jetGauge A c n l) :=
  good_test (jets_inj hA hl)

theorem gw_good [Frameable A] (hA : Ordinary A c) (n : ℕ) :
    Good (P := P) (gw A c n) :=
  jetGauge_good P hA (by omega)

theorem gh_good [Frameable A] (hA : Ordinary A c) :
    Good (P := P) (gh A c) :=
  (gw_good P hA _).quotient (toH_surjective _)

theorem gtw_good [Frameable A] [Frameable T] (hA : Ordinary A c)
    (hT : Ordinary T c) (n : ℕ) :
    Good (P := P) (gtw A T c n) :=
  (gw_good P hA n).tensor (gw_good P hT n)

variable [Frameable T] [Finite I]

theorem gi_good (f : I → A →ₐ[L.R] T) (hT : Ordinary T c) :
    Good (P := P) (gi f c) :=
  (gw_good P hT _).copies.submodule (Image f)

theorem Contains.ge_good (hc : Contains f) (hT : Ordinary T c) :
    Good (P := P) (hc.ge c) :=
  (gi_good P f hT).quotient hc.toEdge_surjective

end Good

theorem gw_shift (v : P) {j m : ℕ} (he : j + m = n) (x : A.W m) :
    gw A c n v (A.Wshift c j (by omega) x) = gw A c m v x := by
  apply le_antisymm
  · refine gw_le (gw_semi.nonneg _) ?_
    rw [Wshift_val]
    exact (short_gw c v x).shift (gw_semi.nonneg _) _ (by omega)
  · refine gw_le (gw_semi.nonneg _) ?_
    have := short_gw c v (n := n) (A.Wshift c j (by omega) x)
    rw [Wshift_val] at this
    exact this.of_shift (by omega)

theorem gw_jets (v : P) {j : ℕ} (hj : j ≤ n+1) (x : A.W n) :
    Arith.Gauge.sup v (A.Wjets n c j x) ≤ gw A c n v x :=
  jetGauge_le (gw_semi.nonneg _) ((short_gw c v x).mono hj le_rfl)

namespace Station

variable {r : ℝ} (hA : Station v A c r)
include hA

theorem expand (hn : n < len L) (x : A.W n) :
    ShortJet (abv v) c (len L) x.val (r*gw A c n v x) :=
  hA.grow hn x.property (gw_semi.nonneg _) (short_gw c v x)

theorem gw_long (hn : n < len L) (hl : l ≤ len L) (x : A.W n) :
    jetGauge A c n l v x ≤ r*gw A c n v x :=
  jetGauge_le (mul_nonneg hA.nonneg (gw_semi.nonneg _)) ((hA.expand hn x).mono hl le_rfl)

theorem jets_lift (hn : n < len L) {j : ℕ} (hj : j + D L ≤ n)
    (y : J A c j → k) :
    ∃ x : A.W n, A.Wjets n c j x = y ∧
      gw A c n v x ≤ r^7*Arith.Gauge.sup v y := by
  obtain ⟨x, hx, he, hs⟩ := hA.lift (lt_of_le_of_lt hj hn)
    (n := n) (by unfold D at hj; omega) y (sup_nonneg v y)
    (Arith.Gauge.le_sup v y)
  exact ⟨⟨x, hx⟩, he, gw_le
    (mul_nonneg (pow_nonneg hA.nonneg _) (sup_nonneg ..)) (hs.mono hn le_rfl)⟩

theorem punct_le {m : ℕ} (h : m + D L ≤ n) (hn : n < len L) (x : A.W m) :
    gw A c n v (mulPunct A h x) ≤ r^3 * gw A c m v x := by
  have ht := hA.bdry.forward hA.carry_l le_rfl (hA.expand (by omega) x)
  rw [one_smul, Algebra.smul_def] at ht
  refine gw_le (mul_nonneg (pow_nonneg hA.nonneg _) (gw_semi.nonneg _)) ?_
  exact ht.mono hn (le_of_eq (by ring))

theorem le_punct {m : ℕ} (h : m + D L ≤ n) (hn : n < len L) (x : A.W m) :
    gw A c m v x ≤ r^3 * gw A c n v (mulPunct A h x) := by
  have ht : ShortJet (abv v) c (len L) ((1:k) • L.d • x.val)
      (r*gw A c n v (mulPunct A h x)) := by
    rw [one_smul, Algebra.smul_def]
    exact hA.expand hn (mulPunct A h x)
  refine gw_le (mul_nonneg (pow_nonneg hA.nonneg _) (gw_semi.nonneg _)) ?_
  exact (hA.bdry.backward hA.carry_l le_rfl ht).mono (by omega)
    (le_of_eq (by ring))

omit hA in
theorem bulk_le [Finite I] (hT : Station v T c r) (hc : Contains f)
    (x : I → T.W (mid L)) :
    gi f c v (hc.bulk x) ≤ r^3 * copies (gw T c (mid L) v) x := by
  have hr := pow_nonneg hT.nonneg 3
  refine copies_le (mul_nonneg hr (gw_semi.copies.nonneg x)) (fun i => ?_)
  rw [hc.bulk_apply]
  exact (hT.punct_le _ (show top L < len L by unfold len; omega) _).trans
    (mul_le_mul_of_nonneg_left (le_copies _ _ i) hr)

theorem onto_tmul (hT : Station v T c r) (f : I → A →ₐ[L.R] T)
    (x : A.W (B L)) (y : T.W (B L)) :
    gi f c v (onto f (x ⊗ₜ y)) ≤
      r^3 * (gw A c (B L) v x * gw T c (B L) v y) := by
  have hr := mul_nonneg (pow_nonneg hA.nonneg 3)
    (mul_nonneg ((gw_semi (c := c) (v := v)).nonneg x)
      ((gw_semi (c := c) (v := v)).nonneg y))
  refine copies_le hr (fun i => gw_le hr (fun q n hn => ?_))
  change abv v (jet q n (diag f _ (x ⊗ₜ y) i)) ≤ _
  rw [diag_tmul, jet_apply, map_mul, ← taylor_pull]
  have hl : B L < len L := by unfold len top; omega
  exact (((hA.expand hl x).ps (pullFiber (f i) q)).mul ((hT.expand hl y).ps q)
    hA.carry_l le_rfl n (by unfold len; omega)).trans (le_of_eq (by ring))

theorem descent_le [Finite I] (hT : Station v T c r) (hc : Contains f)
    (e : H A ⊗[k] H T →ₗ[k] hc.Edge)
    (he : ∀ x y, e (toH A x ⊗ₜ toH T y) = hc.toEdge (onto f (x ⊗ₜ y)))
    (z : H A ⊗[k] H T) :
    hc.ge c v (e z) ≤ r^3 * tensor v (gh A c v) (gh T c v) z := by
  have hg : IsSeminorm v (gi f c v) :=
    gw_semi.copies.comp (Image f).subtype
  refine map_le_tensor_quotient gw_semi gw_semi (toH_surjective A)
    (toH_surjective T) (hg.quotient hc.toEdge_surjective) e (pow_nonneg hA.nonneg _)
    (fun x y => ?_) z
  rw [he]
  exact (hg.quotient_le _ _).trans (hA.onto_tmul hT f ..)

/-- Two-term sum loss even for seminorms. -/
theorem sub_le {V : Type} [AddCommGroup V] [Module k V] {g : V → ℝ}
    (hg : IsSeminorm v g) {x y : V} {M : ℝ} (hx : g x ≤ M) (hy : g y ≤ M) :
    g (x-y) ≤ r*M := by
  have hM := (hg.nonneg x).trans hx
  have := hg.sum_bound' (f := ![x,-y]) hM (by
    intro i
    fin_cases i <;> simpa [hg.map_neg])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hA.size 2 ?_) hM)
  · simpa [sub_eq_add_neg]
  · rw [Nat.mul_add, Nat.mul_one]; unfold twistCap D; omega

theorem up_le (hn : n+1 < len L) (x : A.W n) :
    gw A c (n+1) v (up A n x) ≤ r*gw A c n v x :=
  gw_le (mul_nonneg hA.nonneg (gw_semi.nonneg _))
    ((hA.expand (by omega) x).mono hn le_rfl)

omit hA in
theorem raise_eq (c : k) (v : P) (x : A.W n) :
    gw A c (n+1) v (raise A c n x) = gw A c n v x := by
  have e : raise A c n x = A.Wshift c 1 (by omega) x := by
    ext; rw [raise, shift_apply, Wshift_val]
  rw [e, gw_shift _ (by omega)]

theorem diff_le (hT : Station v T c r) (hn : n+1 < len L)
    (w : TW A T n) :
    gtw A T c (n+1) v (diff A T c n w) ≤ r^2 * gtw A T c n v w := by
  have hg : IsSeminorm v (gtw A T c (n+1) v) := isSeminorm_tensor ..
  refine hg.map_le_mul_tensor _ (sq_nonneg r) (fun x y => ?_) w
  rw [diff_tmul, sq, mul_assoc]
  apply hA.sub_le hg
  · refine (gw_semi.tensor_tmul_le gw_semi _ _).trans ?_
    rw [raise_eq, mul_left_comm r]
    exact mul_le_mul_of_nonneg_left (hT.up_le hn y) (gw_semi.nonneg x)
  · refine (gw_semi.tensor_tmul_le gw_semi _ _).trans ?_
    rw [raise_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hA.up_le hn x) (gw_semi.nonneg y)

theorem gtw_le [Frameable A] (hn : n < twistCap L)
    {z : TW A T n} {M : ℝ} (hM : 0 ≤ M)
    (hz : ∀ (p : Sheet A c) (q : Sheet T c) i j, i ≤ n → j ≤ n →
      abv v (bi p q i j z) ≤ M) :
    gtw A T c n v z ≤ r*M := by
  refine (tensor_test_test_le (jets_inj hA.ord (lt_add_one n)) (T.Wjets n c (n+1))
    (fun i j => bi i.1 j.1 i.2 j.2) (fun i j x y => bi_tmul _ _ _ _ x y)
    v z hM (fun i j => hz _ _ _ _ (by omega) (by omega))).trans ?_
  refine mul_le_mul_of_nonneg_right (hA.size _ ((dim_bound A hn).trans ?_)) hM
  exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)

section Strict

variable [IsAlgClosed k] [Finite I] [Frameable A]
variable (hT : Station v T c r) (hf : Cover.Splits f)
include hT hf

theorem approx (z : TW A T (B L)) :
    ∃ w : TW A T (pred L),
      gtw A T c (B L) v (z - diff A T c (pred L) w)
      ≤ r^12 * gi f c v (onto f z) := by
  have hi : IsSeminorm v (gi f c v) := gw_semi.copies.comp (Image f).subtype
  have hm := mul_nonneg hA.nonneg (hi.nonneg (onto f z))
  have hz : DiagSmall (abv v) c (len L) z (r * gi f c v (onto f z)) := by
    refine diagSmall_of_splits hf (fun s => ?_)
    have htop : top L < len L := by unfold len; omega
    exact (hT.expand htop _).mono le_rfl (mul_le_mul_of_nonneg_left
      (le_copies _ (diag f (B L) z) s) hA.nonneg)
  obtain ⟨w, hw⟩ := division (b := pred L) hA.toLocal hT.toLocal
    (by change D L ≤ B L; unfold B; omega)
    (by change top L + 1 < top L + 2; omega) hm hz
  have hl : B L < twistCap L := by unfold B twistCap D; omega
  exact ⟨w, (hA.gtw_le hl (mul_nonneg (pow_nonneg hA.nonneg _) hm) hw).trans
    (le_of_eq (by ring))⟩

omit hA hT hf [IsAlgClosed k] [Finite I] [Frameable A] in
theorem onto_diff (w : TW A T (pred L)) :
    onto f (diff A T c (pred L) w) = 0 :=
  Subtype.ext (diag_diff ..)

theorem onto_lift (y : Image f) :
    ∃ x, onto f x = y ∧
      gtw A T c (B L) v x ≤ r^12 * gi f c v y := by
  have hs : Function.Surjective (onto f) := LinearMap.surjective_rangeRestrict _
  obtain ⟨z,rfl⟩ := hs y
  obtain ⟨w, hw⟩ := hA.approx hT hf z
  exact ⟨_, by rw [map_sub, onto_diff, sub_zero], hw⟩

variable [Laws P] [Frameable T]

omit hf [IsAlgClosed k] [Finite I] in
theorem diff_injective :
    Function.Injective (diff A T c (pred L)) := by
  refine (injective_iff_map_eq_zero _).mpr (fun w hw => ?_)
  have hg := (gtw_good P hA.ord hT.ord (pred L)).isGauge v
  apply (hg.zero_iff _).mp
  refine le_antisymm ?_ (hg.nonneg _)
  simpa using hA.gtw_le (n := pred L) (z := w)
    (by unfold pred twistCap D; omega) (le_refl 0) (by
      intros; rw [bi_zero_of_diff _ _ hw, map_zero])

theorem ker_onto :
    LinearMap.ker (onto f) = LinearMap.range (diff A T c (pred L)) := by
  ext z : 1
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := hA.approx hT hf z
    rw [hz, (gi_good P f hT.ord).map_zero, mul_zero] at hw
    have hg := (gtw_good P hA.ord hT.ord (B L)).isGauge v
    exact ⟨w, (sub_eq_zero.mp ((hg.zero_iff _).mp (le_antisymm hw (hg.nonneg _)))).symm⟩
  · rintro ⟨w,rfl⟩; exact onto_diff w

end Strict
end Station

end RCost.Short
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_Spectral
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wshift_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sup norm of sections over a disk

The spectral norm is the sup norm over sheet values on the closed disk, omitting
punctures. Basic inequalities here, using regularity (integrality) to ensure boundedness.
Usually the target field is algebraically closed and nontrivially normed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Polynomial
open scoped NNReal

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {Ω : Type*} [NormedField Ω] (ι : k →+* Ω) (c : Ω) (r : ℝ)

theorem spectralAt_nonneg (x : A) : 0 ≤ A.spectralAt ι c r x := le_max_left ..

theorem spectral_nonneg (x : A) : 0 ≤ A.spectral ι x := spectralAt_nonneg ..

private theorem poly_bdd (f : k[X]) :
    ∃ M : ℝ≥0, ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p (algebraMap _ _ f)‖ ≤ M := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨M,hM⟩ := hf; obtain ⟨N,hN⟩ := hg
    refine ⟨M+N, fun p hp => ?_⟩
    rw [_root_.map_add, _root_.map_add]
    exact (norm_add_le ..).trans (add_le_add (hM p hp) (hN p hp))
  | monomial n a =>
    refine ⟨‖ι a‖₊ * (r.toNNReal + ‖c‖₊)^n, fun p hp => ?_⟩
    rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow, ← A.t_eq,
        ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, _root_.map_mul,
        _root_.map_pow, Sol.commutes, norm_mul, norm_pow]
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add, coe_nnnorm]
    gcongr
    calc
      ‖A.z p‖ = ‖(A.z p - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le ..).trans (add_le_add (hp.trans (le_max_left ..)) le_rfl)


private theorem pt_bdd {x : A} (hx : x ∈ A.reg) :
    ∃ M : ℝ, ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M := by
  obtain ⟨f,hf,hx⟩ := hx
  choose M hM using poly_bdd A ι c r
  let m := (Finset.range f.natDegree).sup fun i => M (f.coeff i)
  refine ⟨(m : ℝ) + 1, fun p hp => ?_⟩
  let g := p.toRingHom.comp (algebraMap k[X] A)
  have hz : (f.map g).IsRoot (p.toRingHom x) := by
    rw [IsRoot, eval_map, ← hom_eval₂, hx, map_zero]
  have h : (f.map g).cauchyBound ≤ m + 1 := by
    rw [cauchyBound, (hf.map g).leadingCoeff, nnnorm_one, div_one, hf.natDegree_map]
    refine add_le_add (Finset.sup_le fun i hi => ?_) le_rfl
    rw [coeff_map]
    exact le_trans (show ‖g (f.coeff i)‖₊ ≤ M (f.coeff i) from hM _ p hp)
      (Finset.le_sup (f := fun i => M (f.coeff i)) hi)
  exact NNReal.coe_le_coe.mpr ((hz.norm_lt_cauchyBound (hf.map g).ne_zero).le.trans h)

variable {A ι c r}

theorem spectralAt_le {x : A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M) :
    A.spectralAt ι c r x ≤ M :=
  max_le hM (Real.iSup_le (fun p => h p.1 p.2) hM)

theorem le_spectralAt {x : A} (hx : x ∈ A.reg)
    (p : A.Pt ι) (hp : ‖A.z p - c‖ ≤ r) : ‖p x‖ ≤ A.spectralAt ι c r x := by
  refine le_max_of_le_right (le_ciSup
    (f := fun p : {p : A.Pt ι // ‖A.z p - c‖ ≤ r} => ‖p.1 x‖) ?_ ⟨p,hp⟩)
  obtain ⟨M,hM⟩ := pt_bdd A ι c r hx
  exact ⟨M, by rintro _ ⟨q,rfl⟩; exact hM q.1 q.2⟩

theorem spectralAt_mono {x : A} (hx : x ∈ A.reg) {r' : ℝ} (h : r ≤ r') :
    A.spectralAt ι c r x ≤ A.spectralAt ι c r' x :=
  spectralAt_le (spectralAt_nonneg ..) fun p hp => le_spectralAt hx p (hp.trans h)

section
variable (A ι c r)

@[simp] theorem spectralAt_zero : A.spectralAt ι c r 0 = 0 :=
  le_antisymm (spectralAt_le le_rfl fun _ _ => by simp) (spectralAt_nonneg ..)

@[simp] theorem spectral_zero : A.spectral ι 0 = 0 :=
  spectralAt_zero ..

end

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Gauss_Core
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.IsGauss.coe_evalClosed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauss fields: basics

Tools for vertical estimates in sections V, N, R (paper 1).

* `OAI.NumberTheory.Transcendence.IsGauss`: a variable inside a normed field having
  the Gauss property over a smaller field.
* `OAI.NumberTheory.Transcendence.gaussAbs`: absolute value on a rational function
  field.

The input field need not carry normed-field instances (e.g. using
different places of one number field).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Polynomial

namespace Gauss

open scoped NNReal

section Fractions

variable {A : Type*} [CommRing A] [Nontrivial A]
variable (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)

variable {L : Type*} [Field L]

theorem nonarch_ofValuation (w : Valuation L ℝ≥0) : IsNonarchimedean (ofValuation w) :=
  fun x y ↦ NNReal.coe_le_coe.mpr (w.map_add x y)

variable (L) [Algebra A L] [IsFractionRing A L]

theorem nonarch_fracAbs : IsNonarchimedean (fracAbs v hv L) := nonarch_ofValuation _

end Fractions

end Gauss

variable {k : Type*} [Field k]

section

variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)

theorem nonarch_gaussAbs : IsNonarchimedean (gaussAbs v hv) :=
  Gauss.nonarch_fracAbs _ _ _

end

variable {Ω : Type*} [NormedField Ω]

namespace Gauss

variable {ι : k →+* Ω} {x : Ω}

variable [IsUltrametricDist Ω]

theorem nonarch_pullAbs : IsNonarchimedean (pullAbs ι) := by
  intro a b
  simpa only [pullAbs_apply, map_add] using IsUltrametricDist.norm_add_le_max (ι a) (ι b)

theorem norm_eval_le (hx : ‖x‖ ≤ 1) (f : k[X]) {r : ℝ}
    (h : ∀ i, ‖ι (f.coeff i)‖ ≤ r) : ‖f.eval₂ ι x‖ ≤ r := by
  rw [eval₂_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    ((norm_nonneg _).trans (h 0)) fun i _ ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (h i)

end Gauss

namespace IsGauss
variable {ι : k →+* Ω} {x : Ω} (hx : IsGauss ι x)
include hx

variable {k' : Type*} [Field k'] {Ω' : Type*} [NormedField Ω']

omit hx in
theorem map_iff (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) ↔ IsGauss ι x := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact
    ⟨by simpa only [h] using h1,
      fun f i ↦ by simpa only [RingHom.comp_apply, ← hom_eval₂, h] using h2 f i⟩

theorem map (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) :=
  (map_iff φ h).2 hx

variable [IsUltrametricDist Ω]

theorem norm_eval_le_iff (f : k[X]) {r : ℝ} :
    ‖f.eval₂ ι x‖ ≤ r ↔ ∀ i, ‖ι (f.coeff i)‖ ≤ r :=
  ⟨fun h i ↦ (hx.norm_coeff_le f i).trans h, Gauss.norm_eval_le hx.norm_eq_one.le f⟩

end IsGauss

theorem IsGauss.of_evalRat
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v) (j : RatFunc k →+* Ω)
    (hj : ∀ a, ‖j a‖ = gaussAbs v hv a) :
    IsGauss (j.comp RatFunc.C) (j RatFunc.X) := by
  refine ⟨by simp [hj], fun f i ↦ ?_⟩
  have he : eval₂RingHom (j.comp RatFunc.C) (j RatFunc.X) =
      j.comp (algebraMap k[X] (RatFunc k)) := by
    apply ringHom_ext
    · intro a
      simp
    · simp
  change ‖j (RatFunc.C _)‖ ≤ ‖eval₂RingHom _ _ f‖
  rw [he, RingHom.comp_apply, hj, hj, gaussAbs_C, gaussAbs_polynomial]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl i

theorem Gauss.rat_ext {R : Type*} [Semiring R] {j j' : RatFunc k →+* R}
    (h : ∀ a, j (RatFunc.C a) = j' (RatFunc.C a)) (hX : j RatFunc.X = j' RatFunc.X) :
    j = j' := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
  apply ringHom_ext
  · simpa using h
  · simpa using hX

theorem IsGauss.evalRat_eq (j : RatFunc k →+* Ω)
    (h : IsGauss (j.comp RatFunc.C) (j RatFunc.X)) :
    h.evalRat = j :=
  Gauss.rat_ext h.evalRat_C h.evalRat_X

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_SpectralKit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wshift_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral and window inequalities: local interface

Spectral norm = maximum modulus over sheets above a disk, omitting punctures.

`Cover.SpectralKit` for characteristic zero, complex and finite places:
* `.complex`, `.finite`: trace test, growth off disk.
* `.diskComplex`, `.diskFinite`: Cauchy estimates and short-window bounds.
* `.gauss`: to test spectral norm it suffices to consider a Gauss fiber.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {Ω : Type} [NormedField Ω] (ι : k →+* Ω)

namespace SpectralBounds

variable {A ι} {loss : ℝ} (h : SpectralBounds A ι loss)
include h

theorem growth {n : ℕ} {x : A} (hx : x ∈ A.W n) (p : A.Pt ι) :
    ‖p x‖ ≤ A.spectral ι x * (max 1 ‖A.z p‖) ^ n := by
  simpa [spectral] using h.growthAt hx 0 zero_lt_one p

/-- If a disk is contained in the dilation of another by s,
the norm there is at most s^n times the norm on the other for degree n. -/
theorem compare {n : ℕ} {x : A} (hx : x ∈ A.W n)
    {c c' : Ω} {r r' s : ℝ} (hr : 0 < r) (hs : 1 ≤ s)
    (hsub : ∀ z, ‖z - c'‖ ≤ r' → ‖z - c‖ ≤ s * r) :
    A.spectralAt ι c' r' x ≤ A.spectralAt ι c r x * s ^ n := by
  refine spectralAt_le (mul_nonneg (spectralAt_nonneg ..) (pow_nonneg (by linarith) _))
    fun p hp => (h.growthAt hx c hr p).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (max_le hs ((div_le_iff₀ hr).mpr (hsub _ hp))) _) (spectralAt_nonneg ..)

theorem radial {n : ℕ} {x : A} (hx : x ∈ A.W n)
    (c : Ω) {r r' : ℝ} (hr : 0 < r) (hr' : r ≤ r') :
    A.spectralAt ι c r' x ≤ A.spectralAt ι c r x * (r'/r) ^ n := by
  refine h.compare hx hr ((one_le_div hr).mpr hr') ?_
  rw [div_mul_cancel₀ _ hr.ne']
  exact fun _ => id

end SpectralBounds

open PowerSeries

theorem SplitBy.budget {A T : Cover L} (h : A.SplitBy T) (hT : T.Regular) :
    A.SplittingBudget T.deg :=
  Or.inl ⟨T,h,hT,rfl⟩

theorem SplittingBudget.ne_zero {A : Cover L} {g : ℕ} (h : A.SplittingBudget g) :
    g ≠ 0 := by
  rcases h with ⟨T,_,hT,rfl⟩|rfl
  · exact hT.2
  · exact Nat.factorial_ne_zero _

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_WindowKit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wshift_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo _root_.OAI.NumberTheory.Transcendence.apply_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic window estimates: interface

See `Window` for the local hypotheses and bounds at one center, and `WindowKit`
for how the constants are controlled.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open PowerSeries LaurentSeries Arith Real

variable {L : Line qbar}

namespace Window

variable {A : Cover L} {c : qbar} {v : Emb qbar} {loss : ℝ}
variable (h : A.Window c v loss) {n : ℕ} {x : A}
include h

theorem coeff_le (hx : x ∈ A.W n) (p : A.Fiber (.id _) c) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) ≤
      Real.exp (((n : ℝ) + i + 1) * loss) * A.spectral v.hom x := by
  simpa using h.clearing (r := 0) (x := x) (n := n) (by simpa) p i

theorem jets_le (hx : x ∈ A.W n) (m : ℕ) (i) :
    v.abv (A.jets c m x i) ≤ Real.exp (((n : ℝ) + m) * loss) * A.spectral v.hom x := by
  refine (h.coeff_le hx i.1 i.2.val).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ h.nonneg)) (spectral_nonneg ..))
  exact_mod_cast (show n + i.2.val + 1 ≤ n + m by omega)

theorem extend (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (hj : ∀ i, v.abv (A.jets c (n+1) x i) ≤ M)
    (m : ℕ) (i) :
    v.abv (A.jets c m x i) ≤ Real.exp ((2 * (n : ℝ) + m + 1) * loss) * M := by
  rw [show _ * loss = ((n : ℝ) + m) * loss + ((n : ℝ) + 1) * loss by ring,
    exp_add, mul_assoc]
  exact (h.jets_le hx m i).trans (mul_le_mul_of_nonneg_left (h.bound hx hM hj) (exp_nonneg _))

theorem leading (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i, v.abv (A.jets c (n+1) x i) ≤ M)
    {z : Option qbar} (hz : ∀ w ∈ z, L.d.eval w = 0)
    {e : ℕ+} (he : A.Unwinds (.id _) z e) {j : ℤ}
    (hj : ∀ p : A.Branch (.id _) z e, HasOrder (p.val x) j)
    (p : A.Branch (.id _) z e) :
    v.abv ((p.val x).coeff j) ≤ Real.exp ((2 * (n : ℝ) + 2) * loss) * M := by
  rw [show _ * loss = ((n : ℝ) + 1) * loss + ((n : ℝ) + 1) * loss by ring,
    exp_add, mul_assoc]
  exact (h.puncture hx hz he hj p).trans
    (mul_le_mul_of_nonneg_left (h.bound hx hM hm) (exp_nonneg _))

end Window

theorem WindowKit.bound [WindowKit] (L : Line qbar) (c : qbar)
    (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℕ, ∃ loss : Emb qbar → ℝ,
      Emb.Budget loss (C * log (g + 2)) ∧
      (∀ v, v.base = none → loss v ≤ C) ∧
      ∀ {A : Cover L}, A.SplittingBudget g → ∀ v, A.Window c v (loss v) := by
  obtain ⟨C,hC,h⟩ := WindowKit.family L {c}
  refine ⟨C,hC,fun g => ?_⟩
  obtain ⟨l,b,a,e⟩ := h g
  exact ⟨l,b,a,e c (by simp) hc⟩

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_Height
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo _root_.OAI.NumberTheory.Transcendence.apply_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Short-twist height estimate

Proof of `DetCost` from `Cover.WindowKit`. Also assembly step for `Cover.LiftKit`
from `Cover.SpectralKit`, now that we have global frames.

This is an alternate implementation of Paper 1's adelic covolume-difference
argument (§R). It needs only elementary exact-sequence bounds for gauges,
and windows of fixed length depending on the puncture polynomial (not on the
cover). See `Division` etc for the local estimates. Proof sketch (ignoring errors):

* A a cover, T a regular splitting cover; W = spaces of sections,
  D = deg(d) + 1, B = 2D. Cost on W(n) is computed with n+1 jets.
  For short twists n ≥ D, cost on W(n) of A is independent of n,
  by adding these jets through the ordinary evaluation sequence.
  Call this cost a. Similarly t for T.
* W(B) modulo d·W(D), for A or T, is the boundary space H. It has cost ≤0 by
  the resulting exact sequence. Also it satisfies detection (so all subspaces have
  nonnegative cost): use leading Puiseux coefficients.
* Now pull W(B) ⊗ W(B) (for A, T respectively) back along the diagonal on the
  line. Target is deg(A) copies of W(2B) for T. Image contains the bulk subspace
  of multiples of d, of total cost deg(A)·t. The leftover edge space has cost ≤0
  by descent to a quotient of H ⊗ H (using detection). Thus the image's cost
  is at most deg(A)·t.
* By bounded division, the difference of costs of W(B)⊗W(B) and W(B−1)⊗W(B−1)
  is bounded above by the cost of that image. But by tensor product formulas
  this difference is deg(A)·t + deg(T)·a. This implies a ≤ 0.
* Put back the errors: final upper bound O(deg(A) log(2+deg(A)+deg(T))).
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

namespace RCost
open Cover

section
variable {k : Type} [Field k] [CharZero k] {L : Line k} (A : Cover L)

theorem framed : Framed A := by
  refine ⟨A.frame, fun i => (A.frame.wt_le i).trans (Nat.le_succ _), fun i => ?_⟩
  simpa [D] using A.frame.d_traceDual_W i

namespace Short

scoped instance instFrameable : Frameable A := by
  obtain ⟨F,hw,hd⟩ := framed A
  exact ⟨F,hw,fun i => by simpa only [Algebra.smul_def] using hd i⟩

end Short
end

/-! ## Branch detection -/

namespace Short

open LaurentSeries Arith Arith.Gauge

variable {L : Line qbar} {A : Cover L} {c : qbar}

variable {z : Option qbar} {e : ℕ+} {j : ℤ}

theorem zero_H {x : A.W (B L)}
    (h : ∀ z : Option qbar, (∀ w ∈ z, L.d.eval w = 0) →
      ∀ e, A.Unwinds (.id _) z e → ∀ p : A.Branch (.id _) z e,
        HasOrder (p.val x) (threshold L e z)) :
    toH A x = 0 := by
  obtain ⟨e,he⟩ := A.exists_unwinds (.id _) none
  obtain ⟨y,hy,hx⟩ := divide_d (n := pred L) (a := x.val) (IsAlgClosed.splits _)
    (fun z hz => by
      obtain ⟨e,he⟩ := A.exists_unwinds (.id _) (some z)
      exact ⟨e,he,by simpa [threshold] using h (some z) (by simpa using hz) e he⟩)
    he (h none (by simp) e he)
  rw [toH, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨⟨y,by simpa [pred] using hy⟩, Subtype.ext ((Algebra.smul_def ..).symm.trans hx)⟩

open Real

theorem detect {loss E : Place → ℝ} (h : ∀ v, A.Window c v (loss v))
    (hl : ∀ v, (2 * B L + 2 : ℝ) * loss v ≤ E v) :
    Detect (gh A c) E := by
  intro S hS
  obtain ⟨x0,hx0,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨x,rfl⟩ := toH_surjective A x0
  have := mt (zero_H (x := x)) hne
  simp only [hasOrder_iff] at this
  push Not at this
  obtain ⟨z,hz,e,he,p0,j0,hj0,hc⟩ := this
  let P (j : ℤ) := ∃ p : A.Branch (.id _) z e,
    ∃ x, toH A x ∈ S ∧ (p.val x).coeff j ≠ 0
  have hb : ∃ b, ∀ j, P j → b ≤ j := by
    cases z with
    | none =>
      exact ⟨- (B L : ℤ) * e, fun j ⟨p,y,_,hy⟩ => le_of_not_gt fun hj =>
        hy (hasOrder_iff.mp (p.hasOrder_none y.property) j hj)⟩
    | some z =>
      exact ⟨0, fun j ⟨p,y,_,hy⟩ => le_of_not_gt fun hj =>
        hy (hasOrder_iff.mp (p.hasOrder_some y.property.1) j hj)⟩
  have hp0 : P j0 := ⟨p0,x,hx0,hc⟩
  obtain ⟨j,⟨p,y,hy,hc'⟩,min⟩ := Int.exists_least_of_bdd hb ⟨j0,hp0⟩
  refine ⟨testH ((min j0 hp0).trans_lt hj0) p, ⟨_,hy,hc'⟩, fun v a ha => ?_⟩
  apply le_mul_quotient (toH_surjective A) (exp_nonneg _)
  rintro b rfl
  have hm := (gw_semi (c := c) (v := v)).nonneg b
  refine ((h v).leading (j := j) b.property hm (short_gw c v b).jets hz he ?_ p).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hl v)) hm)
  exact fun q => hasOrder_iff.mpr fun i hi => by
    by_contra hn
    exact hi.not_ge (min i ⟨q,b,ha,hn⟩)

/-! ## Dimension and loss budgets -/

theorem cap_lt_wide (A : Cover L) : cap A < wide A := by
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by unfold twistCap D; omega)

variable {E : Place → ℝ} {n : ℕ}

namespace Book
variable (h : Book E n)
include h

theorem nonneg (v) : 0 ≤ E v :=
  (arch_nonneg v (log_nonneg (show 1 ≤ (n:ℝ)+1 by simp))).trans (h.arch_le v)

theorem mono {m : ℕ} (hm : m ≤ n) : Book E m :=
  ⟨h.light, fun v => le_trans (arch_mono _ (log_le_log (by positivity) (by gcongr))) (h.arch_le v)⟩

theorem arch_lt (v) {m : ℕ} (hm : m ≤ n+1) : arch v (log m) ≤ E v := by
  rcases m.eq_zero_or_pos with rfl|hp
  · simpa using h.nonneg v
  exact le_trans (arch_mono _ (log_le_log (by positivity) (by exact_mod_cast hm))) (h.arch_le v)

theorem mean_nonneg : 0 ≤ mean E := Gauge.mean_nonneg h.light h.nonneg

end Book

theorem fixed (hc : L.d.eval c ≠ 0) :
    ∃ F : Place → ℝ, Light F ∧ (∀ v, 0 ≤ F v) ∧
      ∀ v, Boundary (Gauge.abv v) L c 1 (len L) (exp (F v)) := by
  let d := boundary L c 1
  let x (i : Bool × Fin (len L)) := PowerSeries.coeff i.2.val (if i.1 then d else d⁻¹)
  have hx := Emb.budget_logsAff (Set.finite_range x)
  refine ⟨_, hx.light, hx.nonneg, fun v => ⟨?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · simpa [boundary, PowerSeries.isUnit_iff_constantCoeff, Polynomial.taylor_coeff_zero] using hc
  · exact v.abv_le_exp_logsAff (Set.finite_range x) (true, ⟨i,hi⟩)
  · exact v.abv_le_exp_logsAff (Set.finite_range x) (false, ⟨i,hi⟩)

theorem makeDeck (hc : L.d.eval c ≠ 0) (b : Book E (wide A))
    (hf : ∀ v, Boundary (Gauge.abv v) L c 1 (len L) (exp (E v)))
    {loss : Place → ℝ} (h : ∀ v, A.Window c v (loss v))
    (hl : ∀ v, (3 * len L) * loss v ≤ E v) :
    Deck A c E := by
  have ord := A.isSplitting (τ := .id _) hc
  refine ⟨b.mono (cap_lt_wide A).le, ord, fun v => {
    ord
    frame := framed A
    carry := ?_
    boundary := ⟨_,hf v⟩
    grow := ?_
    bdry := hf v
    size := fun m hm => exp_le_exp.mpr (b.arch_lt v (Nat.le_succ_of_le hm))
  }, detect h ?_⟩
  · refine ⟨one_le_exp (b.nonneg v), ?_⟩
    by_cases hv : IsArch v
    · right
      have hv' := b.arch_le v
      rw [arch_eq hv] at hv'
      refine le_trans ?_ ((log_le_iff_le_exp (by positivity)).mp hv')
      norm_cast
      apply Nat.le_succ_of_le
      exact Nat.mul_le_mul_right _ (by unfold len top B twistCap D; omega)
    · exact Or.inl (System.nonarch v hv)
  · intro n hn x hx M hm hs
    refine ShortJet.of_jets (fun i => ((h v).extend hx hm hs.jets _ i).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_trans
        (mul_le_mul_of_nonneg_right ?_ (h v).nonneg) (hl v))) hm))
    exact_mod_cast show 2*n+len L+1 ≤ 3*len L by omega
  · exact fun v => le_trans (mul_le_mul_of_nonneg_right (by unfold len top; push_cast <;> linarith)
      (h v).nonneg) (hl v)

theorem log_wide (A T : Cover L) :
    log (↑(wide A * wide T) + 1) ≤
      2 * log (twistCap L + 1) + 2 * log (A.deg + T.deg + 2) := by
  let s := (twistCap L : ℝ) + 1
  let r := (A.deg : ℝ) + T.deg + 2
  have ha : (wide A : ℝ) + 1 ≤ s*r := by
    unfold wide s r; push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  have ht : (wide T : ℝ) + 1 ≤ s*r := by
    unfold wide s r; push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  have hs : 0 < s := by unfold s; positivity
  have hr : 0 < r := by unfold r; positivity
  rw [← mul_add, ← log_mul hs.ne' hr.ne', two_mul, ← log_mul (by positivity) (by positivity)]
  refine log_le_log (by positivity) (le_trans ?_ (mul_le_mul ha ht (by positivity) (by positivity)))
  push_cast <;> nlinarith

theorem exists_joint [WindowKit] (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A T : Cover L, A.SplitBy T → T.Regular →
      ∃ E, Joint A T c E ∧ mean E ≤ C * log (A.deg + T.deg + 2) := by
  obtain ⟨F,hF,hF0,hFv⟩ := fixed hc
  obtain ⟨C,hC,win⟩ := WindowKit.bound L c hc
  let K := (3 : ℝ) * len L
  have hK : 0 ≤ K := by unfold K; positivity
  let a := mean F + 2 * log (twistCap L + 1)
  have ha : 0 ≤ a := add_nonneg (mean_nonneg hF hF0)
    (mul_nonneg (by norm_num) (log_nonneg (le_add_of_nonneg_left (by positivity))))
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2 + a / log 2 + K*C, by
    have := div_nonneg ha h2.le
    have := mul_nonneg hK (zero_le_one.trans hC)
    linarith, fun A T hA hT => ?_⟩
  obtain ⟨loss,b,_,hw⟩ := win T.deg
  let W := wide A * wide T
  let s := log (W+1)
  have hs (v : Place) : 0 ≤ arch v s := arch_nonneg v (log_nonneg (by simp))
  let E (v : Place) := F v + K * loss v + arch v s
  have hkl := Light.const_mul K (show Light loss from b.light)
  have boo : Book E W :=
    ⟨(hF.add hkl).add (light_arch s), fun v => le_add_of_nonneg_left
      (add_nonneg (hF0 v) (mul_nonneg hK (b.nonneg v)))⟩
  have deck (S : Cover L) (hS : S.SplitBy T) (hle : wide S ≤ W) :
      Deck S c E := by
    refine makeDeck hc (boo.mono hle) (fun v => (hFv v).mono le_rfl
      (exp_le_exp.mpr ((le_add_of_nonneg_right (mul_nonneg hK (b.nonneg v))).trans
        (le_add_of_nonneg_right (hs v))))) (hw (hS.budget hT))
      (fun v => (le_add_of_nonneg_left (hF0 v)).trans (le_add_of_nonneg_right (hs v)))
  have pos (S : Cover L) : 1 ≤ wide S := (cap_lt_wide S).trans_le' (Nat.zero_le _)
  refine ⟨E, ⟨boo.mono (Nat.mul_le_mul (cap_lt_wide A).le (cap_lt_wide T).le),
    deck A hA (Nat.le_mul_of_pos_right _ (pos T)),
    deck T hT.left (Nat.le_mul_of_pos_left _ (pos A))⟩, ?_⟩
  let z := log (A.deg + T.deg + 2)
  have hz : a ≤ a / log 2 * z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    exact mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (le_add_of_nonneg_left (by positivity))) ha
  have hl : mean loss ≤ C*z :=
    b.cost.trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (by simp)) (zero_le_one.trans hC))
  unfold E
  rw [mean_add (hF.add hkl) (light_arch s), mean_arch, mean_add hF hkl, mean_mul _ (show Light loss from b.light)]
  unfold s W
  unfold a z at *
  linear_combination hz + K * hl + log_wide A T

/-! ## Cost manipulation -/

open Module Function
open scoped TensorProduct

-- synthesis for tensor products of quotients etc.
set_option maxSynthPendingDepth 8

namespace Book
variable (b : Book E n)
include b

theorem scaled {m : ℕ} (hm : m ≤ n) {p x : ℝ} (hp : 0 ≤ p) (hx : x ≤ p * mean E) :
    m * x ≤ p * err E n := by
  unfold err
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx (by positivity) |>.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mul_nonneg hp b.mean_nonneg))

theorem scale_exp {m : ℕ} (hm : m ≤ n) (p : ℕ) :
    m * mean (fun v => (p : ℝ)*E v) ≤ p * err E n := by
  rw [mean_mul _ b.light]
  exact b.scaled hm (by positivity) le_rfl

theorem log_small {m : ℕ} (hm : m ≤ n) : log m ≤ mean E :=
  (mean_arch _).symm.trans_le <| mean_mono (light_arch _) b.light
    (fun v => b.arch_lt v (Nat.le_succ_of_le hm))

theorem sized {m : ℕ} (hm : m ≤ n) {x : ℝ} (hx : x ≤ mean E) :
    m*x ≤ err E n := by simpa using b.scaled hm zero_le_one (by simpa using hx)

variable {U V W : Type} [AddCommGroup U] [Module qbar U]
  [AddCommGroup V] [Module qbar V] [FiniteDimensional qbar V]
  [AddCommGroup W] [Module qbar W]
  {i : U →ₗ[qbar] V} {j : V →ₗ[qbar] W}
  {f : Place → U → ℝ} {g : Place → V → ℝ} {h : Place → W → ℝ}

section
variable (d : rankOf V ≤ n) (hf : Good f) (hg : Good g) (hh : Good h)
  (hi : Function.Injective i) (hj : Surjective j) (he : LinearMap.ker j = LinearMap.range i)
  (p q : ℕ)
include d hf hg hh hi hj he

theorem middle_le
    (hp : ∀ v x, g v (i x) ≤ exp (E v)^p * f v x)
    (hq : ∀ v y, quotient (g v) j y ≤ exp (E v)^q * h v y) :
    cost g ≤ cost f + cost h + (p+q : ℝ)*err E n := by
  refine (hg.cost_exact_le_of_bound hf hh hi hj (LinearMap.exact_iff.mpr he)
    (b.light.const_mul (p : ℝ)) (b.light.const_mul (q : ℝ))
    (by simpa only [exp_nat_mul]) (by simpa only [exp_nat_mul])).trans ?_
  linear_combination
    b.scale_exp ((LinearMap.finrank_le_finrank_of_injective hi).trans d) p +
    b.scale_exp ((LinearMap.finrank_le_finrank_of_surjective hj).trans d) q

theorem le_middle
    (hp : ∀ v x, f v x ≤ exp (E v)^p * g v (i x))
    (hq : ∀ v y, h v (j y) ≤ exp (E v)^q * g v y) :
    cost f + cost h ≤ cost g + (p+q+1 : ℝ)*err E n := by
  refine (hg.le_cost_exact_of_bound hf hh hi hj (LinearMap.exact_iff.mpr he)
    (b.light.const_mul (p : ℝ)) (b.light.const_mul (q : ℝ))
    (by simpa only [exp_nat_mul]) (by simpa only [exp_nat_mul])).trans ?_
  have di := (LinearMap.finrank_le_finrank_of_injective hi).trans d
  linear_combination
    b.scale_exp di p + b.sized di (b.log_small d) +
    b.scale_exp ((LinearMap.finrank_le_finrank_of_surjective hj).trans d) q
end

theorem detected (d : rankOf V ≤ n) (hg : Good g) (hh : Good h)
    (hj : Surjective j)
    (hq : ∀ v y, h v (j y) ≤ exp (E v)^3 * g v y)
    {D : Place → ℝ} (det : Detect g D) (bd : Light D) (hd : mean D ≤ 3 * mean E) :
    cost h ≤ cost g + 8 * err E n := by
  let S := LinearMap.ker j
  have hs := hg.submodule S
  have h1 := b.le_middle d hs hg hh S.subtype_injective hj
    (Submodule.range_subtype _).symm 0 3 (by simp) hq
  have ds := S.finrank_le.trans d
  push_cast at h1
  linear_combination h1 + (det.submodule S).le_cost hs bd +
    b.scaled ds (by norm_num) hd + b.sized ds (b.log_small ds)
end Book

theorem swap_err {d m n : ℕ} (hd : d ≤ m) (h : 0 ≤ mean E) {x p : ℝ}
    (hp : 0 ≤ p) (hx : x ≤ p * err E n) :
    d*x ≤ p*err E (m*n) := by
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  unfold err
  rw [Nat.cast_mul, mul_left_comm, ← mul_assoc (d:ℝ)]
  gcongr

theorem swap_err' {d m n : ℕ} (hd : d ≤ n) (h : 0 ≤ mean E) {x p : ℝ}
    (hp : 0 ≤ p) (hx : x ≤ p * err E m) :
    d*x ≤ p*err E (m*n) :=
  Nat.mul_comm n m ▸ swap_err hd h hp hx

theorem len_twist (L : Line qbar) : len L ≤ twistCap L := by
  unfold len top B twistCap D
  omega

/-! ## Cost transport in the twist, by ordinary evaluation -/

namespace Deck
variable (a : Deck A c E)
include a

theorem good (n) : Good (P := Place) (gw A c n) := gw_good Place a.ord n
theorem hgood : Good (P := Place) (gh A c) := gh_good Place a.ord

theorem transport (hn : D L ≤ n) (hl : n < len L) :
    wc A c n - base A c ≤ 7 * err E (cap A) ∧
    base A c - wc A c n ≤ 2 * err E (cap A) := by
  let j := n - D L
  have e : j + D L = n := Nat.sub_add_cancel hn
  have ez : (j : ℤ) + D L = n := by omega
  have hi := A.Wshift_injective c j ez.le
  have he := A.frame.ker_Wjets a.ord ez
  have hj : Surjective (A.Wjets n c j) := A.frame.Wjets_surjective a.ord fun i => by
    have := A.frame.wt_le i
    unfold D at e; omega
  have dn := dim_bound A (hl.trans_le (len_twist L))
  have dj := (LinearMap.finrank_le_finrank_of_surjective hj).trans dn
  rw [finrank_fintype_fun_eq_card] at dj
  unfold base wc costOf
  constructor
  · have h := a.middle_le dn (a.good _) (a.good _) good_sup hi hj he 0 7
      (fun v x => by rw [pow_zero, one_mul, gw_shift v e])
      (fun v y => by
        obtain ⟨x,rfl,hx⟩ := (a.station v).jets_lift hl e.le y
        exact (gw_semi.quotient_le _ _).trans hx)
    simp only [Nat.cast_zero, Nat.cast_ofNat] at h
    linear_combination h + cost_sup_le_zero (P := Place) (ι := J A c j)
  · have h := a.le_middle dn (a.good _) (a.good _) good_sup hi hj he 0 0
      (fun v x => by rw [pow_zero, one_mul, gw_shift v e])
      (fun v x => by rw [pow_zero, one_mul]; exact gw_jets v (by omega) x)
    simp only [Nat.cast_zero] at h
    linear_combination h + le_cost_sup (P := Place) (ι := J A c j) + a.sized dj (a.log_small dj)

theorem longer (hn : D L ≤ n) (hl : n < len L) {l : ℕ}
    (hl₁ : n < l) (hl₂ : l ≤ len L) :
    jetCost A c n l ≤ base A c + 8 * err E (cap A) := by
  refine ((jetGauge_good Place a.ord hl₁).cost_le_add (a.good _) a.light
    (fun v => (a.station v).gw_long hl hl₂)).trans ?_
  linear_combination (a.transport hn hl).1 +
    a.sized (dim_bound A (hl.trans_le (len_twist L))) le_rfl

end Deck

theorem b_len (L : Line qbar) : B L < len L := by unfold len top; omega
theorem d_b (L : Line qbar) : D L ≤ B L := Nat.le_add_right ..
theorem b_cap (L : Line qbar) : B L < twistCap L := (b_len L).trans_le (len_twist L)

/-! ## The boundary costs -/

theorem Deck.boundary_cost (a : Deck A c E) :
    costOf (gh A c) ≤ 11 * err E (cap A) := by
  have h := a.le_middle (dim_bound A (b_cap L)) (a.good (D L)) (a.good _) a.hgood
    (mulPunct_injective A le_rfl) (toH_surjective A) (Submodule.ker_mkQ _) 3 0
    (fun v => (a.station v).le_punct _ (b_len L))
    (fun v x => by rw [pow_zero, one_mul]; exact gw_semi.quotient_le _ _)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at h
  linear_combination h + (a.transport (d_b L) (b_len L)).1

namespace Joint

variable {T : Cover L} {f : Fin A.deg → A →ₐ[L.R] T}
variable (b : Joint A T c E)
include b

theorem igood (f : Fin A.deg → A →ₐ[L.R] T) : Good (P := Place) (gi f c) :=
  gi_good Place f b.rhs.ord

theorem egood (hc : Contains f) : Good (P := Place) (hc.ge c) :=
  hc.ge_good Place b.rhs.ord

theorem edge_cost (hc : Contains f) :
    costOf (hc.ge c) ≤ 30 * err E (cap A * cap T) := by
  obtain ⟨e,s,he⟩ := hc.edge_descent
  have ha := b.lhs.hgood
  have ht := b.rhs.hgood
  have d := b.lhs.detect.tensor b.rhs.detect ha ht
  refine (b.detected (dim_H_tensor A T) (ha.tensor ht) (b.egood hc) s
    (fun v => (b.lhs.station v).descent_le (b.rhs.station v) hc e he)
    d ((b.light.add b.light).add (light_arch _)) ?_).trans ?_
  · rw [mean_add (b.light.add b.light) (light_arch _), mean_add b.light b.light, mean_arch]
    linear_combination b.rhs.log_small (dim_H T)
  · linear_combination (ha.cost_tensor ht).1 +
      swap_err' (dim_H T) b.mean_nonneg (by norm_num) b.lhs.boundary_cost +
      swap_err (dim_H A) b.mean_nonneg (by norm_num) b.rhs.boundary_cost

/-- The image has bulk contribution from the splitting cover only. -/
theorem image_cost (hc : Contains f) :
    costOf (gi f c) ≤ A.deg * base T c + 40 * err E (cap A * cap T) := by
  have gm := b.rhs.good (mid L)
  have h := b.middle_le (dim_image f) gm.copies (b.igood f) (b.egood hc)
    hc.bulk_injective hc.toEdge_surjective (Submodule.ker_mkQ _) 3 0
    (fun v => Station.bulk_le (b.rhs.station v) hc)
    (fun v z => by rw [pow_zero, one_mul])
  simp only [Nat.cast_ofNat, Nat.cast_zero] at h
  have hh := (gm.cost_copies (κ := Fin A.deg)).1
  rw [Fintype.card_fin] at hh
  have t := (b.rhs.transport (n := mid L) (Nat.le_add_left ..)
    (by unfold mid len top B; omega)).1
  have hd : A.deg ≤ cap A := Nat.le_mul_of_pos_left _ (by unfold twistCap D; omega)
  linear_combination h + hh + b.edge_cost hc + swap_err hd b.mean_nonneg (by norm_num) t

/-! ## The diagonal sequence and conclusion -/

theorem tw_good (n : ℕ) : Good (P := Place) (gtw A T c n) :=
  gtw_good Place b.lhs.ord b.rhs.ord n

theorem along (hf : Splits f) :
    costOf (gtw A T c (B L)) ≤
      costOf (gtw A T c (pred L)) + A.deg * base T c + 54 * err E (cap A * cap T) := by
  let u := Classical.ofNonempty (α := Place)
  have h := b.middle_le (dim_TW A T (b_cap L)) (b.tw_good (pred L)) (b.tw_good (B L)) (b.igood f)
    ((b.lhs.station u).diff_injective (b.rhs.station u))
    (show Surjective (onto f) from LinearMap.surjective_rangeRestrict _)
    ((b.lhs.station u).ker_onto (b.rhs.station u) hf) 2 12
    (fun v => (b.lhs.station v).diff_le (b.rhs.station v) (b_len L))
    (fun v y => by
      obtain ⟨x,rfl,hx⟩ := (b.lhs.station v).onto_lift (b.rhs.station v) hf y
      exact (((b.tw_good (B L)).seminorm v).quotient_le _ _).trans hx)
  simp only [Nat.cast_ofNat] at h
  linear_combination h + b.image_cost (contains f hf)

theorem approx_term (hn : D L ≤ n) (hl : n < len L) :
    costOf (gtw A T c n) - term A T c n ≤ 14 * err E (cap A * cap T) ∧
    term A T c n - costOf (gtw A T c n) ≤ 5 * err E (cap A * cap T) := by
  have a := b.lhs.transport hn hl
  have t := b.rhs.transport hn hl
  have l := hl.trans_le (len_twist L)
  have d := dim_TW A T l
  have h := (b.lhs.good n).cost_tensor (b.rhs.good n)
  unfold term
  constructor
  · linear_combination h.1 +
      swap_err' (dim_bound T l) b.mean_nonneg (by norm_num) a.1 +
      swap_err (dim_bound A l) b.mean_nonneg (by norm_num) t.1
  · linear_combination h.2 + b.sized d (b.log_small d) +
      swap_err' (dim_bound T l) b.mean_nonneg (by norm_num) a.2 +
      swap_err (dim_bound A l) b.mean_nonneg (by norm_num) t.2

theorem diagonal (hf : Splits f) :
    T.deg * base A c ≤ 73 * err E (cap A * cap T) := by
  have hp : D L ≤ pred L := Nat.le_add_right ..
  have jump (A : Cover L) : rankOf (A.W (B L)) = rankOf (A.W (pred L)) + A.deg := by
    have := dim_jump A (pred L) 1 hp
    rw [one_mul] at this
    exact this
  have e : term A T c (B L) - term A T c (pred L) =
      T.deg * base A c + A.deg * base T c := by
    rw [term, term, jump, jump]
    simp only [Nat.cast_add]
    ring
  linear_combination b.along hf + (b.approx_term (d_b L) (b_len L)).2 +
    (b.approx_term hp ((Nat.lt_succ_self _).trans (b_len L))).1 - e

end Joint

theorem joint_bound {T : Cover L} (b : Joint A T c E) (hf : A.SplitBy T) (hT : T.Regular)
    (hn : D L ≤ n) (hl : n < len L) {l : ℕ} (hl₁ : n < l) (hl₂ : l ≤ len L) :
    jetCost A c n l ≤ ((73 * twistCap L + 8) * twistCap L) * A.deg * mean E := by
  obtain ⟨f,hf⟩ := hf
  have d := b.diagonal hf
  have t := b.lhs.longer hn hl hl₁ hl₂
  have ht : 0 < (T.deg : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT.right
  unfold err cap at d t
  simp only [Nat.cast_mul] at d t ⊢
  apply le_of_mul_le_mul_left _ ht
  linear_combination d + (T.deg : ℝ) * t

theorem assemblyStepHeight [WindowKit] : DetCost where
  spec L c hc := by
    obtain ⟨C,hC,h⟩ := exists_joint hc
    let K := ((73 : ℝ) * twistCap L + 8) * twistCap L
    have ht : 1 ≤ (twistCap L : ℝ) := by
      exact_mod_cast show 1 ≤ twistCap L by unfold twistCap D; omega
    have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by linarith) ht
    refine ⟨K*C, one_le_mul_of_one_le_of_one_le hk hC, ?_⟩
    intro A T hf hT n hn hn' l hl hl'
    obtain ⟨E,b,hE⟩ := h A T hf hT
    have e : len L = 4 * (L.d.natDegree + 1) + 2 := by unfold len top B D; omega
    refine (joint_bound b hf hT hn (by omega) hl (by omega)).trans ?_
    have hk' : 0 ≤ K := zero_le_one.trans hk
    change K * _ * _ ≤ _
    linear_combination (K * A.deg) * hE

end Short
end RCost
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_FiberField
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.WBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wshift_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Field of the fiber

Consider the field generated by all values of fiber points, inside an
algebraically closed field extension of a field containing the base point.
In characteristic zero this field is finite Galois. If a regular trivializer
is given, the degree of the field divides the trivializer degree; without
one, we can use the factorial of the cover degree.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {K : Type} [Field K] (ι : k →+* K) (x : K) (E : Type) [Field E] [Algebra K E]

variable {A ι x E}

variable {E' : Type} [Field E'] [Algebra K E']

variable (A ι x)

theorem bijective_pushFiberOver [IsAlgClosed E] (σ : E →ₐ[K] E') :
    Function.Bijective (pushFiberOver σ : A.FiberOver ι x E → _) := by
  have h : σ.toRingHom.comp ((algebraMap K E).comp ι) = (algebraMap K E').comp ι :=
    DFunLike.ext _ _ fun _ => σ.commutes _
  let e := A.mapFiberOf σ.toRingHom h (σ.commutes x)
  have he : ∀ p, pushFiberOver σ p = e p := fun _ =>
    Subtype.ext (Sol.ext fun _ => (A.mapFiberOf_apply ..).symm)
  rw [funext he]
  exact e.bijective

theorem map_fiberField_le (σ : E →ₐ[K] E') :
    (A.fiberField ι x E).map σ ≤ A.fiberField ι x E' := by
  rw [IntermediateField.map_le_iff_le_comap, fiberField_le_iff]
  exact fun p a => mem_fiberField (pushFiberOver σ p) a

theorem map_fiberField [IsAlgClosed E] (σ : E →ₐ[K] E') :
    (A.fiberField ι x E).map σ = A.fiberField ι x E' := by
  refine (A.map_fiberField_le ι x σ).antisymm ?_
  rw [fiberField_le_iff]
  intro p a
  obtain ⟨p, rfl⟩ := (A.bijective_pushFiberOver ι x σ).2 p
  exact ⟨_, mem_fiberField p a, rfl⟩

variable (E)

instance normal_fiberField [IsAlgClosed E] : Normal K (A.fiberField ι x E) := by
  let σ : AlgebraicClosure K →ₐ[K] E := IsAlgClosed.lift
  have h : Normal K (A.fiberField ι x (AlgebraicClosure K)) :=
    IntermediateField.normal_iff_forall_map_le.mpr fun _ => A.map_fiberField_le ι x _
  rw [← A.map_fiberField ι x σ]
  exact Normal.of_algEquiv ((A.fiberField ι x (AlgebraicClosure K)).equivMap σ)

instance isGalois_fiberField [IsAlgClosed E] [CharZero K] :
    IsGalois K (A.fiberField ι x E) := by
  exact .mk

section Action

local notation "M" => A.fiberField ι x E
variable {A ι x E}

variable (A ι x E)

variable {A ι x E}

variable (A ι x E)

theorem fiberPerm_injective : Function.Injective (A.fiberPerm ι x E) := by
  intro σ τ h
  apply AlgEquiv.coe_toAlgHom_injective
  apply IntermediateField.adjoin_algHom_ext
  rintro _ ⟨p, a, rfl⟩
  exact Subtype.ext <| congrArg (fun π : Equiv.Perm (A.FiberOver ι x E) => (π p).val a) h

instance finiteDimensional_fiberField [IsAlgClosed E] [CharZero K] :
    FiniteDimensional K M := by
  have : Finite (M ≃ₐ[K] M) := Finite.of_injective _ (A.fiberPerm_injective ι x E)
  exact IsGalois.finiteDimensional_of_finite ..

end Action

theorem finrank_fiberField_dvd_factorial [IsAlgClosed E] [CharZero K] :
    Module.finrank K (A.fiberField ι x E) ∣ A.deg.factorial := by
  classical
  rw [← IsGalois.card_aut_eq_finrank]
  refine (Subgroup.card_dvd_of_injective _ (A.fiberPerm_injective ι x E)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  exact Nat.factorial_dvd_factorial (A.card_fiber_le ..)

theorem card_fiberOver [IsAlgClosed E] (hx : L.d.eval₂ ι x ≠ 0) :
    Fintype.card (A.FiberOver ι x E) = A.deg :=
  A.card_fiber (by rw [← Polynomial.hom_eval₂]; simpa using hx)

private theorem dvd_of_free (G X : Type*) [Group G] [MulAction G X]
    (h : ∀ x : X, ∀ g g' : G, g • x = g' • x → g = g') :
    Nat.card G ∣ Nat.card X := by
  let s := MulAction.orbitRel G X
  let f : G × Quotient s → X := fun (g, q) => g • q.out
  have hf (g : G) (q : Quotient s) : Quotient.mk s (f (g, q)) = q :=
    Eq.trans (Quotient.sound (show s (f (g, q)) q.out from ⟨g, rfl⟩)) (Quotient.out_eq q)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨g, q⟩ ⟨g', q'⟩ e
      have hq : q = q' := (hf g q).symm.trans ((congrArg (Quotient.mk s) e).trans (hf _ _))
      subst q'
      exact Prod.ext (h _ _ _ e) rfl
    · intro x
      obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk s x)).symm
      exact ⟨(g, Quotient.mk s x), hg⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod]
  exact dvd_mul_right _ _

variable {A} {T : Cover L}

theorem fiberPerm_pull
    (f : A →ₐ[L.R] A)
    (σ : A.fiberField ι x E ≃ₐ[K] A.fiberField ι x E) (p : A.FiberOver ι x E) :
    A.fiberPerm ι x E σ (pullFiber f p) =
      pullFiber f (A.fiberPerm ι x E σ p) :=
  rfl

variable [IsAlgClosed E]

theorem Regular.finrank_fiberField_dvd [CharZero K]
    (h : A.Regular) (hx : L.d.eval₂ ι x ≠ 0) :
    Module.finrank K (A.fiberField ι x E) ∣ A.deg := by
  rw [← IsGalois.card_aut_eq_finrank, ← A.card_fiberOver ι x E hx, ← Nat.card_eq_fintype_card]
  let := A.fiberAction ι x E
  refine dvd_of_free _ _ ?_
  intro p σ τ he
  change A.fiberPerm ι x E σ p = A.fiberPerm ι x E τ p at he
  apply A.fiberPerm_injective
  apply Equiv.ext
  intro q
  obtain ⟨f, hf⟩ := h.1
  obtain ⟨i, rfl⟩ := (hf p).2 q
  rw [fiberPerm_pull, fiberPerm_pull, he]

variable {ι x E}

theorem SplitBy.fiberField_le_adjoin
    (hs : A.SplitBy T) (p : T.FiberOver ι x E) :
    A.fiberField ι x E ≤ IntermediateField.adjoin K (Set.range p.val) := by
  rw [fiberField_le_iff]
  intro q a
  obtain ⟨f, hf⟩ := hs
  obtain ⟨i, rfl⟩ := (hf p).2 q
  exact IntermediateField.subset_adjoin K _ ⟨f i a, rfl⟩

theorem Regular.fiberField_eq
    (h : A.Regular) (p : A.FiberOver ι x E) :
    A.fiberField ι x E = IntermediateField.adjoin K (Set.range p.val) := by
  refine (h.1.fiberField_le_adjoin p).antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨a, rfl⟩
  exact mem_fiberField p a

variable (ι x E)

theorem SplitBy.fiberField_le
    (hs : A.SplitBy T) (hT : T.Regular) (hx : L.d.eval₂ ι x ≠ 0) :
    A.fiberField ι x E ≤ T.fiberField ι x E := by
  have hp : Nonempty (T.FiberOver ι x E) := by
    rw [← Fintype.card_pos_iff, T.card_fiberOver ι x E hx]
    exact Nat.pos_of_ne_zero hT.2
  obtain ⟨p⟩ := hp
  rw [hT.fiberField_eq p]
  exact hs.fiberField_le_adjoin p

theorem SplitBy.finrank_fiberField_dvd [CharZero K]
    (hs : A.SplitBy T) (hT : T.Regular) (hx : L.d.eval₂ ι x ≠ 0) :
    Module.finrank K (A.fiberField ι x E) ∣ T.deg :=
  (IntermediateField.finrank_dvd_of_le_right (hs.fiberField_le ι x E hT hx)).trans
    (hT.finrank_fiberField_dvd ι x E hx)

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_RationalGrowth
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Growth bounds over normed fields

Elementary inequalities for use in finite cover estimates. DFT bounding
coefficients by values. Bounding moduli by power sums. Growth of complex
sheet values in terms of distance from punctures.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace DiskEstimates

open Polynomial Filter
open scoped Topology

/-! ## Dense values and left limits -/

section

variable (K : Type*) [NontriviallyNormedField K] [IsAlgClosed K]

theorem lt_norm_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ a : K, x < ‖a‖ ∧ ‖a‖ < y := by
  rcases hx.eq_or_lt with h|hx
  · subst x
    exact NormedField.exists_norm_lt K hxy
  have hy := hx.trans hxy
  obtain ⟨b,hb⟩ := NormedField.exists_one_lt_norm K
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖b‖ ((one_lt_div hx).mpr hxy)
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact (not_lt_of_ge hb.le) hn
  obtain ⟨m,hm,hm'⟩ := exists_mem_Ico_zpow (pow_pos hx n) hb
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (b^(m+1)) (Nat.pos_of_ne_zero hn0)
  refine ⟨a, (pow_lt_pow_iff_left₀ hx.le (norm_nonneg _) hn0).mp ?_,
    (pow_lt_pow_iff_left₀ (norm_nonneg _) hy.le hn0).mp ?_⟩
  · rwa [← norm_pow, ha, norm_zpow]
  · rw [← norm_pow, ha, norm_zpow, zpow_add_one₀ (by linarith)]
    calc
      _ ≤ x ^ n * ‖b‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
      _ < y ^ n := by rwa [← lt_div_iff₀' (pow_pos hx n), ← div_pow]

theorem frequently_norm {r : ℝ} (hr : 0 < r) :
    ∃ᶠ x in 𝓝 r, 0 < x ∧ x < r ∧ ∃ a : K, ‖a‖ = x := by
  refine Frequently.filter_mono ((nhdsLT_basis r).frequently_iff.mpr fun y hy => ?_)
    nhdsWithin_le_nhds
  obtain ⟨a,h,h'⟩ := lt_norm_lt K (le_max_left ..) (max_lt hr hy)
  obtain ⟨h,h''⟩ := max_lt_iff.mp h
  exact ⟨_,⟨h'',h'⟩,h,h',a,rfl⟩

end

/-! ## Fourier bound -/

theorem fourier_coeff {K : Type*} [Field K] (p : K[X])
    {n : ℕ} (hn : p.natDegree < n) {z : K} (hz : IsPrimitiveRoot z n)
    {i : ℕ} (hi : i < n) (a : K) :
    p.coeff i * a^i * n =
      ∑ j ∈ Finset.range n, p.eval (a * z^j) / (z^i)^j := by
  have hz0 := hz.ne_zero (by omega)
  simp_rw [eval_eq_sum_range' hn, Finset.sum_div, mul_pow, ← mul_assoc, mul_div_assoc]
  rw [Finset.sum_comm]
  have term (j k : ℕ) :
      (z ^ j) ^ k / (z ^ i) ^ j = (z ^ k / z ^ i)^j := by rw [div_pow, pow_right_comm z]
  simp_rw [term, ← Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · simp [div_self (pow_ne_zero i hz0)]
  · intro k hk h
    have hne : z ^ k / z ^ i ≠ 1 :=
      fun hc ↦ h (hz.pow_inj (Finset.mem_range.mp hk) hi
        ((div_eq_one_iff_eq (pow_ne_zero i hz0)).mp hc))
    rw [geom_sum_eq hne, div_pow, pow_right_comm z k, pow_right_comm z i, hz.pow_eq_one]
    simp
  · exact fun h => (h (Finset.mem_range.mpr hi)).elim

theorem complex_averaging : Averaging ℂ := by
  intro m
  refine ⟨m+1, m.lt_succ_self, by rw [Complex.norm_natCast]; positivity, ?_⟩
  intro M f h
  rw [Complex.norm_natCast, mul_comm M]
  simpa using norm_sum_le_of_le (Finset.range (m+1)) (fun j _ => h j)

theorem ultra_averaging (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Averaging K := by
  intro m
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, m < n ∧ 1 ≤ ‖(n : K)‖ := by
    have h := IsUltrametricDist.norm_add_le_max ((m+1+1 : ℕ) : K) (-((m+1 : ℕ) : K))
    rw [norm_neg, ← sub_eq_add_neg] at h
    rw [Nat.cast_succ, add_sub_cancel_left, norm_one, ← Nat.cast_succ, le_max_iff] at h
    rcases h with h|h <;> exact ⟨_, by omega, h⟩
  refine ⟨n,hn,zero_lt_one.trans_le hn', fun M f h => ?_⟩
  have hM := (norm_nonneg _).trans (h 0)
  exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM
    (fun j _ => h j)).trans (le_mul_of_one_le_right hM hn')

/-- Coefficient bound from values on one circle. -/
theorem norm_coeff_mul_norm_pow_le {K : Type*} [NormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) (a : K) {M : ℝ}
    (h : ∀ t : K, ‖t‖ = ‖a‖ → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * ‖a‖^i ≤ M := by
  obtain ⟨n, hn, hn0, hav⟩ := hK (max i p.natDegree)
  have : NeZero (n : K) := ⟨norm_pos_iff.mp hn0⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  have hz1 : ‖z‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (show n ≠ 0 by omega), ← norm_pow,
        hz.pow_eq_one, norm_one]
  rw [← mul_le_mul_iff_left₀ hn0, ← norm_pow, ← norm_mul, ← norm_mul,
      fourier_coeff p (by omega) hz (by omega)]
  refine hav _ _ fun j => ?_
  rw [norm_div, norm_pow, norm_pow, hz1, one_pow, one_pow, div_one]
  exact h _ (by rw [norm_mul, norm_pow, hz1, one_pow, mul_one])

theorem norm_coeff_mul_pow_le {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) {r M : ℝ} (hr : 0 < r)
    (h : ∀ t : K, ‖t‖ < r → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * r^i ≤ M := by
  refine le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul (tendsto_id.pow i)) tendsto_const_nhds ?_
  apply (frequently_norm K hr).mono
  rintro _ ⟨-,h',a,rfl⟩
  exact norm_coeff_mul_norm_pow_le hK p a (fun t ht => h t (ht ▸ h')) i

/-- You can exclude finitely many bad centers when bounding values in an open set. -/
theorem norm_eval_le_of_exclusions {K : Type*} [NontriviallyNormedField K]
    {U : Set K} (hU : IsOpen U) (p : K[X]) {M : ℝ} {S : Set K} (hS : S.Finite)
    (h : ∀ t ∈ U, t ∉ S → ‖p.eval t‖ ≤ M)
    {t : K} (ht : t ∈ U) : ‖p.eval t‖ ≤ M := by
  apply le_of_tendsto (p.continuous.norm.continuousWithinAt (s := {t}ᶜ))
  have : ∀ᶠ s in 𝓝[≠] t, s ∉ S := nhdsNE_le_cofinite _ (show Sᶜ ∈ cofinite by simpa)
  filter_upwards [this, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ht)] with s hs hs' using h s hs' hs

/-! ## Spectral radius by traces

If all the power sums tend to zero then 1 can't be among the points:
apply a polynomial in the shift operator to annihilate all points except 1.
-/

section

variable {K : Type*} [NormedField K] [CharZero K] {I : Type*} [Fintype I]

theorem ne_one_of_power_sums_tendsto {x : I → K}
    (h : Tendsto (fun n : ℕ => ∑ i, x i ^ n) atTop (𝓝 0)) (i : I) :
    x i ≠ 1 := by
  classical
  have recstep (s : Finset I) : Tendsto
      (fun n : ℕ => ∑ j, x j ^ n * ∏ k ∈ s, (x j - x k)) atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | @insert k s hk ih =>
      have h1 := ih.comp (tendsto_add_atTop_nat 1)
      have h2 := h1.sub (ih.mul_const (x k))
      rw [zero_mul, sub_zero] at h2
      apply h2.congr
      intro n
      rw [Function.comp_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_insert hk, pow_succ]
      ring
  intro hi
  let s := Finset.univ.filter fun j => x j ≠ 1
  let t := Finset.univ.filter fun j => x j = 1
  let c := ∏ k ∈ s, (1 - x k)
  have ht : 0 < t.card := Finset.card_pos.mpr ⟨i, by simp [t,hi]⟩
  have hc : c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr
      (Ne.symm (Finset.mem_filter.mp hk).2)
  have hc' : t.card • c ≠ 0 := by
    rw [nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast ht.ne') hc
  apply hc'
  refine tendsto_nhds_unique tendsto_const_nhds ((recstep s).congr fun n => ?_)
  rw [← Finset.sum_filter_of_ne (p := fun j => x j = 1)]
  · exact Finset.sum_eq_card_nsmul fun j hj => by
      rw [(Finset.mem_filter.mp hj).2, one_pow, one_mul]
  · intro j hj hne
    by_contra he
    exact right_ne_zero_of_mul hne <| Finset.prod_eq_zero
      (show j ∈ s from Finset.mem_filter.mpr ⟨hj,he⟩) (sub_self _)

/-- Bound moduli by power sum estimates, allowing an affine-linear prefactor. -/
theorem le_of_norm_power_sums_affine {x : I → K} {M a b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ (a*n+b)*M^n) (i : I) :
    ‖x i‖ ≤ M := by
  by_contra! hx
  have hxi : 0 < ‖x i‖ := hM.trans_lt hx
  apply ne_one_of_power_sums_tendsto (x := fun j => x j / x i) _ i
  · exact div_self (norm_pos_iff.mp hxi)
  have h0 : 0 ≤ M / ‖x i‖ := by positivity
  have h1 := (div_lt_one hxi).mpr hx
  have ht : Tendsto (fun n : ℕ => (a*n+b)*(M / ‖x i‖)^n) atTop (𝓝 0) := by
    simpa only [add_mul, mul_assoc, pow_one, mul_zero, add_zero] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 h0 h1).const_mul a).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul b)
  refine squeeze_zero_norm (fun n => ?_) ht
  simp_rw [div_pow]
  rw [← Finset.sum_div, norm_div, norm_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h n) (by positivity)

theorem le_of_norm_power_sums {x : I → K} {M b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ b*M^n) (i : I) :
    ‖x i‖ ≤ M :=
  le_of_norm_power_sums_affine (a := 0) (b := b) hM (by simpa) i

end

section

variable {K : Type*} [NormedField K]

theorem norm_eval_le {p : K[X]} {n : ℕ} (hn : p.natDegree ≤ n)
    {r M : ℝ} (hr : 0 < r) (h : ∀ i, ‖p.coeff i‖ * r ^ i ≤ M)
    (t : K) {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) :
    ‖p.eval t‖ ≤ (n+1 : ℝ) * (M * s^n) := by
  have hM : 0 ≤ M := (by positivity : 0 ≤ ‖p.coeff 0‖ * r ^ 0).trans (h 0)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  have hs0 : 0 ≤ s := by linarith
  have hbound (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ‖p.coeff i * t ^ i‖ ≤ M * s^n := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖p.coeff i‖ * (r*s)^i := by gcongr
      _ ≤ M * s^n := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul (h _) (pow_le_pow_right₀ hs (Nat.le_of_lt_succ
          (Finset.mem_range.mp hi))) (by positivity) hM
  simpa using norm_sum_le_of_le _ hbound

/-- Evaluate power sum polynomials of linearly increasing degree.
Pointwise evaluation loses a linear factor, which doesn't affect the conclusion. -/
theorem norm_le_of_power_sum_polynomials [CharZero K] {I : Type*} [Fintype I]
    {x : I → K} {t : K} (p : ℕ → K[X])
    {n : ℕ} (hn : ∀ m, (p m).natDegree ≤ n*m)
    (hp : ∀ m, (p m).eval t = ∑ i, x i ^ m)
    {r M C : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (h : ∀ m i, ‖(p m).coeff i‖ * r ^ i ≤ C * M^m)
    {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) (i : I) :
    ‖x i‖ ≤ M * s^n := by
  have hs0 : 0 ≤ s := by linarith
  refine le_of_norm_power_sums_affine (a := n*C) (b := C)
    (by positivity) (fun m => ?_) i
  rw [← hp m]
  refine (norm_eval_le (hn m) hr (h m) t hs ht).trans (le_of_eq ?_)
  rw [mul_pow M, pow_mul, Nat.cast_mul]
  ring

/-! ## Rational growth -/

/-- Lower bound at distance at least r from all roots. -/
theorem norm_eval_ge {p : K[X]} (hp : p.Splits)
    {t : K} {r : ℝ} (hr : 0 ≤ r) (ht : ∀ a ∈ p.roots, r ≤ dist t a) :
    ‖p.leadingCoeff‖ * r ^ p.natDegree ≤ ‖p.eval t‖ := by
  rw [hp.eval_eq_prod_roots, norm_mul, hp.natDegree_eq_card_roots]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul,
        ← dist_eq_norm]
    exact mul_le_mul (ht _ (Multiset.mem_cons_self ..))
      (ih (fun _ ha => ht _ (Multiset.mem_cons_of_mem ha))) (by positivity) dist_nonneg

/-- Constant modulus on an ultrametric open disk free of roots. -/
theorem norm_eval_eq [IsUltrametricDist K] {p : K[X]} (hp : p.Splits)
    {c : K} {r : ℝ} (h : ∀ t, ‖t - c‖ < r → p.eval t ≠ 0)
    {t : K} (ht : ‖t - c‖ < r) :
    ‖p.eval t‖ = ‖p.eval c‖ := by
  have hr (a) (ha : a ∈ p.roots) : r ≤ ‖c - a‖ := by
    rw [norm_sub_rev]
    exact le_of_not_gt fun hc => h a hc (mem_roots'.mp ha).2
  rw [hp.eval_eq_prod_roots, hp.eval_eq_prod_roots, norm_mul, norm_mul]
  congr 1
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have ha := ht.trans_le (hr a (Multiset.mem_cons_self ..))
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        norm_mul, norm_mul, ih (fun _ hb => hr _ (Multiset.mem_cons_of_mem hb)),
        IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub t c a ha.ne,
        max_eq_right ha.le]

end

end DiskEstimates

open Polynomial

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_Growth
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.finiteDimensional_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Cover.isGalois_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.Cover.normal_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wshift_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsGauss.coe_evalClosed _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral norms and power sums

This file proves spectral growth and the trace test, as well as the Gauss criterion
and a bound for puncture leading coefficients. For growth, the trace of x^m is a
polynomial of degree at most n*m. Its coefficients are bounded by the value bounds
on a disk. Evaluating farther away gives power sum bounds. Taking all m is important:
we can ignore losses linear in m to get sharp bounds on the individual values.
-/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open DiskEstimates
open Polynomial hiding taylor

variable {k : Type} [Field k] [CharZero k] {L : Line k} {A : Cover L}

namespace Growth

variable {x : A}

theorem degree {n : ℕ} (hx : x ∈ A.W n) (m : ℕ) :
    (A.tracePoly (x^m)).natDegree ≤ n*m := by
  by_cases h : A.tracePoly (x^m) = 0
  · simp [h]
  have hp (i : ℕ) : x^i ∈ A.W (n*i) := by
    induction i with
    | zero => simpa using A.one_mem_W
    | succ i ih => simpa [pow_succ, mul_add] using mul_mem_W ih hx
  obtain ⟨F⟩ := A.exists_frame
  exact_mod_cast F.tracePoly_degree (hp m) h

variable {Ω : Type} [NontriviallyNormedField Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {r : ℝ}

theorem eval (hx : x ∈ A.reg) (m : ℕ) {z : Ω} (hz : L.d.eval₂ ι z ≠ 0) :
    (A.tracePoly (x^m)).eval₂ ι z = ∑ p : A.Fiber ι z, (p.val x)^m := by
  obtain ⟨F⟩ := A.exists_frame
  simpa using (A.isSplitting hz).eval₂_tracePoly F (A.reg.pow_mem hx m)

theorem growth_of_coeff {n : ℕ} (hx : x ∈ A.W n) (hr : 0 < r)
    {M C : ℝ} (hM : 0 ≤ M)
    (h : ∀ m i, ‖(Polynomial.taylor c ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ C * M^m)
    {s : ℝ} (hs : 1 ≤ s)
    (p : A.Pt ι) (hp : ‖A.z p - c‖ ≤ r * s) :
    ‖p x‖ ≤ M * s^n := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  refine norm_le_of_power_sum_polynomials
    (x := fun q : A.Fiber ι (A.z p) => q.val x) _ ?_ ?_ hr hM h hs hp ⟨p,rfl⟩
  · intro m
    rw [natDegree_taylor, natDegree_map]
    exact degree hx m
  · intro m
    rw [taylor_eval, sub_add_cancel, eval_map, eval hx.1 m (A.eval_isUnit p).ne_zero]

variable {C : ℝ} (av : Averaging Ω) (hs : SumLoss A ι C)
include av hs

theorem coeff_est (hx : x ∈ A.reg) (hr : 0 < r) {M : ℝ} (hM : 0 ≤ M)
    (h : A.spectralAt ι c r x ≤ M) (m i : ℕ) :
    ‖(Polynomial.taylor c ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ C * M^m := by
  refine norm_coeff_mul_pow_le av _ hr (fun t ht => ?_) i
  rw [taylor_eval]
  have hS := finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := ι) L.ne)
  have ht' : t + c ∈ Metric.ball c r := by simpa [dist_eq_norm] using ht
  refine norm_eval_le_of_exclusions Metric.isOpen_ball _ hS ?_ ht'
  intro z hz hd
  have hd : L.d.eval₂ ι z ≠ 0 := by
    rw [← eval_map]
    exact hd
  rw [eval_map, eval hx m hd]
  refine hs hd (pow_nonneg hM m) _ fun p => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((le_spectralAt hx p.val (by rw [p.property, ← dist_eq_norm]; exact le_of_lt hz)).trans h) m

theorem bounds : A.SpectralBounds ι C where
  growthAt hx _ _ hr p :=
    growth_of_coeff hx hr (spectralAt_nonneg ..)
      (coeff_est av hs hx.1 hr (spectralAt_nonneg ..) le_rfl)
      (le_max_left ..) p ((div_le_iff₀' hr).mp (le_max_right ..))
  testAt hx _ _ hr _ hM := by
    refine ⟨coeff_est av hs hx hr hM, fun h => spectralAt_le hM ?_⟩
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
    intro p hp
    simpa using growth_of_coeff hn hr hM h (s := 1) le_rfl p (by simpa)
  posAt {x} hx hne c _ hr := by
    contrapose! hne
    apply A.pt_ext ι
    intro p
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
    have h := growth_of_coeff hn hr le_rfl (coeff_est av hs hx hr le_rfl hne)
      (le_max_left ..) p ((div_le_iff₀' hr).mp (le_max_right ..))
    simpa using h

end Growth

theorem spectralBounds_complex (A : Cover L) (ι : k →+* ℂ) :
    A.SpectralBounds ι A.deg := by
  refine Growth.bounds complex_averaging ?_
  intro z hz M _ f h
  simpa [A.card_fiber hz] using norm_sum_le_of_le Finset.univ (fun p _ => h p)

variable {Ω : Type} [NontriviallyNormedField Ω]

theorem spectralBounds_ultra [IsAlgClosed Ω] [IsUltrametricDist Ω]
    (A : Cover L) (ι : k →+* Ω) :
    A.SpectralBounds ι 1 := by
  refine Growth.bounds (ultra_averaging _) ?_
  intro z _ M hm f h
  rw [one_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hm (fun p _ => h p)

section Leading

open LaurentSeries

variable {K : Type} [Field K] {ρ : k →+* K} {σ : K →+* Ω}

omit [CharZero k] in
theorem growth_subst (z : Option K) (e : ℕ+) (f : k[X]) {b : ℝ}
    (h : ∀ i, ‖(Polynomial.taylor (σ (z.getD 0)) (f.map (σ.comp ρ))).coeff i‖ ≤ b)
    (j : ℤ) :
    ‖σ ((L.subst ρ z e (algebraMap k[X] L.R f)).coeff j)‖ ≤ b := by
  have hb := (norm_nonneg _).trans (h 0)
  cases z with
  | none =>
    by_cases hj : ∃ n : ℕ, j = -(n : ℤ) * e
    · obtain ⟨n,rfl⟩ := hj
      rw [L.coeff_subst_none]
      simpa using h n
    · rw [L.coeff_subst_none_ne _ _ _ (not_exists.mp hj)]
      simpa
  | some z =>
    by_cases hj : ∃ n : ℕ, j = (n : ℤ) * e
    · obtain ⟨n,rfl⟩ := hj
      rw [L.coeff_subst_some, ← coeff_map, map_taylor, Polynomial.map_map]
      exact h n
    · rw [L.coeff_subst_some_ne _ _ _ _ (not_exists.mp hj)]
      simpa

theorem coeff_pow0 {x : K⸨X⸩} {j : ℤ} (h : HasOrder x j) (m : ℕ) :
    (x^m).coeff (m*j) = x.coeff j ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      (h.pow m).coeff_mul_add h, ih, pow_succ]

theorem Unwinds.initial_bound {z : Option K} {e : ℕ+} (h : A.Unwinds ρ z e)
    {loss : ℝ} (hs : A.SpectralBounds (σ.comp ρ) loss)
    {x : A} (hx : x ∈ A.reg) {j : ℤ}
    (hj : ∀ p : A.Branch ρ z e, HasOrder (p.val x) j)
    (p : A.Branch ρ z e) :
    ‖σ ((p.val x).coeff j)‖ ≤ A.spectralAt (σ.comp ρ) (σ (z.getD 0)) 1 x := by
  have : CharZero Ω := charZero_of_injective_ringHom (σ.comp ρ).injective
  refine le_of_norm_power_sums
    (x := fun q : A.Branch ρ z e => σ ((q.val x).coeff j)) (b := loss)
    (spectralAt_nonneg ..) ?_ p
  intro m
  obtain ⟨F⟩ := A.exists_frame
  have hb := (hs.testAt hx (c := σ (z.getD 0)) zero_lt_one (spectralAt_nonneg ..)).mp le_rfl m
  simp only [one_pow, mul_one] at hb
  have hb := growth_subst (L := L) z e _ hb (m*j)
  rw [F.algebraMap_tracePoly (A.reg.pow_mem hx m), Line.subst,
      h.isSplitting.trace, HahnSeries.coeff_sum, map_sum] at hb
  simpa only [_root_.map_pow, coeff_pow0 (hj _)] using hb

end Leading

/-! ## Gauss points of disks -/

section

variable {E : Type} [NormedField E]

namespace ReadsDisk

variable {ι : k →+* Ω} {c : Ω} {r : ℝ} {τ : k →+* E} {z : E}

omit [CharZero k] in
theorem standard [IsUltrametricDist Ω] {z : Ω} (hz : IsGauss ι z) :
    ReadsDisk ι 0 1 ι z where
  pos := zero_lt_one
  eval f := by simp [hz.norm_eval_le_iff]

omit [CharZero k] in
theorem scaled [IsUltrametricDist E] {σ : Ω →+* E}
    (hσ : ∀ a, ‖σ a‖ = ‖a‖) (hz : IsGauss σ z)
    (c : Ω) {s : Ω} (hs : 0 < ‖s‖) :
    ReadsDisk ι c ‖s‖ (σ.comp ι) (σ c + σ s * z) where
  pos := hs
  eval f := by
    have he : ((Polynomial.taylor c (f.map ι)).comp (C s * X)).eval₂ σ z =
        f.eval₂ (σ.comp ι) (σ c + σ s * z) := by
      rw [taylor_apply, eval₂_comp, eval₂_comp, eval₂_map]
      simp [add_comm]
    intro M
    rw [← he, hz.norm_eval_le_iff]
    simp only [comp_C_mul_X_coeff, hσ, norm_mul, norm_pow]

omit [CharZero k] in
theorem ne (h : ReadsDisk ι c r τ z) {f : k[X]} (hf : f ≠ 0) :
    f.eval₂ τ z ≠ 0 := by
  intro he
  have hc := (h.eval f).mp (show ‖_‖ ≤ 0 by simp [he])
  have : Polynomial.taylor c (f.map ι) = 0 := by
    ext i
    specialize hc i
    rw [← zero_mul (r^i), mul_le_mul_iff_left₀ (pow_pos h.pos i)] at hc
    simpa using hc
  exact hf (by simpa [taylor_eq_zero] using this)

variable [IsAlgClosed Ω] [IsUltrametricDist Ω]

theorem spectral_split [IsUltrametricDist E] (h : ReadsDisk ι c r τ z)
    {I : Type} [Fintype I] {p : I → A.Fiber τ z} (hp : A.IsSplitting p)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔ ∀ i, ‖(p i).val x‖ ≤ M := by
  obtain ⟨F⟩ := A.exists_frame
  rw [(A.spectralBounds_ultra ι).testAt hx h.pos hM]
  simp_rw [← h.eval, hp.eval₂_tracePoly F (A.reg.pow_mem hx _), _root_.map_pow]
  have : CharZero E := charZero_of_injective_ringHom τ.injective
  constructor
  · exact fun ht => le_of_norm_power_sums hM ht
  · intro hm m
    rw [one_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hM m) ?_
    intro i _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm i) m

theorem spectral [IsAlgClosed E] [IsUltrametricDist E] (h : ReadsDisk ι c r τ z)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔ ∀ p : A.Fiber τ z, ‖p.val x‖ ≤ M :=
  h.spectral_split (A.isSplitting (h.ne L.ne)) hx hM

omit [CharZero k] in
theorem norm_const (h : ReadsDisk ι c r τ z)
    (f : k[X]) {R : ℝ} (hr : r < R)
    (hd : ∀ w, ‖w - c‖ < R → f.eval₂ ι w ≠ 0)
    {w : Ω} (hw : ‖w - c‖ ≤ r) :
    ‖f.eval₂ ι w‖ = ‖f.eval₂ τ z‖ := by
  simp_rw [← eval_map] at hd
  have hs := IsAlgClosed.splits (f.map ι)
  rw [← eval_map, norm_eval_eq hs hd (hw.trans_lt hr)]
  apply le_antisymm
  · simpa [taylor_coeff_zero] using (h.eval f).mp le_rfl 0
  · refine (h.eval f).mpr (norm_coeff_mul_pow_le (ultra_averaging _) _ h.pos ?_)
    intro t ht
    rw [taylor_eval, norm_eval_eq hs hd (by simpa using ht.trans hr)]

end ReadsDisk

omit [CharZero k] in
theorem norm_pow_poly_smul {τ : k →+* E} (p : A.Pt τ)
    (f : k[X]) (n : ℕ) (x : A) :
    ‖p (f^n • x)‖ = ‖f.eval₂ τ (A.z p)‖^n * ‖p x‖ := by
  rw [Algebra.smul_def, _root_.map_mul, _root_.map_pow, _root_.map_pow, norm_mul, norm_pow,
    IsScalarTower.algebraMap_apply k[X] L.R A]
  congr 3
  exact L.sol_poly (A.res p) f

variable [IsAlgClosed Ω] [IsUltrametricDist Ω]

/-- In a smaller closed disk inside an ordinary open disk, also for nonregular x. -/
theorem ReadsDisk.bound_iff [IsAlgClosed E] [IsUltrametricDist E]
    {ι : k →+* Ω} {c : Ω} {r : ℝ} {τ : k →+* E} {z : E}
    (h : ReadsDisk ι c r τ z)
    {R : ℝ} (hr : r < R)
    (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0)
    (x : A) {M : ℝ} (hM : 0 ≤ M) :
    (∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M) ↔
      ∀ p : A.Fiber τ z, ‖p.val x‖ ≤ M := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg x
  have hn0 : 0 < ‖L.d.eval₂ τ z‖^n :=
    pow_pos (norm_pos_iff.mpr (h.ne L.ne)) n
  trans A.spectralAt ι c r (L.d^n • x) ≤ ‖L.d.eval₂ τ z‖^n * M
  · constructor
    · intro hm
      refine spectralAt_le (mul_nonneg hn0.le hM) (fun p hp => ?_)
      rw [norm_pow_poly_smul, h.norm_const L.d hr hd hp, mul_le_mul_iff_right₀ hn0]
      exact hm p hp
    · intro hm p hp
      have hb := (le_spectralAt hn p hp).trans hm
      rwa [norm_pow_poly_smul, h.norm_const L.d hr hd hp, mul_le_mul_iff_right₀ hn0] at hb
  · rw [h.spectral hn (mul_nonneg hn0.le hM)]
    refine forall_congr' fun p => ?_
    rw [norm_pow_poly_smul, p.property, mul_le_mul_iff_right₀ hn0]

theorem gauss_iff {ι : k →+* Ω} {z : Ω} (hz : IsGauss ι z)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectral ι x ≤ M ↔ ∀ p : A.Fiber ι z, ‖p.val x‖ ≤ M :=
  (ReadsDisk.standard hz).spectral hx hM

end

end OAI.NumberTheory.Transcendence.Curves.Cover
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_TaylorSeries
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor series (formal) of a holomorphic function

`OAI.NumberTheory.Transcendence.taylorSeries x f` is a `PowerSeries ℂ`, the series whose
evaluation at `z - x` is supposed to give `f z`. This is the same
convention as `HasFPowerSeriesAt`, in the case of scalar-valued functions
of one variable. This file establishes the connection with that Mathlib
API, and the basic algebra, differentiation, order, Cauchy bounds etc.
We provide e.g. `taylorSeries_mul` for multiplicativity on `AnalyticAt`
functions and also a bundled algebra morphism `taylorSeriesHom`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter PowerSeries Metric
open scoped Topology

variable {x : ℂ} {f g : ℂ → ℂ} {ι : Type*}

variable {r C₀ : ℝ}

lemma norm_coeff_taylorSeries_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    (hC : ∀ z ∈ sphere x r, ‖f z‖ ≤ C₀) (n : ℕ) :
    ‖coeff n (taylorSeries x f)‖ ≤ C₀ / r ^ n := by
  rw [coeff_taylorSeries, norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity),
    ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hC

lemma hasSum_taylorSeries (hf : DifferentiableOn ℂ f (ball x r)) {z : ℂ} (hz : z ∈ ball x r) :
    HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  simpa [coeff_taylorSeries, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    using Complex.hasSum_taylorSeries_on_ball hf hz

open scoped NNReal ENNReal

/-! ## Composition -/

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_N_Orthogonal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Orthogonal bases

Ultrametric Gram–Schmidt in finite dimension.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Ultrametric

open Module

variable {K V : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]

private theorem extend_one {P : Submodule K V} (ht : P ≠ ⊤) (hc : IsClosed (P : Set V))
    (c : ℝ) (hc₁ : 1 ≤ c) (hd : c = 1 → DiscreteValues P) :
    ∃ y : V, y ≠ 0 ∧ ∀ z ∈ P, ∀ a : K,
      max ‖a • y‖ ‖z‖ ≤ c * ‖a • y + z‖ := by
  obtain ⟨x, hx⟩ : ∃ x : V, x ∉ P := by
    by_contra! h
    exact ht (top_unique fun x _ => h x)
  let d := Metric.infDist x (P : Set V)
  have hne : (P : Set V).Nonempty := ⟨_, P.zero_mem⟩
  have hpos : 0 < d := (Metric.infDist_pos_iff_notMem_closure hne).mp (by rw [hc.closure_eq]; exact hx)
  obtain ⟨w, hwP, hw⟩ : ∃ w ∈ P, dist x w ≤ c * d := by
    rcases hc₁.eq_or_lt with rfl | h
    · obtain ⟨r, hr, hr'⟩ := hd rfl d hpos
      obtain ⟨w, hwP, hw⟩ := (Metric.infDist_lt_iff hne).mp hr
      refine ⟨w, hwP, ?_⟩
      rw [one_mul]
      by_contra! h
      obtain ⟨u, huP, hu⟩ := (Metric.infDist_lt_iff hne).mp h
      have hw' : dist u w < r :=
        (IsUltrametricDist.dist_triangle_max u x w).trans_lt
          (max_lt (by rw [dist_comm]; exact hu.trans hw) hw)
      have hs : dist u w ≤ d := by
        rw [dist_eq_norm] at hw' ⊢
        exact hr' ⟨_, P.sub_mem huP hwP⟩ hw'
      exact lt_irrefl _ ((IsUltrametricDist.dist_triangle_max x u w).trans_lt
        (max_lt hu (hs.trans_lt h)))
    · obtain ⟨w, hwP, hw⟩ := (Metric.infDist_lt_iff hne).mp (show d < c * d from lt_mul_of_one_lt_left hpos h)
      exact ⟨_, hwP, hw.le⟩
  refine ⟨x - w, sub_ne_zero.mpr (by rintro rfl; contradiction), ?_⟩
  intro z hz a
  have hc₀ : 0 ≤ c := zero_le_one.trans hc₁
  have hb : ‖a • (x - w)‖ ≤ c * ‖a • (x - w) + z‖ := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [zero_smul, norm_zero]; exact mul_nonneg hc₀ (norm_nonneg _)
    rw [norm_smul, ← dist_eq_norm, show a • (x - w) + z = a • (x - (w - a⁻¹ • z)) by
         rw [← sub_add, smul_add, smul_inv_smul₀ ha],
        norm_smul, mul_left_comm c, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left
      (Metric.infDist_le_dist_of_mem (show _ ∈ (P : Set V) from P.sub_mem hwP (P.smul_mem _ hz))) hc₀))
      (norm_nonneg _)
  refine max_le hb ?_
  have h := IsUltrametricDist.norm_add_le_max (-(a • (x - w))) (a • (x - w) + z)
  rw [neg_add_cancel_left, norm_neg] at h
  exact h.trans (max_le hb (le_mul_of_one_le_left (norm_nonneg _) hc₁))


variable {ι : Type*} [Fintype ι]

variable {e : ι → V} {c : ℝ}

omit [IsUltrametricDist V] in
theorem IsFrame.linearIndependent (h : IsFrame K e c) : LinearIndependent K e := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha i
  simpa [ha, h.1] using h.2 a i

theorem IsFrame.discrete (h : IsFrame K e 1) (hd : DiscreteValues K) :
    DiscreteValues (Submodule.span K (Set.range e)) := by
  intro d hp
  have he i : 0 < ‖e i‖ := norm_pos_iff.mpr (h.1 i)
  choose r hr hr' using fun i => hd _ (div_pos hp (he i))
  obtain ⟨y, hy, hy'⟩ : ∃ y > d, ∀ i, y ≤ r i * ‖e i‖ := by
    cases isEmpty_or_nonempty ι
    · exact ⟨d + 1, lt_add_one d, isEmptyElim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => r i * ‖e i‖
      exact ⟨_, (div_lt_iff₀ (he i)).mp (hr i), hi⟩
  refine ⟨_, hy, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  change ‖∑ i, a i • e i‖ < y → ‖∑ i, a i • e i‖ ≤ d
  intro hx'
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp.le
  intro i _
  have hbound := h.2 a i
  rw [norm_smul, one_mul] at hbound
  rw [norm_smul, ← le_div_iff₀ (he i)]
  apply hr'
  apply lt_of_mul_lt_mul_right _ (he i).le
  exact hbound.trans_lt (hx'.trans_le (hy' i))

theorem exists_frame [CompleteSpace K] [FiniteDimensional K V] {n : ℕ} (hn : n ≤ finrank K V)
    (hc : 1 ≤ c) (hd : c = 1 → DiscreteValues K) :
    ∃ e : Fin n → V, IsFrame K e c := by
  induction n generalizing c with
  | zero => exact ⟨0, isEmptyElim, fun _ => isEmptyElim⟩
  | succ n ih =>
    have hroot := Real.one_le_sqrt.mpr hc
    have hmul := Real.mul_self_sqrt (zero_le_one.trans hc)
    have hd' : √c = 1 → DiscreteValues K :=
      fun h => hd (by rw [← hmul, h, one_mul])
    obtain ⟨e, he⟩ := ih (Nat.le_of_succ_le hn) hroot hd'
    let P := Submodule.span K (Set.range e)
    have ht : P ≠ ⊤ := by
      have : finrank K P = n := (finrank_span_eq_card he.linearIndependent).trans (Fintype.card_fin _)
      intro h
      rw [h, finrank_top] at this
      omega
    have hdP : √c = 1 → DiscreteValues P := by
      intro h
      rw [h] at he
      exact he.discrete (hd' h)
    obtain ⟨y, hy, hy'⟩ := extend_one ht P.closed_of_finiteDimensional _ hroot hdP
    refine ⟨Fin.cons y e, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hy
      | succ i => simpa using he.1 i
    · intro a i
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      let b := fun j : Fin n => a j.succ
      have hz : (∑ j, b j • e j) ∈ P :=
        (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨b, rfl⟩
      obtain ⟨h1, h2⟩ := max_le_iff.mp (hy' _ hz (a 0))
      rw [← hmul, mul_assoc]
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact h1.trans (le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hroot)
      | succ j =>
        rw [Fin.cons_succ]
        exact (he.2 b j).trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

variable (K V)

theorem exists_basis [CompleteSpace K] [FiniteDimensional K V] (hc : 1 ≤ c)
    (hd : c = 1 → DiscreteValues K) :
    ∃ e : Basis (Fin (finrank K V)) K V, IsFrame K e c := by
  obtain ⟨e, he⟩ := exists_frame (K := K) (V := V) le_rfl hc hd
  have htop := Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card he.linearIndependent).trans (Fintype.card_fin _))
  refine ⟨Basis.mk he.linearIndependent htop.ge, ?_⟩
  rwa [Basis.coe_mk]

variable {K V} {b : Basis ι K V}

omit [IsUltrametricDist V] in
theorem IsFrame.repr_bound (h : IsFrame K b c) (v : V) (i : ι) :
    ‖b.repr v i‖ * ‖b i‖ ≤ c * ‖v‖ := by
  have hv := h.2 (b.repr v) i
  rwa [norm_smul, b.sum_repr] at hv

end OAI.NumberTheory.Transcendence.Ultrametric
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_N_Trace
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trace gap and base change

A real-valued alternative to the different: least (infimal) norm
of an element with trace one. In finite separable extensions of
complete ultrametric fields it bounds every diagonal projector
after splitting, with equality in orthogonal coordinates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Ultrametric

open Module
open scoped Classical

section Dual

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι]

theorem repr_eq_trace (b : Basis ι K L) (x : L) (i : ι) :
    b.repr x i = Algebra.trace K L (b.traceDual i * x) := by
  have h := b.traceDual.traceDual_repr_apply x i
  rw [b.traceDual_traceDual] at h
  rw [mul_comm]
  exact h

variable {C : Type*} [Field C] [Algebra K C] [IsAlgClosed C]

theorem traceDual_diagonal (b : Basis ι K L) (τ σ : L →ₐ[K] C) :
    ∑ i, τ (b i) * σ (b.traceDual i) = if σ = τ then 1 else 0 := by
  apply sub_eq_zero.mp
  refine Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap K L C)
    (fun g => (∑ i, τ (b i) * g (b.traceDual i)) - if g = τ then 1 else 0) ?_ σ
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
    LinearMap.zero_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  calc
    _ = ∑ i, τ (b.repr x i • b i) := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [← Finset.mul_sum, ← map_mul, ← trace_eq_sum_embeddings]
      rw [repr_eq_trace, map_smul, Algebra.smul_def, mul_comm (τ _)]
    _ = _ := by rw [← map_sum, b.sum_repr]; simp

theorem sum_mul_traceDual (b : Basis ι K L) :
    ∑ i, b i * b.traceDual i = 1 := by
  let τ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  apply (show Function.Injective τ from τ.injective)
  simp only [map_sum, map_mul, map_one, traceDual_diagonal, ite_true, if_true]

end Dual

section Gap

variable (K L : Type*) [Field K] [NormedField L] [Algebra K L]

private theorem traceGap_bddBelow : BddBelow (norm '' {x | Algebra.trace K L x = 1}) :=
  ⟨0, by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _⟩

theorem traceGap_le {x : L} (hx : Algebra.trace K L x = 1) :
    traceGap K L ≤ ‖x‖ :=
  csInf_le (traceGap_bddBelow K L) ⟨x, hx, rfl⟩

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem le_traceGap {r : ℝ} (h : ∀ x : L, Algebra.trace K L x = 1 → r ≤ ‖x‖) :
    r ≤ traceGap K L := by
  obtain ⟨x, hx⟩ := Algebra.trace_surjective K L 1
  refine le_csInf ⟨‖x‖, x, hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

theorem traceGap_nonneg : 0 ≤ traceGap K L :=
  le_traceGap _ _ fun _ _ => norm_nonneg _

end Gap

section Norm

variable (K L : Type*) [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]

theorem traceGap_mul_norm_trace_le (x : L) :
    traceGap K L * ‖Algebra.trace K L x‖ ≤ ‖x‖ := by
  by_cases e : Algebra.trace K L x = 0
  · simp [e]
  rw [← le_div_iff₀ (norm_pos_iff.mpr e), div_eq_inv_mul, ← norm_inv, ← norm_smul]
  exact traceGap_le _ _ (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ e])

theorem traceGap_mul_norm_finrank_le_one :
    traceGap K L * ‖(finrank K L : K)‖ ≤ 1 := by
  have h := traceGap_mul_norm_trace_le K L (algebraMap K L 1)
  rwa [Algebra.trace_algebraMap, map_one, norm_one, nsmul_one] at h

variable {K L}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L] {b : Basis ι K L}

theorem IsFrame.mul_traceDual_le {c : ℝ} (h : IsFrame K b c) (hc : 0 < c) (i : ι) :
    ‖b i‖ * ‖b.traceDual i‖ ≤ c * traceGap K L := by
  rw [← div_le_iff₀' hc]
  apply le_traceGap
  intro x hx
  rw [div_le_iff₀' hc, ← le_div_iff₀ (norm_pos_iff.mpr (b.traceDual.ne_zero i))]
  have hy := h.repr_bound (x / b.traceDual i) i
  rwa [repr_eq_trace, mul_div_cancel₀ _ (b.traceDual.ne_zero i), hx, norm_one, one_mul,
    norm_div, ← mul_div_assoc] at hy

variable (K L)

private theorem le_of_slack {a b : ℝ} (h : ∀ c : ℝ, 1 < c → a ≤ c * b) : a ≤ b := by
  have he : a ≤ 1 * b := by
    apply ge_of_tendsto (f := fun c => c * b) (x := nhdsWithin (1 : ℝ) (Set.Ioi 1))
    · exact (continuous_id.mul continuous_const).continuousAt.continuousWithinAt
    · exact Filter.eventually_of_mem self_mem_nhdsWithin h
  simpa using he

theorem one_le_traceGap [CompleteSpace K] [IsUltrametricDist L] : 1 ≤ traceGap K L := by
  apply le_of_slack
  intro c hc
  obtain ⟨e, he⟩ := exists_basis K L hc.le (by intro h; exact (hc.ne' h).elim)
  have hc₀ := zero_lt_one.trans hc
  rw [← norm_one (α := L), ← sum_mul_traceDual e]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hc₀.le (traceGap_nonneg _ _))
  intro i _
  rw [norm_mul]
  exact he.mul_traceDual_le hc₀ i

end Norm

end OAI.NumberTheory.Transcendence.Ultrametric
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_UltraLift
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.IsGauss.coe_evalClosed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative infinitesimal lifting on an ultrametric field

If a formal power-series deformation of identity on the base has contractive
coefficients, its lift to a finite separable extension has controlled coefficients,
with an estimate in terms of the trace gap. This will be applied at a Gauss point.

Proof idea: apply separability to **approximate** derivations, using an almost
orthogonal basis and its trace dual. Vanishing of relative differentials of
the field extension is the special case with zero error. Then bound the
coefficients by induction.

We also construct the bounded Taylor expansion on the complete Gauss field
(`IsGauss.exists_taylor`).
-/

section

namespace OAI.NumberTheory.Transcendence.Ultrametric

open Module PowerSeries

variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_repr_mul_traceDual (b : Basis ι K L) (x : L) (j : ι) :
    ∑ i, (b.repr (x * b i) j) • b.traceDual i = x * b.traceDual j := by
  convert b.traceDual.sum_repr (x * b.traceDual j) using 1
  all_goals try with_reducible_and_instances rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [repr_eq_trace, repr_eq_trace, b.traceDual_traceDual]
  congr 2
  ring

private theorem defect_eq (b : Basis ι K L) (D : L →+ L) (x : L) :
    D x =
      ∑ i, ((D x * b i + x * D (b i) - D (x * b i)) +
        ∑ j, (D ((b.repr (x * b i) j) • b j) - (b.repr (x * b i) j) • D (b j)))
        * b.traceDual i := by
  simp_rw [Finset.sum_sub_distrib, ← map_sum, b.sum_repr,
    ← add_sub_assoc, sub_add_cancel]
  simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_mul_traceDual, mul_one]
  rw [eq_sub_iff_add_eq, add_right_inj]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [smul_mul_assoc, ← mul_smul_comm _ (D (b j)), ← Finset.mul_sum,
    sum_repr_mul_traceDual]
  ring

end

variable [CompleteSpace K] [IsUltrametricDist L]

open Filter Topology

/-- Quantitative unramifiedness: additive D satisfying the product rule approximately,
and small on scalars, is small; loss in the estimate bounded by the gap in the trace. -/
theorem derivation_bound (D : L →+ L) {M : ℝ} (hM : 0 ≤ M)
    (d : ∀ x y, ‖D x * y + x * D y - D (x * y)‖ ≤ M * (‖x‖ * ‖y‖))
    (hd : ∀ a, ‖D (algebraMap K L a)‖ ≤ M * ‖a‖)
    (x : L) :
    ‖D x‖ ≤ M * ‖x‖ * traceGap K L := by
  have s (a : K) (y : L) : ‖D (a • y) - a • D y‖ ≤ M * (‖a‖ * ‖y‖) := by
    simp only [Algebra.smul_def]
    set z := algebraMap K L a
    rw [show _ - z * D y =
        D z * y - (D z * y + z * D y - D (z * y)) by ring]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hd a) (norm_nonneg _)
    · simpa only [norm_neg, z, norm_algebraMap'] using d z y

  rw [← one_mul (M * _), ← one_mul (traceGap _ _)]
  refine ge_of_tendsto (show Tendsto (fun c => c * (M * ‖x‖) * (c * traceGap K L))
    (𝓝[>] (1 : ℝ)) (𝓝 _) from
    (continuousWithinAt_id.mul continuousWithinAt_const).mul
      (continuousWithinAt_id.mul continuousWithinAt_const)) ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 1 < c)
  have hc0 : 0 < c := zero_lt_one.trans hc
  obtain ⟨b,hb⟩ := exists_basis K L hc.le (fun e => (hc.ne' e).elim)
  have := traceGap_nonneg K L
  rw [defect_eq b D x]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [norm_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb.mul_traceDual_le hc0 i) (by positivity))
  rw [← mul_assoc _ ‖b i‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [mul_assoc, mul_assoc]
    exact (d ..).trans (le_mul_of_one_le_left (by positivity) hc.le)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (by positivity) (fun j _ => (s ..).trans ?_)
    rw [mul_left_comm c M, mul_assoc, mul_assoc, ← norm_mul]
    exact mul_le_mul_of_nonneg_left (hb.repr_bound _ j) hM


/-- Coefficient bounds for lifting a Hasse-Schmidt derivation. -/
theorem coeff_bound_of_base (f : L →+* L⟦X⟧)
    (hf : ∀ x, constantCoeff (f x) = x)
    (hd : ∀ (n : ℕ) a, ‖coeff n (f (algebraMap K L a))‖ ≤ ‖a‖)
    (n : ℕ) (x : L) :
    ‖coeff n (f x)‖ ≤ ‖x‖ * traceGap K L ^ (2 * n - 1) := by
  have hG := one_le_traceGap K L
  set G := traceGap K L
  have hGp : 0 ≤ G := zero_le_one.trans hG
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, hf]
    rw [show 2*n-1 = 2*n-2+1 by omega, pow_succ, ← mul_assoc, mul_comm ‖x‖]
    let D := (coeff (R := L) n).toAddMonoidHom.comp f.toAddMonoidHom
    refine derivation_bound D (by positivity) ?_
      (fun a => (hd n a).trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hG))) x
    intro a b
    change ‖coeff n (f a) * b + a * coeff n (f b) - coeff n (f (a*b))‖ ≤ _
    rw [norm_sub_rev, map_mul]
    have h : coeff n (f a * f b) - (coeff n (f a) * b + a * coeff n (f b)) =
        coeff n ((f a - C a) * (f b - C b)) := by
      simp [mul_sub, sub_mul, coeff_C, hn]
      ring
    rw [h, coeff_mul]
    have hn0 : 0 ≤ G ^ (2*n-2) * (‖a‖ * ‖b‖) := by positivity
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hn0 ?_
    rintro ⟨i,j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    change i + j = n at hij
    by_cases hi : i = 0
    · simpa [hi,hf] using hn0
    by_cases hj : j = 0
    · simpa [hj,hf] using hn0
    simp only [map_sub, coeff_C, hi, hj, ite_false, if_false, sub_zero]
    rw [norm_mul]
    refine (mul_le_mul (ih i (by omega) a) (ih j (by omega) b)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← pow_add,
      show 2*i-1+(2*j-1) = 2*n-2 by omega, mul_comm]

/-- Weaker but convenient: cost in terms of a multiple g of the degree. -/
theorem lift_norm (t : K →+* K⟦X⟧)
    (ht : ∀ x, constantCoeff (t x) = x)
    (hd : ∀ (n : ℕ) x, ‖coeff n (t x)‖ ≤ ‖x‖)
    {g : ℕ} (hg : finrank K L ∣ g) :
    ∃ f : L →+* L⟦X⟧, (∀ x, constantCoeff (f x) = x) ∧
      (∀ a, f (algebraMap K L a) = map (algebraMap K L) (t a)) ∧
      (∀ (n : ℕ) x, ‖coeff n (f x)‖ * (‖(g : L)‖ ^ 2)^n ≤ ‖x‖) := by
  have := Algebra.FormallyEtale.of_isSeparable K L
  obtain ⟨f,he,hf⟩ := Curves.Taylor.exists_lift
    ((PowerSeries.map (algebraMap K L)).comp t) (.id L) (fun a => by
      rw [RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_eq_constantCoeff_apply, ht]; rfl)
  refine ⟨f,hf,he, fun n x => ?_⟩
  have hb := coeff_bound_of_base (K := K) f hf
    (by simpa only [he, RingHom.comp_apply, coeff_map, norm_algebraMap']) n x
  have hG := traceGap_nonneg K L
  have hg' : traceGap K L * ‖(g : L)‖ ≤ 1 := by
    obtain ⟨m,rfl⟩ := hg
    rw [Nat.cast_mul, norm_mul, ← mul_assoc]
    have hm : traceGap K L * ‖(finrank K L : L)‖ ≤ 1 := by
      simpa only [← map_natCast (algebraMap K L), norm_algebraMap'] using
        traceGap_mul_norm_finrank_le_one K L
    exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans
      (IsUltrametricDist.norm_natCast_le_one ..)
  have hb' := hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_traceGap K L) (Nat.sub_le _ _)) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_right hb' (by positivity)).trans ?_
  rw [← pow_mul, mul_assoc, ← mul_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) hg')

end OAI.NumberTheory.Transcendence.Ultrametric

namespace OAI.NumberTheory.Transcendence.IsGauss

/-! ## Taylor on a completed Gauss field -/

open PowerSeries
open scoped Polynomial

variable {k K : Type*} [Field k] [NormedField K] [IsUltrametricDist K]
  {ι : k →+* K} {z : K}

private theorem taylor_bound (hz : IsGauss ι z) (p : k[X]) (n : ℕ) :
    ‖(Polynomial.taylor z (p.map ι)).coeff n‖ ≤ ‖p.eval₂ ι z‖ := by
  rw [Polynomial.taylor_coeff]
  refine Gauss.norm_eval_le (ι := .id K) hz.norm_eq_one.le _ fun i => ?_
  rw [RingHom.id_apply, Polynomial.hasseDeriv_coeff, Polynomial.coeff_map, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one ..)).trans (hz.norm_coeff_le ..)

/-- Estimate a quotient, assuming denominator coefficients bounded by constant modulus. -/
private theorem quot_bound (x y : K⟦X⟧) (hy : constantCoeff y ≠ 0)
    (h : ∀ i, ‖coeff i y‖ ≤ ‖constantCoeff y‖)
    {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i, ‖coeff i (x * y)‖ ≤ M * ‖constantCoeff y‖) (i : ℕ) :
    ‖coeff i x‖ ≤ M := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [← mul_le_mul_iff_left₀ (norm_pos_iff.mpr hy), ← norm_mul, ← coeff_mul_C]
    have he : x * C (constantCoeff y) = x * y + x * (C (constantCoeff y) - y) := by ring
    rw [he, map_add]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx i) ?_)
    rw [coeff_mul]
    have hb : 0 ≤ M * ‖constantCoeff y‖ := by positivity
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb ?_
    rintro ⟨a,b⟩ hab
    have hn : a + b = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases h0 : b = 0
    · simpa [h0] using hb
    rw [norm_mul]
    refine mul_le_mul (ih a (by omega)) ?_ (norm_nonneg _) hM
    simpa [coeff_C,h0] using h b

open scoped nonZeroDivisors

private theorem exists_rat (hz : IsGauss ι z) :
    ∃ f : RatFunc k →+* K⟦X⟧,
      (∀ p : k[X], f (algebraMap _ _ p) = (Polynomial.taylor z (p.map ι) : K[X])) ∧
      (∀ a, constantCoeff (f a) = hz.evalRat a) ∧
      (∀ a i, ‖coeff i (f a)‖ ≤ ‖hz.evalRat a‖) := by
  let g := Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.taylorAlgHom z).toRingHom.comp (Polynomial.mapRingHom ι))
  have hg (p : k[X]) : constantCoeff (g p) = p.eval₂ ι z := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (Polynomial.taylor z (p.map ι) : K⟦X⟧) = _
    rw [Polynomial.coeff_coe, Polynomial.taylor_coeff_zero, Polynomial.eval_map]
  have hu (p : k[X]⁰) : IsUnit (g p) := by
    rw [isUnit_iff_constantCoeff, hg]
    exact ((map_ne_zero_iff _ hz.eval_injective).mpr (nonZeroDivisors.ne_zero p.prop)).isUnit
  let f : RatFunc k →+* K⟦X⟧ := IsLocalization.lift hu
  have hf (p : k[X]) : f (algebraMap _ _ p) = g p := IsLocalization.lift_eq _ _
  have he : constantCoeff.comp f = hz.evalRat := by
    apply IsLocalization.ringHom_ext k[X]⁰
    exact RingHom.ext fun p => by simp [hf,hg]
  refine ⟨f,hf,DFunLike.congr_fun he,fun a => ?_⟩
  have hb (p : k[X]) (i : ℕ) : ‖coeff i (g p)‖ ≤ ‖constantCoeff (g p)‖ := by
    rw [hg]
    change ‖coeff i (Polynomial.taylor z (p.map ι) : K⟦X⟧)‖ ≤ _
    rw [Polynomial.coeff_coe]
    exact taylor_bound hz p i
  obtain ⟨⟨p,q⟩,h⟩ := IsLocalization.surj k[X]⁰ a
  refine quot_bound (f a) (g q) ((hu q).map _).ne_zero (hb q) (norm_nonneg _) (fun i => ?_)
  rw [← he, RingHom.comp_apply _ f, ← norm_mul, ← map_mul, ← hf q, ← map_mul, h, hf]
  exact hb p i

variable [CompleteSpace K]

open PowerSeries.WithPiTopology

omit [IsUltrametricDist K] in
private theorem extendBounded {σ : k →+* K} (hd : DenseRange σ)
    (f : k →+* K⟦X⟧) (hb : ∀ a i, ‖coeff i (f a)‖ ≤ ‖σ a‖) :
    ∃ g : K →+* K⟦X⟧, Continuous g ∧ ∀ a, g (σ a) = f a := by
  let := NormedField.induced k K σ σ.injective
  have hu := (AddMonoidHomClass.isometry_of_norm σ (fun _ => rfl)).isUniformInducing
  have hc : UniformContinuous f := by
    apply uniformContinuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero, tendsto_iff_coeff_tendsto]
    intro i
    rw [map_zero]
    apply squeeze_zero_norm (fun a => hb a i)
    change Filter.Tendsto (fun a => ‖a‖) _ _
    simpa using (continuous_norm.tendsto (0 : k))
  exact ⟨IsDenseInducing.extendRingHom hu hd hc,
    (uniformContinuous_uniformly_extend hu hd hc).continuous,
    (hu.isDenseInducing hd).extend_eq hc.continuous⟩

/-- Taylor expansion at the Gauss variable in the complete Gauss field,
with all coefficients contractive. -/
theorem exists_taylor (hz : IsGauss ι z) (hd : DenseRange hz.evalRat) :
    ∃ g : K →+* K⟦X⟧, (∀ a, constantCoeff (g a) = a) ∧
      (∀ n a, ‖coeff n (g a)‖ ≤ ‖a‖) ∧
      (∀ c, g (ι c) = C (ι c)) ∧ g z = C z + X := by
  obtain ⟨f,hp,hf,hb⟩ := exists_rat hz
  obtain ⟨g,hc,hg⟩ := extendBounded hd f hb
  have hp' (p : k[X]) :
      g (p.eval₂ ι z) = (Polynomial.taylor z (p.map ι) : K[X]) := by
    rw [← hz.evalRat_polynomial, hg, hp]
  refine ⟨g,fun a => hd.induction_on a ?_ ?_, fun n a => hd.induction_on a ?_ ?_,
    fun c => by simpa using hp' (Polynomial.C c),
    by simpa [add_comm] using hp' Polynomial.X⟩
  · exact isClosed_eq ((continuous_constantCoeff _).comp hc) continuous_id
  · intro a
    rw [hg, hf]
  · exact isClosed_le ((continuous_coeff _ n).comp hc).norm continuous_norm
  · intro a
    rw [hg]
    exact hb a n

end OAI.NumberTheory.Transcendence.IsGauss
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Gauss_Overfield
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.algebraIntegers _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of Gauss fields

Some API to get existence of completions and completed algebraic
closures, particularly for the Gauss setup. The constructions via
uniform-space completion and spectral norm parallel Mathlib's
`PadicComplex`.

* `Gauss.exists_completion`, `exists_closure`, `exists_algClosed`,
  `exists_completedGauss`, `exists_isGauss`.
* `Gauss.exists_iso_extension` (dense extension of norm-preserving maps).
* `Gauss.exists_abs_extension` along arbitrary field extensions
  (in characteristic zero).
* `IsGauss`: substitution; closed subfield; values; extension of
  constants to closure; degree over the power-substituted subfield
  (`finrank_pow`).
-/

section
noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence.Gauss

open Topology UniformSpace

variable {k : Type u} [Field k]

/-- Existence of a completed field. -/
theorem exists_completion (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (hnt : ∃ a, 1 < v a) :
    ∃ (K : Type u) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (ι : k →+* K), (∀ a, ‖ι a‖ = v a) ∧ DenseRange ι := by
  let := v.toNormedField
  have : IsUltrametricDist k :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hv
  let : NontriviallyNormedField (Completion k) :=
    { non_trivial := by
        obtain ⟨a, ha⟩ := hnt
        exact ⟨a, by rwa [Completion.norm_coe]⟩ }
  exact ⟨Completion k, inferInstance, IsUltrametricDist.of_normedAlgebra k,
    inferInstance, algebraMap _ _, Completion.norm_coe, Completion.denseRange_coe⟩

/-- Existence of a completed algebraic closure. -/
theorem exists_closure (K : Type u) [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (_ : NormedAlgebra K Ω),
      Dense {x : Ω | IsAlgebraic K x} := by
  let A := AlgebraicClosure K
  let := spectralNorm.normedField K A
  let := spectralNorm.normedAlgebra K A
  have := IsUltrametricDist.of_normedAlgebra K (L := A)
  have hnt : ∃ a : A, 1 < ‖a‖ := by
    obtain ⟨a, ha⟩ := NontriviallyNormedField.non_trivial (α := K)
    exact ⟨algebraMap K A a, by rwa [norm_algebraMap']⟩
  obtain ⟨Ω, n, ult, cp, j, hj, hd⟩ := exists_completion
    (NormedField.toAbsoluteValue A) IsUltrametricDist.norm_add_le_max hnt
  change ∀ a, ‖j a‖ = ‖a‖ at hj
  let := normedAlgebra (j.comp (algebraMap K A))
    (fun a ↦ (hj _).trans (norm_algebraMap' A a))
  let := j.toAlgebra
  have := (RingHom.charZero_iff (algebraMap K Ω).injective).mp inferInstance
  refine ⟨Ω, n, ult, cp, IsAlgClosed.of_denseRange (K := A) hd, inferInstance, Dense.mono ?_ hd⟩
  rintro _ ⟨a, rfl⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := K) a).algHom
    ({ j with commutes' := fun _ ↦ rfl } : A →ₐ[K] Ω)

theorem exists_algClosed_of_nontrivial [CharZero k] (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (hnt : ∃ a, 1 < v a) :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (ι : k →+* Ω), ∀ a, ‖ι a‖ = v a := by
  obtain ⟨K, _, _, _, j, hj, _⟩ := exists_completion v hv hnt
  have := (RingHom.charZero_iff j.injective).mp inferInstance
  obtain ⟨Ω, n, ult, cp, ac, alg, _⟩ := exists_closure K
  exact ⟨Ω, n, ult, cp, ac, (algebraMap K Ω).comp j,
    fun a ↦ (norm_algebraMap' Ω _).trans (hj a)⟩

variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)

theorem gaussAbs_nontrivial (hnt : ∃ a, 1 < v a) : ∃ f, 1 < gaussAbs v hv f := by
  obtain ⟨a, ha⟩ := hnt
  exact ⟨RatFunc.C a, by rwa [gaussAbs_C]⟩

include hv in
/-- Existence of a completed Gauss field. -/
theorem exists_completedGauss (hnt : ∃ a, 1 < v a) :
    ∃ (K : Type u) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (ι : k →+* K) (x : K) (hx : IsGauss ι x),
      (∀ a, ‖ι a‖ = v a) ∧ DenseRange hx.evalRat := by
  obtain ⟨K, n, ult, cp, j, hj, hd⟩ := exists_completion
    (gaussAbs v hv) (nonarch_gaussAbs v hv) (gaussAbs_nontrivial v hv hnt)
  refine ⟨K, n, ult, cp, _, _, IsGauss.of_evalRat v hv j hj,
    fun a ↦ (hj _).trans (gaussAbs_C v hv a), ?_⟩
  rwa [IsGauss.evalRat_eq]

open Polynomial in
include hv in
/-- Existence of an absolute value with a prescribed norm at X. -/
theorem exists_rat_abs {r : ℝ} (hr : 0 < r) :
    ∃ w : AbsoluteValue (RatFunc k) ℝ, IsNonarchimedean w ∧
      (∀ a, w (RatFunc.C a) = v a) ∧ w RatFunc.X = r := by
  let := gaussNorm_isAbsoluteValue hv hr
  let g := IsAbsoluteValue.toAbsoluteValue (gaussNorm v r)
  have hg : IsNonarchimedean g := isNonarchimedean_gaussNorm v hv hr.le
  refine ⟨fracAbs g hg (RatFunc k), nonarch_fracAbs g hg (RatFunc k), fun a ↦ ?_, ?_⟩
  · rw [← RatFunc.algebraMap_C, fracAbs_algebraMap]
    exact gaussNorm_C v r a
  · rw [← RatFunc.algebraMap_X, fracAbs_algebraMap]
    change gaussNorm v r X = r
    rw [← monomial_one_one_eq_X, gaussNorm_monomial]
    simp

include hv in
/-- Existence of an algebraically closed overfield. -/
theorem exists_algClosed [CharZero k] :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (ι : k →+* Ω), ∀ a, ‖ι a‖ = v a := by
  obtain ⟨w, hw, he, hx⟩ := exists_rat_abs v hv zero_lt_two
  obtain ⟨Ω, n, ult, cp, ac, j, hj⟩ := exists_algClosed_of_nontrivial w hw
    ⟨RatFunc.X, one_lt_two.trans_eq hx.symm⟩
  exact ⟨Ω, n, ult, cp, ac, j.comp RatFunc.C, fun a ↦ (hj _).trans (he a)⟩

end OAI.NumberTheory.Transcendence.Gauss

namespace OAI.NumberTheory.Transcendence.Gauss

/-! Extension of nonarchimedean absolute values along arbitrary field
extensions. The arbitrary transcendence degree step is by Zorn. -/

variable {L : Type*} [Field L]

private theorem isGraph_range {K : Type*} [Field K] (j : K →+* L)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) :
    IsGraph (Set.range fun x ↦ (j x, v x)) := by
  refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ?_⟩
  rintro _ _ _ _ ⟨x, h⟩ ⟨y, h'⟩
  cases h; cases h'
  exact ⟨fun e ↦ congrArg v (j.injective e), v.nonneg x, by simp,
    ⟨-x, by simp⟩, ⟨x⁻¹, by simp⟩, ⟨x * y, by simp⟩, _, hv x y, x + y, by simp⟩

private theorem IsGraph.maximal {s : Set (L × ℝ)} (h : IsGraph s) :
    ∃ t, s ⊆ t ∧ Maximal IsGraph t := by
  refine zorn_subset_nonempty {t | IsGraph t} ?_ s h
  rintro C hC hch ⟨u, hu⟩
  change ∀ ⦃t⦄, t ∈ C → IsGraph t at hC
  refine ⟨⋃₀ C, ⟨⟨u, hu, (hC hu).zero⟩, ⟨u, hu, (hC hu).one⟩, ?_⟩,
    fun _ ht ↦ Set.subset_sUnion_of_mem ht⟩
  rintro x y a b ⟨r, hr, hx⟩ ⟨r', hr', hy⟩
  obtain ⟨t, ht, hrt, hr't⟩ := hch.directedOn r hr r' hr'
  obtain ⟨he, hn, hz, hn', hi, hm, c, hc, hp⟩ := (hC ht).step (hrt hx) (hr't hy)
  exact ⟨he, hn, hz, ⟨t, ht, hn'⟩, ⟨t, ht, hi⟩, ⟨t, ht, hm⟩, c, hc, t, ht, hp⟩

private theorem IsGraph.range {s : Set (L × ℝ)} (h : IsGraph s) :
    ∃ (K : Subfield L) (v : AbsoluteValue K ℝ),
      IsNonarchimedean v ∧ s = Set.range (fun x : K ↦ ((x : L), v x)) := by
  let K : Subfield L := {
    carrier := {x | ∃ a, (x, a) ∈ s}
    zero_mem' := ⟨_, h.zero⟩
    one_mem' := ⟨_, h.one⟩
    mul_mem' := by rintro _ _ ⟨_, hx⟩ ⟨_, hy⟩; exact ⟨_, (h.step hx hy).mul⟩
    neg_mem' := by rintro _ ⟨_, hx⟩; exact ⟨_, (h.step hx hx).neg⟩
    inv_mem' := by rintro _ ⟨_, hx⟩; exact ⟨_, (h.step hx hx).inv⟩
    add_mem' := by
      rintro _ _ ⟨_, hx⟩ ⟨_, hy⟩
      obtain ⟨c, _, hc⟩ := (h.step hx hy).add
      exact ⟨c, hc⟩ }
  choose f hf using show ∀ x : K, ∃ a, ((x : L), a) ∈ s from fun x ↦ x.2
  have st (x y : K) := h.step (hf x) (hf y)
  have he (x : K) {a : ℝ} (ha : ((x : L), a) ∈ s) : f x = a :=
    (h.step (hf x) ha).unique rfl
  have hn (x : K) := (st x x).nonneg
  have hadd : IsNonarchimedean f := by
    intro x y
    obtain ⟨c, hc, hp⟩ := (st x y).add
    rwa [he (x + y) hp]
  let v : AbsoluteValue K ℝ := {
    toFun := f
    map_mul' x y := he _ (st x y).mul
    nonneg' := hn
    eq_zero' x := by simpa using (st x x).zero
    add_le' x y := (hadd x y).trans (max_le_add_of_nonneg (hn x) (hn y)) }
  refine ⟨K, v, hadd, Set.Subset.antisymm ?_ (Set.range_subset_iff.mpr hf)⟩
  rintro ⟨x, a⟩ ha
  exact ⟨⟨x, a, ha⟩, Prod.ext rfl (he _ ha)⟩

open Polynomial in
private theorem IsGraph.isAlgebraic (K : Subfield L) (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v)
    (hmax : Maximal IsGraph (Set.range fun x : K ↦ ((x : L), v x))) :
    Algebra.IsAlgebraic K L := by
  constructor
  intro x
  by_contra hx
  have hinj : Function.Injective (aeval x : K[X] →ₐ[K] L).toRingHom :=
    transcendental_iff_injective.mp hx
  let j : RatFunc K →+* L := IsFractionRing.lift hinj
  have he (p : K[X]) : j (algebraMap _ _ p) = aeval x p :=
    IsFractionRing.lift_algebraMap hinj p
  have hs : Set.range (fun y : K ↦ ((y : L), v y)) ⊆
      Set.range (fun f ↦ (j f, gaussAbs v hv f)) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨RatFunc.C y, ?_⟩
    dsimp only
    rw [gaussAbs_C, ← RatFunc.algebraMap_C, he, aeval_C]
    rfl
  obtain ⟨y, hy⟩ := hmax.2 (isGraph_range j _ (nonarch_gaussAbs v hv)) hs
    (Set.mem_range_self RatFunc.X)
  have hyx : (y : L) = j RatFunc.X := congrArg Prod.fst hy
  rw [← RatFunc.algebraMap_X, he, aeval_X] at hyx
  exact hx (hyx ▸ isAlgebraic_algebraMap y)

/-- Extend a nonarchimedean absolute value along an arbitrary field
extension (in characteristic zero). -/
theorem exists_abs_extension {R : Type*} [CommRing R] (i : R →+* L)
    (hi : Function.Injective i) (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v)
    [CharZero L] :
    ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ a, w (i a) = v a := by
  have : IsDomain R := hi.isDomain i
  let F := FractionRing R
  obtain ⟨s, hs, hmax⟩ := (isGraph_range (IsFractionRing.lift hi) _ (nonarch_fracAbs v hv F)).maximal
  obtain ⟨K, u, hu, rfl⟩ := hmax.1.range
  have := IsGraph.isAlgebraic K u hu hmax
  obtain ⟨Ω, _, _, _, _, j, hj⟩ := exists_algClosed u hu
  let := j.toAlgebra
  let J : L →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨pullAbs J.toRingHom, nonarch_pullAbs, fun a ↦ ?_⟩
  change ‖J (i a)‖ = v a
  obtain ⟨x, hx⟩ := hs (Set.mem_range_self (algebraMap R F a))
  dsimp only at hx
  rw [IsFractionRing.lift_algebraMap, fracAbs_algebraMap] at hx
  obtain ⟨hxa, huv⟩ := Prod.mk.inj hx
  rw [← show algebraMap K L x = i a from hxa, J.commutes]
  exact (hj x).trans huv

end OAI.NumberTheory.Transcendence.Gauss
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Gauss_Laurent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded Laurent series and the Gauss norm

* `LaurentBounded`: a formal Laurent series (in particular, finite
  pole order) has coefficients of bounded size.
* `laurentNorm`: Gauss norm (sup). Multiplicative in the
  nonarchimedean case. We prove the lower bound by using the polynomial
  Gauss norm at radii increasing to 1.
* `IsLaurentGauss`: an embedding of the whole Laurent series field
  realizing this norm on all bounded series.
  `Gauss.exists_laurent`: existence, for ground field of characteristic
  zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u

open scoped LaurentSeries Polynomial PowerSeries
open HahnSeries

variable {k : Type u} [Field k]

variable {v : AbsoluteValue k ℝ} {s t : k⸨X⸩}

namespace Gauss

variable (v) (hv : IsNonarchimedean v)

theorem boundedAbs_nonarch : IsNonarchimedean (boundedAbs v hv) :=
  fun s t ↦ LaurentBounded.norm_add s.prop t.prop hv

end Gauss

variable {Ω : Type*} [NormedField Ω]

theorem Gauss.exists_laurent [CharZero k] (v : AbsoluteValue k ℝ)
    (hv : IsNonarchimedean v) :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (σ : k⸨X⸩ →+* Ω),
      IsLaurentGauss v σ := by
  obtain ⟨w, hw, he⟩ := Gauss.exists_abs_extension (Gauss.boundedLaurent v hv).val.toRingHom
    Subtype.val_injective _ (Gauss.boundedAbs_nonarch v hv)
  obtain ⟨Ω, n, u, c, a, σ, hσ⟩ := Gauss.exists_algClosed w hw
  exact ⟨Ω, n, u, c, a, σ, fun s hs ↦ (hσ s).trans (he ⟨s, hs⟩)⟩

theorem Gauss.laurent_X :
    algebraMap k[X] k⸨X⸩ Polynomial.X = single 1 1 := by
  change ofPowerSeries ℤ k ((Polynomial.X : k[X]) : k⟦X⟧) = _
  rw [Polynomial.coe_X, PowerSeries.coe_X]

theorem Gauss.map_laurent_poly {R : Type*} [CommSemiring R]
    (σ : k⸨X⸩ →+* R) (p : k[X]) :
    σ (algebraMap k[X] k⸨X⸩ p) =
      p.eval₂ (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1)) := by
  suffices σ.comp (algebraMap k[X] k⸨X⸩) =
    Polynomial.eval₂RingHom (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1))
    from DFunLike.congr_fun this p
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp
  · rw [RingHom.comp_apply, Gauss.laurent_X]
    simp

theorem laurentBounded_poly (v : AbsoluteValue k ℝ) (p : k[X]) :
    LaurentBounded v (algebraMap k[X] k⸨X⸩ p) := by
  refine (laurentBounded_coe_iff (p : k⟦X⟧)).mpr ⟨p.gaussNorm v 1, fun n ↦ ?_⟩
  rw [Polynomial.coeff_coe]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl _

theorem laurentNorm_poly (v : AbsoluteValue k ℝ) (p : k[X]) :
    laurentNorm v (algebraMap k[X] k⸨X⸩ p) = p.gaussNorm v 1 :=
  (LaurentBounded.norm_coe (p : k⟦X⟧) (laurentBounded_poly v p)).trans
    (p.gaussNorm_coe_powerSeries v zero_le_one)

namespace IsLaurentGauss

variable {σ : k⸨X⸩ →+* Ω} (h : IsLaurentGauss v σ)
include h

theorem norm_le_iff (hs : LaurentBounded v s) {R : ℝ} :
    ‖σ s‖ ≤ R ↔ ∀ i, v (s.coeff i) ≤ R := by rw [h hs, hs.norm_le_iff]

theorem norm_coe_le_iff (f : k⟦X⟧) (hf : ∃ R, ∀ n, v (PowerSeries.coeff n f) ≤ R) {R : ℝ} :
    ‖σ (f : k⸨X⸩)‖ ≤ R ↔ ∀ n, v (PowerSeries.coeff n f) ≤ R := by
  rw [h.norm_le_iff ((laurentBounded_coe_iff f).mpr hf), coeff_coe_le_iff]

theorem norm_single (i : ℤ) (a : k) : ‖σ (single i a)‖ = v a := by
  rw [h (LaurentBounded.single _ _ _), laurentNorm_single]

theorem norm_C (a : k) : ‖σ (C a)‖ = v a := h.norm_single 0 a
theorem norm_algebraMap (a : k) : ‖σ (algebraMap k k⸨X⸩ a)‖ = v a := h.norm_C a

theorem norm_poly (p : k[X]) :
    ‖σ (algebraMap k[X] k⸨X⸩ p)‖ = p.gaussNorm v 1 := by
  rw [h (laurentBounded_poly _ _), laurentNorm_poly]

theorem isGauss : IsGauss (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1)) := by
  refine ⟨by rw [h.norm_single, map_one], fun f i ↦ ?_⟩
  rw [RingHom.comp_apply, h.norm_algebraMap, ← Gauss.map_laurent_poly, h.norm_poly]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl _

end IsLaurentGauss

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_UltraDisk
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wshift_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cauchy estimates on ultrametric disks

For ordinary disks of radius R:

1. Prove a priori Taylor bounds by lifting the Taylor series of the completed
   Gauss field to the fiber field. Spectral estimates let us use the resulting
   bounds at the center as well as the Gauss fiber. This gives the bound
   `coeff * (R * ‖g‖²)^i ≤ sup`.
2. At this smaller radius the series have bounded coefficients. Hence we can
   use them to evaluate over the Laurent series Gauss point, and identify
   spectral norm with the supremum of weighted coefficients (for radii in
   the value group).
3. For regular sections of degree n, use spectral growth to absorb the tail,
   so just the first n+1 coefficients at each sheet suffice.
4. Match sheets over this disk by Taylor evaluation.
-/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k} {A : Cover L}
open PowerSeries

namespace UltraDisk

section

attribute [local instance] etale_poly
open scoped Polynomial

variable {F : Type} [Field F]

attribute [local simp] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.UltraDisk.rescale_C0
attribute [local simp] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.UltraDisk.rescale_zero
/-- Formal chain rule at a generic point. -/
theorem rescale_id {τ : k →+* F} {y : F} (p : A.Fiber τ y)
    (t : F →+* F⟦X⟧) (ht : ∀ a, constantCoeff (t a) = a)
    (hk : ∀ c, t (τ c) = C (τ c))
    {s : F} (hy : t y = C y + C s * X)
    (i : ℕ) (x : A) :
    coeff i (t (p.val x)) = s ^ i * p.val (A.hasse i x) := by
  rw [← coeff_taylor, ← coeff_rescale]
  suffices t.comp p.val.toRingHom = (rescale s).comp (A.taylor p.val).toRingHom from
    congrArg _ (DFunLike.congr_fun this x)
  refine Taylor.ext k[X] ?_ (fun _ => by simp [ht])
  apply DFunLike.congr_fun (f := (t.comp p.val.toRingHom).comp (algebraMap k[X] A))
    (g := ((rescale s).comp (A.taylor p.val).toRingHom).comp (algebraMap k[X] A))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp [hk]
  · simp only [RingHom.comp_apply, ← t_eq, Sol.coe_toRingHom]
    have h : p.val A.t = y := p.property
    rw [h, hy, taylor_t, p.property]
    simp [rescale_X]

end

variable {g : ℕ} (hg : A.SplittingBudget g)

section Field

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
  {τ : k →+* K} {s y : K}
  (t : K →+* K⟦X⟧) (ht : ∀ a, constantCoeff (t a) = a)
  (hb : ∀ i a, ‖coeff i (t a)‖ ≤ ‖a‖)
  (hk : ∀ c, t (τ c) = C (τ c))
  (hy : t y = C y + C s * X)

include ht hb hk hy

theorem field_aux
    {F : Type} [NormedField F] [IsUltrametricDist F] [NormedAlgebra K F]
    [FiniteDimensional K F] (d : Module.finrank K F ∣ g)
    (p : A.FiberOver τ y F) (i : ℕ) (x : A) :
    ‖p.val (A.hasse i x)‖ * (‖s‖ * ‖(g : K)‖ ^ 2) ^ i ≤ ‖p.val x‖ := by
  obtain ⟨f,hf,he,h⟩ := Ultrametric.lift_norm t ht hb d
  have b := h i (p.val x)
  rw [rescale_id p f hf _ (s := algebraMap K F s)] at b
  · simpa only [mul_pow, norm_mul, norm_pow, norm_algebraMap',
      ← map_natCast (algebraMap K F) g, mul_comm, mul_left_comm, mul_assoc] using b
  · simp [he,hy]
  · intro c
    rw [RingHom.comp_apply, he, hk]
    simp

include hg in
theorem field_bound (hd : L.d.eval₂ τ y ≠ 0)
    {E : Type} [NormedField E] [IsUltrametricDist E] [NormedAlgebra K E] [IsAlgClosed E]
    (p : A.FiberOver τ y E) (i : ℕ) (x : A) :
    ‖p.val (A.hasse i x)‖ * (‖s‖ * ‖(g : K)‖ ^ 2) ^ i ≤ ‖p.val x‖ := by
  have d : Module.finrank K (A.fiberField τ y E) ∣ g := by
    rcases hg with ⟨T,h,hT,rfl⟩ | rfl
    · exact h.finrank_fiberField_dvd τ y E hT hd
    · exact A.finrank_fiberField_dvd_factorial ..
  exact field_aux t ht hb hk hy d (lowerFiberOver p) i x

end Field

variable [CharZero k]
  {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {R : ℝ}
  (hR : 0 < R) (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0)

open DiskEstimates

include hg hd

include hR in
theorem cauchy {x : A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
    (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.val x)‖ * (R * ‖(g : Ω)‖ ^ 2) ^ i ≤ M := by
  rw [coeff_taylor]
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  have hgp : 0 < ‖(g : Ω)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hg.ne_zero)
  apply le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul
      ((Filter.tendsto_id.mul_const _).pow _)) tendsto_const_nhds
  apply (frequently_norm Ω hR).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  obtain ⟨K,_,_,_,σ,z,hz,hσ,hden⟩ := Gauss.exists_completedGauss
    (Gauss.pullAbs (.id Ω)) Gauss.nonarch_pullAbs (NormedField.exists_one_lt_norm Ω)
  change ∀ a, ‖σ a‖ = ‖a‖ at hσ
  let y := σ c + σ s * z
  have hk := ReadsDisk.scaled (ι := ι) hσ hz c hs
  have : CharZero K := charZero_of_injective_ringHom σ.injective
  obtain ⟨E,_,_,_,_,_,-⟩ := Gauss.exists_closure K
  have he : ReadsDisk ι c ‖s‖ ((algebraMap K E).comp (σ.comp ι)) (algebraMap K E y) := by
    rw [show y = _ from rfl, map_add, map_mul]
    exact ReadsDisk.scaled (by simp [hσ]) (hz.map _ (norm_algebraMap' E)) c hs
  have ht : 0 < (‖s‖ * ‖(g : Ω)‖ ^ 2) ^ i := by positivity
  refine (le_div_iff₀ ht).mp
    ((he.bound_iff hs' hd _ (div_nonneg hM ht.le)).mpr ?_ p.val (by simp [p.property]))
  intro q
  rw [le_div_iff₀ ht]
  refine le_trans ?_ ((he.bound_iff hs' hd _ hM).mp
    (fun p hp => h p (hp.trans_lt hs')) q)
  obtain ⟨t,h0,hb,hk',hz'⟩ := hz.exists_taylor hden
  rw [← hσ s, ← hσ (g : Ω), map_natCast]
  apply field_bound hg t h0 hb (fun a => hk' (ι a)) _ (hk.ne L.ne) q
  simp only [map_add, map_mul, hk', hz']
  ring

include hR

open scoped LaurentSeries

theorem exact_iff {s : Ω} (hs : 0 < ‖s‖) (hr : ‖s‖ ≤ R * ‖(g : Ω)‖ ^ 2)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c ‖s‖ x ≤ M ↔
      ∀ (p : A.Fiber ι c) (i : ℕ), ‖coeff i (A.taylor p.val x)‖ * ‖s‖ ^ i ≤ M := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  obtain ⟨E,_,_,_,_,σ,hσ⟩ :=
    Gauss.exists_laurent (Gauss.pullAbs (.id Ω)) Gauss.nonarch_pullAbs
  let f := σ.comp (HahnSeries.ofPowerSeries ℤ Ω)
  let τ := σ.comp (algebraMap Ω Ω⸨X⸩)
  let y := σ (HahnSeries.single 1 1)
  have hX : f X = y := by simp [f,y,HahnSeries.ofPowerSeries_X]
  have hC (a : Ω) : f (C a) = τ a := by
    dsimp only [f, RingHom.comp_apply]
    rw [HahnSeries.ofPowerSeries_C]
    rfl
  have hy : IsGauss τ y := hσ.isGauss
  have read := ReadsDisk.scaled (ι := ι) hσ.norm_algebraMap hy c hs
  let lift (p : A.Fiber ι c) : A.Fiber (τ.comp ι) (τ c + τ s * y) :=
    ⟨⟨f.comp ((rescale s).comp (A.taylor p.val).toRingHom), by simp [rescale_C0,hC]⟩,
      by
        change f (rescale s (A.taylor p.val A.t)) = _
        simp [p.property,rescale_C0,rescale_X,hC,hX]⟩
  have inj : Function.Injective f := σ.injective.comp HahnSeries.ofPowerSeries_injective
  have hlift : A.IsSplitting lift := by
    refine .of_injective (read.ne L.ne) ?_ (A.card_fiber (hd _ (by simpa)))
    intro p q h
    refine Subtype.ext (DFunLike.ext _ _ (fun a => ?_))
    have he : rescale s (A.taylor p.val a) = rescale s (A.taylor q.val a) :=
      inj (DFunLike.congr_fun (congrArg Subtype.val h) a)
    simpa [rescale_zero] using congrArg constantCoeff he
  rw [read.spectral_split hlift hx hM]
  refine forall_congr' fun p => ?_
  have hb (i : ℕ) :
      ‖coeff i (rescale s (A.taylor p.val x))‖ ≤ A.spectralAt ι c R x := by
    rw [coeff_rescale, norm_mul, norm_pow, mul_comm]
    refine le_trans ?_ (cauchy hg hR hd (spectralAt_nonneg ..)
      (fun p hp => le_spectralAt hx p hp.le) p i)
    gcongr
  simpa [coeff_rescale, mul_comm] using!
    hσ.norm_coe_le_iff (rescale s (A.taylor p.val x)) ⟨_,hb⟩ (R := M)

theorem coeff_le {S : ℝ} (hS : 0 < S) (hle : S ≤ R * ‖(g : Ω)‖ ^ 2)
    {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.val x)‖ * S ^ i ≤ A.spectralAt ι c S x := by
  apply le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul (Filter.tendsto_id.pow i)) tendsto_const_nhds
  apply (frequently_norm Ω hS).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  exact (exact_iff hg hR hd hs (hs'.le.trans hle) hx
    (spectralAt_nonneg ..)).mp (spectralAt_mono hx hs'.le) p i

theorem window {S : ℝ} (hS : 0 < S) (hle : S ≤ R * ‖(g : Ω)‖ ^ 2)
    {n : ℕ} {x : A} (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (p : A.Fiber ι c) (i : ℕ), i ≤ n → ‖coeff i (A.taylor p.val x)‖ * S ^ i ≤ M) :
    A.spectralAt ι c S x ≤ M := by
  rw [← show M * (S/S)^n = M by simp [hS.ne']]
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
    (tendsto_const_nhds.mul ((tendsto_const_nhds.div Filter.tendsto_id hS.ne').pow n))
  apply (frequently_norm Ω hS).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  let q := S / ‖s‖
  have hq : 1 < q := (one_lt_div hs).mpr hs'
  have hqp := zero_lt_one.trans hq
  let m := A.spectralAt ι c ‖s‖ x
  have radial : A.spectralAt ι c S x ≤ m * q ^ n :=
    (A.spectralBounds_ultra ι).radial hx c hs hs'.le
  suffices m ≤ M from radial.trans (mul_le_mul_of_nonneg_right this (pow_nonneg hqp.le _))
  have hm : m ≤ max M (m / q) := by
    refine (exact_iff hg hR hd hs (hs'.le.trans hle) hx.1
      (hM.trans (le_max_left ..))).mpr ?_
    intro p i
    by_cases hi : i ≤ n
    · refine le_max_of_le_left (le_trans ?_ (h p i hi))
      gcongr
    · refine le_max_of_le_right ((le_div_iff₀ hqp).mpr ?_)
      rw [← mul_le_mul_iff_left₀ (pow_pos hqp n), mul_assoc, ← pow_succ']
      apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le
        (show n+1 ≤ i by omega)) (by positivity))
      rw [mul_assoc, ← mul_pow, show ‖s‖ * q = S from mul_div_cancel₀ _ hs.ne']
      exact (coeff_le hg hR hd hS hle hx.1 p i).trans radial
  by_contra! ht
  exact not_lt_of_ge hm (max_lt ht
    ((div_lt_iff₀ hqp).mpr (lt_mul_of_one_lt_right (hM.trans_lt ht) hq)))

end UltraDisk

theorem ultraDiskBounds
    [CharZero k]
    {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
    (A : Cover L) (ι : k →+* Ω) {g : ℕ} (hg : A.SplittingBudget g)
    {c : Ω} {R : ℝ} (hR : 0 < R)
    (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0) :
    A.DiskBounds ι c R (R * ‖(g : Ω)‖ ^ 2) (R * ‖(g : Ω)‖ ^ 2) (fun _ ↦ 1) := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  have hg0 := norm_pos_iff.mpr (Nat.cast_ne_zero (R := Ω) |>.mpr hg.ne_zero)
  have hS := mul_pos hR (pow_pos hg0 2)
  exact
    { cauchy := UltraDisk.cauchy hg hR hd
      coeff_le := UltraDisk.coeff_le hg hR hd hS le_rfl
      window := fun hx _ hM h => (UltraDisk.window hg hR hd hS le_rfl hx hM h).trans
        (one_mul _).symm.le }

end OAI.NumberTheory.Transcendence.Curves.Cover
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_SpectralProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.U_locPathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.U_pathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wshift_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local estimates: complex disk and assembly

For the complex disk we use analytic continuation in the open disk of radius R.
A regular section with poles of order at most n at infinity has
degree-n growth by the spectral inequalities. On the quarter-disk,
the tail beyond n thus contributes at most 1/3 of the norm there.
-/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Metric Filter PowerSeries
open scoped Topology

variable {k : Type} [Field k] {L : Line k} {A : Cover L}
    {ι : k →+* ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hd : ∀ z, ‖z - c‖ < R → L.d.eval₂ ι z ≠ 0)
include hR hd

private theorem diskBranch {z : ℂ} (hz : z ∈ ball c R)
    (p : A.Pt ι) (hp : A.z p = z) :
    ∃ s : ℂ → A.Pt ι,
      s z = p ∧ (∀ w ∈ ball c R, A.z (s w) = w) ∧
      ∀ x : A, DifferentiableOn ℂ (fun w => s w x) (ball c R) ∧
        taylorSeries c (fun w => s w x) = A.taylor (s c) x := by
  classical
  let f : C(ball c R, U (L.poles ι)) :=
    ⟨fun w => ⟨w.1, mt (L.mem_poles ..).mp (hd _ (mem_ball_iff_norm.mp w.2))⟩, by fun_prop⟩
  let := (convex_ball c R).contractibleSpace ⟨_, hz⟩
  let := (convex_ball c R).locallyPathConnectedSpace
  obtain ⟨F, hp', hF⟩ := ((A.isCoveringMap ι).existsUnique_continuousMap_lifts
    f ⟨z, hz⟩ p (Subtype.ext hp)).exists
  let s (w : ℂ) := if h : w ∈ ball c R then F ⟨w,h⟩ else p
  have he : (ball c R).domRestrict s = F := by
    funext w; exact dite_eq_left w.2
  have hcont : ContinuousOn s (ball c R) := by
    rw [continuousOn_iff_continuous_domRestrict, he]
    exact F.continuous
  have hs (w) (hw : w ∈ ball c R) : A.z (s w) = w := by
    simp only [s, dite_eq_left hw]
    exact congrArg Subtype.val (congrFun hF ⟨w,hw⟩)
  have hn (w) (hw : w ∈ ball c R) : A.z ∘ s =ᶠ[𝓝 w] id :=
    eventually_of_mem (isOpen_ball.mem_nhds hw) (fun v hv => hs v hv)
  have ha (x : A) : AnalyticOnNhd ℂ (fun w => s w x) (ball c R) := fun w hw =>
    A.analyticAt_eval (hcont.continuousAt (isOpen_ball.mem_nhds hw))
      (analyticAt_id.congr (hn w hw).symm) x
  have hc := mem_ball_self (x:=c) hR
  exact ⟨s, by simpa only [s, dite_eq_left hz], hs, fun x => ⟨(ha x).differentiableOn,
    A.taylorSeries_eq_taylor (p := s) (hn c hc) (fun x => ha x _ hc) x⟩⟩

private theorem cauchy_complex {x : A} {M : ℝ}
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
    (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * R ^ i ≤ M := by
  obtain ⟨s,hsc,hs,ha⟩ := diskBranch hR hd (mem_ball_self hR) p.val p.property
  rw [← hsc, ← (ha x).2]
  have ht : Tendsto (fun r => r ^ i) (𝓝[<] R) (𝓝 (R ^ i)) := tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id.pow i)
  refine le_of_tendsto (tendsto_const_nhds.mul ht) ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  rw [← le_div_iff₀ (pow_pos hr.1 i)]
  refine norm_coeff_taylorSeries_le hr.1 (DifferentiableOn.diffContOnCl
    ((ha x).1.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr.2)))) ?_ i
  intro z hz
  have hz' := closedBall_subset_ball hr.2 (sphere_subset_closedBall hz)
  exact h (s z) (by rw [hs z hz']; exact mem_ball_iff_norm.mp hz')

private theorem coeff_le_complex {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * R ^ i ≤ A.spectralAt ι c R x :=
  cauchy_complex hR hd (fun q hq => le_spectralAt hx q hq.le) p i

private theorem disk_complex [CharZero k] :
    A.DiskBounds ι c R R (R / 4) (fun n => 2 * (n+1 : ℝ)) := by
  refine ⟨fun _ => cauchy_complex hR hd, coeff_le_complex hR hd, ?_⟩
  intro n x hx M hM hj
  let S := A.spectralAt ι c (R/4) x
  have hS : 0 ≤ S := spectralAt_nonneg ..
  suffices S ≤ S / 3 + (n+1 : ℝ) * M by
    change S ≤ _
    linarith
  have h4 : R / 4 < R := by linarith
  have hg := (A.spectralBounds_complex ι).radial hx c (by positivity) h4.le
  rw [show R / (R/4) = 4 by field_simp] at hg
  refine spectralAt_le (by positivity) fun p hp => ?_
  have hz := mem_ball_iff_norm.mpr (hp.trans_lt h4)
  obtain ⟨s,hsp,hs,ha⟩ := diskBranch hR hd hz p rfl
  have ht := hasSum_taylorSeries (ha x).1 hz
  rw [(ha x).2, hsp] at ht
  let q : A.Fiber ι c := ⟨s c, hs c (mem_ball_self hR)⟩
  let f (i : ℕ) := coeff i (A.taylor q.1 x) * (A.z p - c)^i
  change HasSum f (p x) at ht
  have hf (i : ℕ) : ‖f i‖ ≤ ‖coeff i (A.taylor q.1 x)‖ * (R/4)^i := by
    simp only [f, norm_mul, norm_pow]
    gcongr
  refine (norm_le_norm_sub_add (p x) (∑ i ∈ Finset.range (n+1), f i)).trans
    (add_le_add ?_ ?_)
  · -- tail
    have high (i : ℕ) : ‖f (i + (n+1))‖ ≤ S / 4 * (1/4)^i := by
      refine (hf _).trans ?_
      rw [div_pow, ← mul_div_assoc]
      have hb := (coeff_le_complex hR hd hx.1 q (i + (n+1))).trans hg
      refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
      change S * 4^n / _ ≤ _
      apply le_of_eq
      rw [pow_add, pow_succ, div_pow, one_pow]; field_simp
    have geom : HasSum (fun i => S / 4 * (1/4)^i) (S/3) := by
      convert! (hasSum_geometric_of_lt_one (r := 1/4) (by norm_num)
        (by norm_num)).mul_left (S/4) using 1
      all_goals try with_reducible_and_instances rfl
      ring
    exact ((hasSum_nat_add_iff' (n+1)).mpr ht).norm_le_of_bounded geom high
  · simpa using norm_sum_le_of_le (Finset.range (n+1))
      (fun i hi => (hf i).trans (hj q i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))

omit hR hd

theorem SpectralKit.assemblyStep : SpectralKit where
  complex := spectralBounds_complex
  finite := spectralBounds_ultra
  gauss := gauss_iff
  diskComplex _ _ _ _ hr h := disk_complex hr h
  diskFinite := ultraDiskBounds

end OAI.NumberTheory.Transcendence.Curves.Cover
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_WindowProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.finiteDimensional_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Cover.isGalois_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.Cover.normal_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wshift_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo _root_.OAI.NumberTheory.Transcendence.apply_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Losses in window inequalities

All the comparisons in `Window` have loss of bounded mean when
the splitting degree budget g stays bounded;
as g varies the mean bound grows logarithmically
(and the archimedean losses remain bounded).
We can take loss zero at places separated from bad geometry
and of residue characteristic prime to g.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover.WindowProof

open Arith Real

variable {L : Line qbar} {g : ℕ} {c : qbar} {v : Emb qbar} {E : ℝ}

lemma K_ge (L : Line qbar) : 7 ≤ K L := by unfold K; simp

namespace Enough

variable (h : Enough L g c v E)
include h

theorem scale (x : ℝ) (hx : x ≤ 7) : x * E ≤ K L * E :=
  mul_le_mul_of_nonneg_right (hx.trans (K_ge L)) h.nonneg

theorem loss_nonneg : 0 ≤ K L * E :=
  (zero_mul E).symm.le.trans (h.scale 0 (by norm_num))

theorem add (x y : closureAt v.base) :
    ‖x + y‖ ≤ exp E * max ‖x‖ ‖y‖ := by
  by_cases hv : v.base = none
  · exact (norm_add_le ..).trans (((add_le_add (le_max_left ..) (le_max_right ..)).trans_eq
      (two_mul _).symm).trans (mul_le_mul_of_nonneg_right
      ((by norm_num : (2 : ℝ) ≤ 4).trans (h.arch hv)) (by positivity)))
  · have := closureAt.isUltrametricDist hv
    exact (IsUltrametricDist.norm_add_le_max ..).trans (le_mul_of_one_le_left
      (by positivity) (one_le_exp h.nonneg))

theorem close (t : qbar) (ht : v.abv t ≤ exp E)
    {z : closureAt v.base} (hz : ‖z - v.hom t‖ ≤ 1) :
    ‖z‖ ≤ exp (2*E) := by
  rw [two_mul, exp_add, ← sub_add_cancel z (v.hom t)]
  exact (h.add ..).trans (mul_le_mul_of_nonneg_left
    (max_le (hz.trans (one_le_exp h.nonneg)) ht) (exp_nonneg _))

theorem radius : exp (-(2*E)) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) h.nonneg))

open Polynomial in
theorem lower {z : closureAt v.base} (hz : ‖z - v.hom c‖ < exp (-(2*E))) :
    exp (-(K L * E)) ≤ ‖L.d.eval₂ v.hom z‖ := by
  have gap (w) (hw : w ∈ (L.d.map v.hom).roots) : exp (-(2*E)) ≤ dist z w := by
    rw [(IsAlgClosed.splits _).roots_map] at hw
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hw
    rw [dist_eq_norm]
    by_contra! he
    refine not_lt_of_ge (h.gap _ hu) ?_
    rw [← Emb.norm_hom, _root_.map_sub, ← sub_add_sub_cancel (v.hom c) z (v.hom u),
      show -E = E + -(2*E) by ring, exp_add]
    refine (h.add ..).trans_lt (mul_lt_mul_of_pos_left (max_lt ?_ he) (exp_pos _))
    rwa [norm_sub_rev]
  have hb := DiskEstimates.norm_eval_ge (IsAlgClosed.splits _) (exp_nonneg _) gap
  rw [eval_map, natDegree_map, leadingCoeff_map] at hb
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h.lead
    (pow_nonneg (exp_nonneg _) _)).trans hb)
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  unfold K; linarith only [h.nonneg]

variable {A : Cover L}

theorem disk [SpectralKit] (hg : A.SplittingBudget g) :
    ∃ S W loss,
      A.DiskBounds v.hom (v.hom c) (exp (-(2*E))) S W loss ∧
      exp (-(4*E)) ≤ W ∧ W ≤ 1 ∧ W ≤ S ∧
      ∀ n : ℕ, loss n ≤ exp ((n+1:ℝ)*E) := by
  have hd : ∀ z, ‖z - v.hom c‖ < exp (-(2*E)) → L.d.eval₂ v.hom z ≠ 0 :=
    fun _ hz => norm_pos_iff.mp ((exp_pos _).trans_le (h.lower hz))
  by_cases hv : v.base = none
  · have ha := h.arch hv
    obtain ⟨base,σ⟩ := v
    change base = none at hv
    subst base
    refine ⟨_, _, _, SpectralKit.diskComplex A σ (exp_pos _) hd, ?_,
      by linarith only [h.radius], by linarith [exp_pos (-(2*E))], fun n => ?_⟩
    · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
      refine (mul_le_mul_of_nonneg_left ha (exp_nonneg _)).trans ?_
      rw [← exp_add, exp_le_exp]
      linarith only [h.nonneg]
    · rw [add_mul, one_mul, add_comm _ E, exp_add, exp_nat_mul]
      have h2 : 2 ≤ exp E := by linarith only [ha]
      exact mul_le_mul h2
        ((show (n:ℝ)+1 ≤ 2^n by exact_mod_cast Nat.lt_two_pow_self).trans
          (pow_le_pow_left₀ (by norm_num) h2 n)) (by positivity) (exp_nonneg _)
  · have := closureAt.isUltrametricDist hv
    refine ⟨_, _, _, SpectralKit.diskFinite A v.hom hg (exp_pos _) hd, ?_, ?_, le_rfl,
      fun n => one_le_exp (mul_nonneg (by positivity) h.nonneg)⟩
    · have hm := h.degree
      rw [← Emb.norm_hom, map_natCast] at hm
      rw [show -(4*E) = -(2*E) + (-E + -E) by ring, exp_add, exp_add, ← sq]
      gcongr
    · exact (mul_le_of_le_one_left (by positivity) h.radius).trans (pow_le_one₀ (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one _ _))

variable {B : ℝ} (hs : A.SpectralBounds v.hom B)
include hs

theorem growth {n : ℕ} {x : A} (hx : x ∈ A.W n)
    {t : qbar} (ht : v.abv t ≤ exp E) (p : A.Pt v.hom)
    (hp : ‖A.z p - v.hom t‖ ≤ 1) :
    ‖p x‖ ≤ exp (((n : ℝ)+1) * (K L * E)) * A.spectral v.hom x := by
  rw [mul_comm]
  refine (hs.growth hx p).trans (mul_le_mul_of_nonneg_left ?_ (spectral_nonneg ..))
  refine (pow_le_pow_left₀ (by positivity)
    (max_le (one_le_exp h.loss_nonneg)
      ((h.close t ht hp).trans (exp_le_exp.mpr (h.scale 2 (by norm_num))))) n).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) h.loss_nonneg

omit h hs in
lemma pay {l a x s y : ℝ} {i : ℕ} (hx : 0 ≤ x) (hs' : exp (-l) ≤ s)
    (hb : s ^ i * x ≤ exp (a * l) * y) :
    x ≤ exp ((a + i) * l) * y := by
  rw [add_comm a, add_mul, exp_add, mul_assoc, ← inv_mul_le_iff₀ (exp_pos _),
    ← exp_neg, ← mul_neg, exp_nat_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg _) hs' i) hx).trans hb

open PowerSeries

omit h hs in
theorem abv_coeff (p : A.Fiber (.id _) c) (x : A) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) =
      ‖coeff i (A.taylor (A.pushFiber v.hom p).val x)‖ := by
  rw [coeff_taylor, coeff_taylor]
  rfl

theorem window' [SpectralKit] (hg : A.SplittingBudget g) :
    A.Window c v (K L * E) := by
  obtain ⟨S,W,loss,d,lo,up,ws,loss_le⟩ := h.disk hg
  have pos := (exp_pos _).trans_le lo
  refine ⟨h.loss_nonneg, ?_, ?_, ?_⟩
  · intro n r x hx p i
    rw [abv_coeff, show (n:ℝ)+i+r+1 = n+1+r+i by ring]
    refine pay (norm_nonneg _) ((exp_le_exp.mpr (neg_le_neg
      (h.scale 4 (by norm_num)))).trans (lo.trans ws)) ?_
    rw [mul_comm]
    refine d.cauchy (mul_nonneg (exp_nonneg _) (spectral_nonneg ..)) (fun q hq => ?_)
      (A.pushFiber v.hom p) i
    refine pay (norm_nonneg _) (h.lower hq) ?_
    rw [← norm_pow_poly_smul]
    exact h.growth hs hx h.center q (hq.le.trans h.radius)
  · intro n x hx M hM hj
    have ht : A.spectralAt v.hom (v.hom c) W x ≤ loss n * M := by
      refine d.window hx hM fun p i hi => ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ pos.le up)).trans ?_
      obtain ⟨q,rfl⟩ := (A.bijective_pushFiber (ι:=.id _) v.hom).2 p
      exact (abv_coeff q x i).symm.le.trans (hj (q, ⟨i, by omega⟩))
    refine (hs.compare hx (c := v.hom c) pos (s := exp (6*E))
      (one_le_exp (mul_nonneg (by norm_num) h.nonneg)) ?_).trans ?_
    · intro z hz
      rw [sub_zero] at hz
      refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (exp_nonneg (6*E)))
      rw [← exp_add, show 6*E + -(4*E) = E+E by ring, exp_add, sub_eq_add_neg]
      refine (h.add ..).trans (mul_le_mul_of_nonneg_left
        (max_le (hz.trans (one_le_exp h.nonneg)) ?_) (exp_nonneg _))
      rw [norm_neg]
      exact h.center
    · rw [mul_comm, ← exp_nat_mul]
      refine (mul_le_mul_of_nonneg_left (ht.trans
        (mul_le_mul_of_nonneg_right (loss_le _) hM)) (exp_nonneg _)).trans ?_
      rw [← mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hM
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.scale 7 le_rfl) (by positivity))
      linarith only [h.nonneg]
  · intro n x hx z hz e he j hj p
    refine (he.initial_bound (σ := v.hom) hs hx.1 hj p).trans
      (spectralAt_le (mul_nonneg (exp_nonneg _) (spectral_nonneg ..))
        (h.growth hs hx (t := z.getD 0) ?_))
    cases z with
    | none => simpa using exp_nonneg E
    | some w => exact h.puncture w ((Polynomial.mem_roots L.ne).mpr (hz w rfl))

omit hs

theorem window [SpectralKit] (hg : A.SplittingBudget g) :
    A.Window c v (K L * E) := by
  by_cases hv : v.base = none
  · obtain ⟨base,σ⟩ := v
    change base = none at hv
    subst base
    exact h.window' (SpectralKit.complex A σ) hg
  · have := closureAt.isUltrametricDist hv
    exact h.window' (SpectralKit.finite ..) hg

end Enough

/-! ## Budget construction -/

lemma floor_inv {x : qbar} (hx : x ≠ 0) (h : v.abv x⁻¹ ≤ exp E) :
    exp (-E) ≤ v.abv x := by
  rw [exp_neg]
  rw [map_inv₀] at h
  simpa using (inv_anti₀ (inv_pos.mpr (v.abv.pos hx)) h)

theorem degreeCost (g : ℕ) :
    ∃ f : Emb qbar → ℝ,
      Emb.Budget f (log (g + 2)) ∧ (∀ v, v.base = none → f v ≤ 0) ∧
      (g ≠ 0 → ∀ v, exp (-(f v)) ≤ v.abv g) := by
  let d (_ : Unit) := (g : qbar)⁻¹
  refine ⟨_, (Emb.budget_logsAff (Set.finite_range d)).mono ?_, ?_, ?_⟩
  · change height _ ≤ _
    have h := height_intCast qbar (g:ℤ)
    simp only [Int.cast_natCast, Int.norm_natCast] at h
    rw [height_inv, h]
    exact log_le_log (by positivity) (max_le (by linarith) (by linarith))
  · intro v hv
    refine v.logsAff_le le_rfl fun _ => ?_
    have h : v.abv g = (g : ℝ) := by
      simpa using v.abv_intCast_of_base hv (g:ℤ)
    dsimp [d]
    rw [map_inv₀, h, exp_zero]
    cases g
    · norm_num
    · exact inv_le_one_of_one_le₀ (by simp)
  · exact fun hg v => floor_inv (by exact_mod_cast hg)
      (v.abv_le_exp_logsAff (Set.finite_range d) ())

theorem fixedCost (L : Line qbar) (Z : Finset qbar) :
    ∃ (b : ℝ) (f : Emb qbar → ℝ), 0 ≤ b ∧ Emb.Budget f b ∧
      (∀ v, v.base = none → f v ≤ b) ∧
      ∀ c ∈ Z, L.d.eval c ≠ 0 → ∀ (g : ℕ) v E, f v ≤ E → exp (-E) ≤ v.abv g →
        Enough L g c v E := by
  classical
  let P := L.d.roots.toFinset
  let d : Z ⊕ P ⊕ (Z × P) ⊕ Unit → qbar := Sum.elim Subtype.val
    (Sum.elim Subtype.val (Sum.elim
      (fun p => (p.1.val - p.2.val)⁻¹) (fun _ => L.d.leadingCoeff⁻¹)))
  have hd := Set.finite_range d
  have a : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hb := (Emb.budget_logsAff hd).add (Emb.budget_arch a)
  obtain ⟨s, _, hs⟩ := hb.light
  refine ⟨max _ (s none), _, le_max_of_le_left (add_nonneg (affineHeight_nonneg d) a),
    hb.mono (le_max_left ..), ?_, ?_⟩
  · exact fun v hv => le_max_of_le_right (((le_abs_self _).trans (hs v)).trans_eq
      (congrArg s hv))
  intro c hc hz g v E he hdeg
  have h (i) : v.abv (d i) ≤ exp E :=
    (v.abv_le_exp_logsAff hd i).trans (exp_le_exp.mpr
      ((le_add_of_nonneg_right (v.arch_nonneg a)).trans he))
  refine ⟨(hb.nonneg v).trans he, ?_, h (.inl ⟨c,hc⟩), fun w hw =>
    h (.inr (.inl ⟨w,Multiset.mem_toFinset.mpr hw⟩)), ?_, ?_, hdeg⟩
  · intro hv
    rw [← log_le_iff_le_exp (by norm_num : (0:ℝ) < 4)]
    simpa [Emb.arch,hv] using (le_add_of_nonneg_left (v.logsAff_nonneg hd)).trans he
  · intro w hw
    have ne : c ≠ w := fun e => hz (e.symm ▸ (Polynomial.mem_roots L.ne).mp hw)
    exact floor_inv (sub_ne_zero.mpr ne)
      (h (.inr (.inr (.inl (⟨c,hc⟩,⟨w,Multiset.mem_toFinset.mpr hw⟩)))))
  · exact floor_inv (Polynomial.leadingCoeff_ne_zero.mpr L.ne)
      (h (.inr (.inr (.inr ()))))

end OAI.NumberTheory.Transcendence.Curves.Cover.WindowProof

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open WindowProof Real

theorem WindowKit.assemblyStep [SpectralKit] : WindowKit := by
  constructor
  intro L Z
  obtain ⟨b,f,b0,hf,fa,h⟩ := fixedCost L Z
  have K1 := (by norm_num : (1:ℝ) ≤ 7).trans (K_ge L)
  have K0 := zero_le_one.trans K1
  refine ⟨K L * (2*b+1), one_le_mul_of_one_le_of_one_le K1 (by linarith), fun g => ?_⟩
  obtain ⟨d,hd,da,dg⟩ := degreeCost g
  refine ⟨_, ((hf.add hd).mul K0).mono ?_, ?_, ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ K0
    have l : (1:ℝ) - (2:ℝ)⁻¹ ≤ log (g+2) :=
      (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)).trans
        (log_le_log (by norm_num) (by linarith))
    linarith only [mul_le_mul_of_nonneg_left l b0]
  · intro v hv
    exact mul_le_mul_of_nonneg_left
      ((add_le_add (fa v hv) (da v hv)).trans (by linarith)) K0
  · intro c hc hz A hg v
    exact (h c hc hz g v _ (le_add_of_nonneg_right (hd.nonneg v))
      ((exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left
        (hf.nonneg v)))).trans (dg hg.ne_zero v))).window hg

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Proofs_CurvePeriodFoundations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Curve Period Foundations -/

section

theorem OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled_s841_oai :
    OAI.NumberTheory.Transcendence.Curves.RCost.DetCost :=
  @OAI.NumberTheory.Transcendence.Curves.RCost.Short.assemblyStepHeight
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled_s841_oai := @OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled_s841_oai
