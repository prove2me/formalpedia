-- Prove2me | Definitions.hex_37.hex_94.Def_OAIQ843VT018
-- name    : OAIQ843VT018
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T00:02:11.170881+00:00
-- url     : https://prove2.me/theorems/3794472d-3c37-52ec-b2bf-a86cebaeb71c
-- title:
--   Definitions bundle OAIQ843VT018 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.truncated_height_inequality`, `OAI.NumberTheory.Vojta.height_bound_on_open` and `OAI.NumberTheory.Vojta.strong_bombieri_lang`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 31 declarations of OpenAI's Lean: 21 definitions, 4 inductive types or structures and 6 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.cold`, `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.jacobian`, `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Witness.Clean`, `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Witness.Marked`, `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Witness.charge`, `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ultrahom`, `OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.expand`, `OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.factor`, `OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.GoodAux`, `OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Truncate.expand`, `OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.specialize`, `OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.total`, `OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.x`, `OAI.NumberTheory.Vojta.Geometry.Flag.cost`, `OAI.NumberTheory.Vojta.Geometry.Flag.line`, `OAI.NumberTheory.Vojta.Geometry.GoodThreshold`, `OAI.NumberTheory.Vojta.Geometry.HeightMetric.principal`, `OAI.NumberTheory.Vojta.Geometry.SmoothN`, `OAI.NumberTheory.Vojta.Geometry.WeilFacts`, `OAI.NumberTheory.Vojta.Geometry.WeilTheorem`, `OAI.NumberTheory.Vojta.Geometry.cotangent.family`, `OAI.NumberTheory.Vojta.Geometry.cotangent.familyMap`, `OAI.NumberTheory.Vojta.Geometry.logCotangent.family`, `OAI.NumberTheory.Vojta.Geometry.proHeight`, `RingHom.perturb`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_Price_HeightProfile`, `Transcendence_Deep_Frob_LocOmega`, `Vojta_Geometry_ArithmeticJacobian_AdelicUpperBound`, `Vojta_Geometry_ArithmeticJacobian_GlobalCost`, `Vojta_Geometry_ArithmeticJacobian_LocalCost`, `Vojta_Geometry_ArithmeticJacobian_WitnessExistence`, `Vojta_Geometry_Boundary_AuxiliaryCoordinates`, `Vojta_Geometry_Boundary_ChartBounds`, `Vojta_Geometry_Boundary_IntegralBound`, `Vojta_Geometry_Boundary_TruncatedCosts`, `Vojta_Geometry_Comparison_WeilHeights`, `Vojta_Geometry_Height_Metric`, `Vojta_Geometry_Logarithmic_Cotangent`, `Vojta_Geometry_Logarithmic_LogCotangent`, `Vojta_Geometry_Logarithmic_Volume`, `Vojta_Geometry_Numerical_SlopeBounds`, `Vojta_Geometry_Slope_TensorSlopeBound`.
--
--   **Imports.** It imports the bundles `OAIQ843VT014`, `OAIQ843VT015` and `OAIQ843VT016` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ843VT019`; the proofs of `OAI_NumberTheory_ABC_Cost_no_transport`, `OAI.NumberTheory.ABC.Cost.no_transport_s843`, `OAI_NumberTheory_Vojta_Geometry_tensorBound` and `OAI.NumberTheory.Vojta.Geometry.tensorBound_s843`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Preadditive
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
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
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
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Pi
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
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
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
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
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
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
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
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Nullstellensatz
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
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_dd.hex_6d.Def_OAIQ843VT014
import Definitions.hex_06.hex_8a.Def_OAIQ843VT015
import Definitions.hex_c4.hex_ab.Def_OAIQ843VT016

section
-- module Solutions.OAIQ843VT.ExtendedRiemannHypothesis_Price_HeightProfile
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A cold price from a height obstruction

Take as input `TensorHeight.HeightObstruction` from the OAI.NumberTheory.Transcendence library:
on number fields within `ℂ` containing `i`, it supplies a
`Flat.Profile` with a height obstruction for archimedean + dyadic
measurements. Convert it to our price conventions and extract
an archimedean-only obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Flat PeriodRelations Schanuel

variable (v : Profile) {X I : Type} [Fintype I]

variable [Finite X]

lemma direct_fee {s : Finset Plane} {L : Layout Plane X} {T : I → X → ℂ}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (h : Profile.Block s L T) :
    fee v L (∑ i, T i) = soft (v.overhead s) (fun i => fee v L (T i)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [fee_empty]
  rcases (v.overhead_nn s).lt_or_eq with hw | hw
  · apply scaleBot_injective (inv_ne_zero hw.ne')
    apply expBot_injective
    rw [expBot_soft hw.ne']
    simpa only [exp_scaleBot (inv_pos.mpr hw), exp_fee] using v.direct h hs hL hw
  rw [← hw, soft_zero]
  apply le_antisymm
  · rcases isEmpty_or_nonempty I with hI | hI
    · simp [fee_zero]
    obtain ⟨i, hi⟩ := v.sum hL T
    refine le_trans ?_ (Finset.le_sup (f := fun i => fee v L (T i)) (Finset.mem_univ i))
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    simpa [← hw] using hi
  · -- Restrict to a single summand.
    refine Finset.sup_le fun i _ => ?_
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    have hm := v.mono (h.extract hs hL hL (fun _ : Unit => i)
      (Function.injective_of_subsingleton _) (fun _ => L.res_refl _))
    simpa only [v.mul, v.sh_eq_exp, ← hw, zero_mul, Real.rpow_zero, mul_one] using hm

def cold (ht : v.Tight) (hv : Score.Conic v) : ColdPrice ℂ where
  toFlexPrice := flex v
  width_nonneg s _ := by rw [← ht.overhead]; exact v.overhead_nn s
  width_singleton x := by rw [← ht.overhead, v.overhead_subsingleton (by simp)]
  direct hs hL h := by rw [← ht.overhead]; exact direct_fee _ hs hL h
  hom := by
    intro X _ L T a ha
    change fee v _ T = scaleBot a (fee v L T)
    rcases eq_or_ne T 0 with rfl | h
    · simp [fee_zero]
    · have : Nonempty X := (Function.ne_iff.mp h).nonempty
      -- Homogeneity from Conic (also immediate by scaling back).
      have he : v.log (L.map (a • ·)) T = a * v.log L T := by
        simpa only [id_eq, Layout.map_id] using hv.log_smul L T id ha.le
      rw [fee_eq_log _ _ h, fee_eq_log _ _ h, scaleBot_coe,
        Score.logρ_eq, Score.logρ_eq, he, mul_assoc]

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Frob_LocOmega
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Base change of differentials in localized pushouts
-/

noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Diff OAI.NumberTheory.Transcendence.Prelog

namespace RingHom

variable {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  {i : R →+* A} {j : S →+* B} {f : R →+* S} {g : A →+* B}

section

open TrivSqZeroExt

variable {M : Type*} [AddCommGroup M] [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M]

def perturb {δ : A → M} {τ : (triv A).M → M}
    (h : (Diff.over (triv A) i).IsDeriv g δ τ) : A →+* TrivSqZeroExt B M where
  toFun x := ⟨g x, δ x⟩
  map_zero' := TrivSqZeroExt.ext (map_zero g) h.zero
  map_one' := TrivSqZeroExt.ext (map_one g) h.one
  map_add' x y := TrivSqZeroExt.ext (map_add g ..) (h.add x y)
  map_mul' x y := TrivSqZeroExt.ext (map_mul g ..)
    ((h.mul x y).trans (by erw [snd_mul, op_smul_eq_smul]; rfl))

end

end RingHom
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_AdelicUpperBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upper bound for adelic height by discriminant plus truncated counting

Given equipped frame atlas, specializing along a generic sequence of
points, with the number field arithmetic Jacobian theorem (`BoundedDegreeJacobianBound`).
-/

section
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge


variable {k : Type} [Field k] [NumberField k]
  {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp k} {D : Set X} {L : X.Line}
  {I : Type} {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {x : ∀ i, X.pt (F i)} {u : Ultrafilter I}
  {v : ∀ i, Place (F i)} {c : X}

section
variable [CharZero X.Fn] (T : Atlas L D)

def jacobian (a : T.A) : X.Fn := T.b.det (fun j => dlog ℚ (T.f a j))

end

open Function

open TopologicalSpace

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_GlobalCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

namespace Witness

open _root_.MeasureTheory Topology
open ArithmeticLimit (Controlled)

variable {ι K I A : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  (W : Witness u eval H x)

variable [∀ i, NumberField (F i)]

variable {D : Type} (ℓ : ArithmeticLimit u H W.N W.φ)

variable (f : A → D → K) (J : A → K) (sel : ∀ i, Place (F i) → A)
  (g : W.G)

def charge (z : W.Site) : ℝ :=
  cost (W.r z.1) (fun a j => eval (f a j) z.1)
    (fun a => eval (J a) z.1) (sel z.1) (W.base g z)

end Witness

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_LocalCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

namespace Witness

variable {ι K I : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  (W : Witness u eval H x)
  (ℓ : ArithmeticLimit u H W.N W.φ)
  (v : ℓ.V)

local notation "w" => GloballyValuedField.abs (ArithmeticLimit.G ℓ) v

def Clean : Prop :=
  ∀ a, tests (fun g j => W.θ g (x j)) a ≠ 0 → w (tests (fun g j => W.θ g (x j)) a) = 1

def Marked : Prop :=
  ∀ᶠ z : W.Site in ℓ.spot v, Real.log (z.2.abv (W.r z.1)) = -primeStep z.2

end Witness

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_WitnessExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

variable {ι I : Type} {u : Ultrafilter ι} {H : ι → ℝ} {N : ι → Type}
  [∀ i, Field (N i)] [∀ i, NumberField (N i)]

variable {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {eval : K → ∀ i, F i}

noncomputable def ultrahom (heval : IsEval u eval) : K →+* Ultrafield u F where
  toFun x := Ultrafield.mk (eval x)
  map_one' := (Ultrafield.mk_eq_mk (y := 1) |>.mpr heval.one).trans (map_one _)
  map_zero' := Ultrafield.mk_eq_zero.mpr heval.zero
  map_add' x y :=
    (Ultrafield.mk_eq_mk (y := eval x + eval y) |>.mpr (heval.add x y)).trans (map_add ..)
  map_mul' x y :=
    (Ultrafield.mk_eq_mk (y := eval x * eval y) |>.mpr (heval.mul x y)).trans (map_mul ..)

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Boundary_ChartBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

/-! ## Realizing orders -/


/-! ## Costs -/

variable {A I : Type} [Fintype I]

/-! ## Scaling and bounds -/

open Asymptotics

variable {S : Type}

namespace Scale

variable {μ : Scale S}

lemma moderate_of_le {x : S → ℚ} {f : S → ℝ}
    (hf : f =O[μ.l] μ.H) (h : ∀ s, height (x s) ≤ f s) : μ.Moderate x :=
  (isBigO_of_le _ (fun s => by
    rw [Real.norm_of_nonneg (height_nonneg _)]
    exact (h s).trans (le_abs_self _))).trans hf


lemma Moderate.mul {x y : S → ℚ} (hx : μ.Moderate x) (hy : μ.Moderate y) :
    μ.Moderate (x * y) :=
  moderate_of_le (hx.add hy) (fun s => height_mul_le (x s) (y s))

lemma Moderate.zpow {x : S → ℚ} (hx : μ.Moderate x) (n : ℤ) :
    μ.Moderate (x ^ n) := by
  cases n with
  | ofNat n =>
    exact moderate_of_le (hx.const_mul_left (n : ℝ)) (fun s => (height_pow (x s) n).le)
  | negSucc n =>
    exact moderate_of_le (hx.const_mul_left (n.succ : ℝ))
      (fun s => ((height_inv _).trans (height_pow (x s) n.succ)).le)

end Scale


/-! ## Logarithmic Jacobians -/

variable {I A : Type} [Fintype I] [DecidableEq I]

namespace Menu

variable {μ : Scale S} (M : Menu μ I A)

variable [Fintype A]

/-- Overall height budget for costs. -/
def total (s : S) : ℝ := ∑ a, ∑ i, 2 * height (M.y a i s)


end Menu

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Boundary_AuxiliaryCoordinates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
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

variable {I A J : Type} [Fintype I] [DecidableEq I]

/-! ## Jacobian invariance -/


namespace Menu

variable {M : Menu μ I A}

/-! ## Choosing independent auxiliaries -/

section

variable [DecidableEq J]

structure GoodAux (M : Menu μ I A) (t : J → S → ℚ) (E : J → Derivation ℚ μ.K μ.K) :
    Prop where
  ne (j) : μ.q (t j) ≠ 0
  moderate (j) : μ.Moderate (t j)
  zero (j) {x} : x ∈ M.ground → ld (E j) x = 0
  identity (j k) : ld (E j) (μ.q (t k)) = if j = k then 1 else 0

end


/-! ## Expanding -/

namespace Expansion

variable {B : Type} (e : Expansion M J B)


section

variable [DecidableEq J] {t : J → S → ℚ} {E : J → Derivation ℚ μ.K μ.K}

lemma z_ne (ht : GoodAux M t E) (p j) : μ.q (e.z t p j) ≠ 0 := by
  rw [z, map_mul]
  exact mul_ne_zero (e.w_ne _ _) (ht.ne j)

lemma generates (ht : GoodAux M t E) (b : B) (p k) :
    μ.q (e.coords t p k) ∈ IntermediateField.adjoin ℚ
      (Set.range fun k' => μ.q (e.coords t (M.base, b) k')) := by
  let a := (M.base, b)
  let F := IntermediateField.adjoin ℚ (Set.range fun k' => μ.q (e.coords t a k'))
  have mem k' : μ.q (e.coords t a k') ∈ F := IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hz j : μ.q (e.z t a j) ∈ F := mem (.inr j)
  have hF : M.ground ≤ F := by
    rw [ground, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have h := F.div_mem (mem (.inl i)) (zpow_mem (hz (e.key a i)) (e.n a i))
    rw [coords_left, mul_div_cancel_right₀ _ (zpow_ne_zero _ (e.z_ne ht a _))] at h
    exact h

  have ht' j : μ.q (t j) ∈ F := by
    have h := F.div_mem (hz j) (hF (e.w_mem a j))
    rw [z, map_mul, mul_div_cancel_left₀ _ (e.w_ne a j)] at h
    exact h
  have hz' j : μ.q (e.z t p j) ∈ F := by
    rw [z, map_mul]
    exact F.mul_mem (hF (e.w_mem p j)) (ht' j)
  cases k with
  | inr j => exact hz' j
  | inl i =>
    rw [coords_left]
    exact F.mul_mem (hF (M.y_mem _ _)) (zpow_mem (hz' _) _)

def expand [Fintype J] [Nonempty B] (ht : GoodAux M t E) : Menu μ (I ⊕ J) (A × B) where
  D := Sum.elim M.D E
  y := e.coords t
  j p := M.j p.1
  base := (M.base, Classical.ofNonempty)
  generates := e.generates ht _
  moderate p k := by
    have hz j : μ.Moderate (e.z t p j) := (e.w_mod p j).mul (ht.moderate j)
    cases k with
    | inr j => exact hz j
    | inl i => exact (M.moderate _ _).mul ((hz _).zpow _)
  j_ne p := M.j_ne p.1

  jacobian p := by
    let z' j := μ.q (e.z t p j)
    have he : (fun k => μ.q (e.coords t p k)) =
        Sum.elim (fun i => μ.q (M.y p.1 i) * z' (e.key p i) ^ e.n p i) z' := by
      funext k
      cases k with
      | inl i => exact e.coords_left t p i
      | inr => rfl
    rw [M.jacobian, he]
    symm
    apply jac_expand _ (M.y_ne _) (e.z_ne ht p)
    · exact fun j i => ht.zero j (M.y_mem _ i)
    · intro j k
      rw [z, map_mul, ld_mul _ (e.w_ne _ _) (ht.ne _),
        ht.zero j (e.w_mem p k), zero_add, ht.identity]

end


/-! ## Removing noise -/

def factor (u : J → S → ℚ) (s : S) (p : A × B) : I ⊕ J → ℚ :=
  Sum.elim (fun i => u (e.key p i) s ^ e.n p i) (fun j => u j s)


open OAI.NumberTheory.Transcendence.Arith.Gauge

end Expansion
end Menu
end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Boundary_IntegralBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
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


/-! ## Presenting the charts by polynomials -/

namespace Menu

variable {A S : Type} {μ : Scale S} (M : Menu μ I A)

def x : I → μ.K := fun i => μ.q (M.y M.base i)

def specialize (P : MvPolynomial I ℤ) (s : S) : ℚ := aeval (M.values s M.base) P


/-! ## Applying the integer Jacobian bound -/

end Menu

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Boundary_TruncatedCosts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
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


/-! ## Truncation -/

namespace Truncate

variable {N : ℤ}


def expand (N : ℤ) : M.Expansion Unit (I → Set.Icc (-N) N) where
  key _ _ := ()
  n p i := p.2 i
  w _ _ := 1
  w_ne _ _ := by rw [map_one]; exact one_ne_zero
  w_mem _ _ := by rw [map_one]; exact M.ground.one_mem
  w_mod _ _ := Scale.moderate_one


end Truncate


open Truncate

end OAI.NumberTheory.Vojta.Geometry.Boundary.Menu

/-! ## Formulation on purely transcendental fields -/
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Comparison_WeilHeights
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K]
variable {X Y : Scheme.{0}} {π : X ⟶ Sp K}

/-- Absolute logarithmic projective coordinate height formula. -/
def proHeight [IsProper π] {ι : Type} (s : ι → X.Raw) (x : AlgPoint π (AlgebraicClosure K)) : ℝ :=
  Height.logHeight (fun i => x.desc.eval (s i)) / Module.finrank ℚ x.field

local notation "Funcs" p : arg => (AlgPoint p (AlgebraicClosure K) → ℝ)

structure WeilFacts (π : X ⟶ Sp K) [IsProper π] : Prop where
  exists_height (L : X.Line) : ∃ h : Funcs π, IsWeilHeight L h
  iff {L : X.Line} {h : Funcs π} (hh : IsWeilHeight L h) (k : Funcs π) :
    IsWeilHeight L k ↔ ∃ C : ℝ, ∀ x, |k x - h x| ≤ C
  pull {Y : Scheme.{0}} [IsIntegral Y]
      (f : Y ⟶ X) [IsProper (f ≫ π)]
      {L : X.Line} {h : Funcs π} (hh : IsWeilHeight L h) :
    IsWeilHeight (f.lineMap L) (fun y => h (AlgPoint.image f y))
  tensor {L M : X.Line} {h k : Funcs π}
      (hh : IsWeilHeight L h) (hk : IsWeilHeight M k) :
    IsWeilHeight (L * M) (fun x => h x + k x)
  iso {L M : X.Line} {h : Funcs π} (hh : IsWeilHeight L h) (e : L.Isomorphic M) :
    IsWeilHeight M h
  generated {M : X.Line} {ι : Type} [Finite ι] (s : ι → X.Raw) (hs : M.Generates s) :
    IsWeilHeight M (proHeight s : Funcs π)
  criterion {L : X.Line} (h : Funcs π)
      {Y : Scheme.{0}} [IsIntegral Y] (f : Y ⟶ X) [IsProper (f ≫ π)] [Surjective f]
      {M N : Y.Line} (e : (f.lineMap L).Isomorphic (M / N))
      {ι κ : Type} [Finite ι] [Finite κ]
      {s : ι → Y.Raw} {t : κ → Y.Raw} (hs : M.Generates s) (ht : N.Generates t) :
    IsWeilHeight L h ↔ ∃ C : ℝ, ∀ y,
      |h (AlgPoint.image f y) - (proHeight s y - proHeight t y)| ≤ C
  presentation (L : X.Line) :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (f : Y ⟶ X),
      IsProjective (f ≫ π) ∧ Surjective f ∧
        ∃ (M N : Y.Line), (f.lineMap L).Isomorphic (M / N) ∧
          (∃ (ι : Type) (_ : Finite ι) (s : ι → Y.Raw), M.Generates s) ∧
          (∃ (κ : Type) (_ : Finite κ) (t : κ → Y.Raw), N.Generates t)

def WeilTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp K) [IsProper π], WeilFacts π

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Height_Metric
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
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

def principal (s : X.Rawˣ) : HeightMetric (X.principalLine s) :=
  ofFrame (fun x v => Real.log (v.abv (x.eval s)))
    (fun _ => ⟨_, X.reg_principalLine s _, Pi.isUnit_iff.mp s.isUnit _, AdNear.refl _⟩)

end HeightMetric

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Cotangent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

abbrev family (f : X ⟶ S) : LogFam (units S) :=
  ⟨_, unitsMap f⟩

variable {x : X} {ι : Type*} {z : ι → X.Os x}

variable {p : Y ⟶ X} {q : T ⟶ S}

section

variable {g : Y ⟶ T}

abbrev familyMap (w : p ≫ f = g ≫ q) : (family g).Map (family f) (unitsMap q) :=
  ⟨unitsMap p, toUnits_ext w⟩

end

end OAI.NumberTheory.Vojta.Geometry.cotangent
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_LogCotangent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

abbrev family (f : X ⟶ S) (D : Set X) : LogFam (units S) :=
  ⟨_, (divisorial X Dᶜ).toUnits f⟩

end OAI.NumberTheory.Vojta.Geometry.logCotangent
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Volume
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

/-- Smooth of relative dimension n. -/
structure SmoothN (f : X ⟶ S) (n : ℕ) : Prop where
  smooth : Smooth f
  rdim : ∀ x, f.rdim x = n

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_SlopeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Threshold guarantees for Theorem B
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- The inner supremum exists in ℝ, and any smaller nonnegative rational coefficient
gives a Q-effective divisor. -/
structure GoodThreshold (L H : X.Line) : Prop where
  isLUB : IsLUB {t : ℝ | 0 ≤ t ∧ numClass L - t • numClass H ∈ pseudoeffective X}
    (pseudoeffectiveThreshold L H)
  qeff (a b : ℕ) (hb : 0 < b)
    (h : (a : ℝ) / b < pseudoeffectiveThreshold L H) :
    QEff (L ^ b / H ^ a)

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_TensorSlopeBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slope inequality by a InvariantTheory certificate and flags

The certificate gives full flags on each factor and monotone weights.
We split each flag triangularly at a place using near-optimal quotient lifts.
Taking the local limit yields a bound on the invariant by a power of the multilinear norm
times a product of powers of norms of the graded lines. Integrating kills
the invariant by the product formula; weighted sums of degrees are controlled
by summation by parts along each flag and the lower bounds on quotient slopes.
-/

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry
namespace Flag

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}

variable {n : ℕ} (b : Basis (Fin n) K E)

variable (m : AdelicMetric G E)

def line (i : Fin n) : AdelicMetric G K :=
  (m.sub (cut b (i.val + 1))).quotient (proj b i) (proj_surj b i)

def cost (i : Fin n) (v : V) : ℝ := Real.log (line b m i v 1)

end Flag

open Filter Topology

end OAI.NumberTheory.Vojta.Geometry
end
end


