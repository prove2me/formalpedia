-- Prove2me | Definitions.hex_2b.hex_e5.Def_OAIQ843VT001
-- name    : OAIQ843VT001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-15T23:50:34.199837+00:00
-- url     : https://prove2.me/theorems/2be57a9a-b393-5a16-8093-79618c485b76
-- title:
--   Definitions bundle OAIQ843VT001 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.truncated_height_inequality`, `OAI.NumberTheory.Vojta.height_bound_on_open` and `OAI.NumberTheory.Vojta.strong_bombieri_lang`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1429 declarations of OpenAI's Lean: 334 definitions, 60 inductive types or structures, 87 instances, 939 theorems and 9 other declarations. The definitions and types are `AlgebraicGeometry.IsBlowupRing`, `AlgebraicGeometry.IsBlowupRing.graph`, `AlgebraicGeometry.IsBlowupRing.subring`, `AlgebraicGeometry.IsBlowupRing.toSubring`, `AlgebraicGeometry.IsFP`, `AlgebraicGeometry.PSpace.Unimod`, `AlgebraicGeometry.Scheme.Hom.SectionGenerators`, `AlgebraicGeometry.Scheme.Hom.mapRes`, `AlgebraicGeometry.Scheme.Hom.mapRes'`, `AlgebraicGeometry.Scheme.IdealSheafData.quotBy`, `AlgebraicGeometry.Scheme.frobenius`, `AlgebraicGeometry.Scheme.iterateFrobenius`, `AlgebraicGeometry.Scheme.iterateFrobeniusPsh`, `AlgebraicGeometry.Scheme.powMapChar`, `AlgebraicGeometry.generalCoefficients`, `DualNumber.mapCoeff`, `DualNumber.red`, `Finsupp.choose`, `Ideal.cotangentImage`, `Ideal.cotangentRank`, `Ideal.quotBy`, `IntermediateField.AlgebraicDisjoint`, `IntermediateField.acl`, `IsLocalRing.embeddingDim`, `IsLocalRing.jet`, `Matrix.BlockStrictTriangular`, `Matrix.BlockUnitriangular`, `Matrix.blockDepth`, `Module.PdLE`, `Multiset.encoderOfCardBound`, `Multiset.tab`, `MvPolynomial.L1Aux.addNorm`, `MvPolynomial.hasse`, `MvPolynomial.hasseSeries`, `MvPolynomial.l1`, `MvPolynomial.radiusWeight`, `MvPolynomial.translate`, `OAI.LinearAlgebra.GeneralLinear.Elimination.Bad`, `OAI.LinearAlgebra.GeneralLinear.Elimination.Isolated`, `OAI.LinearAlgebra.GeneralLinear.Elimination.Pivotable` and 354 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_Assembly_Estimates`, `ABC_Assembly_Plan`, `ABC_Assembly_Setup`, `ABC_Cost_Data`, `ABC_Cost_TailSplit`, `ABC_Decoder_Decode`, `ABC_Decoder_GroupDefs`, `ABC_Decoder_Packet`, `ABC_Polar_Moments`, `ABC_Probes`, `ABC_Scale`, `ABC_ScaleBounds`, `ABC_ScalePower`, `ABC_Seed`, `ABC_Transport_BoxSpec`, `ABC_Transport_Core`, `ABC_Transport_Defs`, `ABC_Transport_Matrix`, `ABC_Witt_Weight`, `GeneralLinear_Basic`, `GeneralLinear_Bruhat`, `GeneralLinear_Unitriangular`, `Transcendence_Arith_Gauge_Defs`, `Transcendence_Arith_Gauge_NF`, `Transcendence_Arith_Place_Defs`, `Transcendence_Deep_CDGA_Basic`, `Transcendence_Deep_CDGA_Eps`, `Transcendence_Deep_CDGA_Exterior`, `Transcendence_Deep_CDGA_Graded`, `Transcendence_Deep_CDGA_Ideal`, `Transcendence_Deep_Frob_LiftChart`, `Transcendence_Deep_Frob_Scheme`, `Transcendence_Deep_Primitive_ValPair`, `Transcendence_Fields_Core`, `Transcendence_Fields_Disjoint`, `Transcendence_Geo_An_Proper`, `Transcendence_Geo_Analytic_Chart`, `Transcendence_Geo_Analytic_Conjugate`, `Transcendence_Geo_Analytic_Models`, `Transcendence_Geo_Analytic_PlotCat`, `Transcendence_Geo_Analytic_Plots`, `Transcendence_Geo_Analytic_SCV`, `Transcendence_Geo_Analytic_Wirtinger`, `Transcendence_Geo_Blowup_Atlas`, `Transcendence_Geo_Blowup_Proper`, `Transcendence_Geo_Blowup_Ring`, `Transcendence_Geo_Cx_Basic`, `Transcendence_Geo_Ideal_Basic`, `Transcendence_Geo_Ideal_Colon`, `Transcendence_Geo_Ideal_Decompose`, `Transcendence_Geo_Ideal_Line`, `Transcendence_Geo_Ideal_Multiplicity`, `Transcendence_Geo_Limit_Defs`, `Transcendence_Geo_Log_Assoc`, `Transcendence_Geo_Log_Diff`, `Transcendence_Geo_Log_Forms`, `Transcendence_Geo_Log_Kaehler`, `Transcendence_Geo_Log_Ordinary`, `Transcendence_Geo_Log_Pole`, `Transcendence_Geo_Log_Prelog`, `Transcendence_Geo_ModSh_Pull`, `Transcendence_Geo_Point_Density`, `Transcendence_Geo_Point_LocalYoneda`, `Transcendence_Geo_Point_Residue`, `Transcendence_Geo_Proj_Defs`, `Transcendence_Geo_Proj_General`, `Transcendence_Geo_Proj_Projective`, `Transcendence_Geo_Proj_Vector`, `Transcendence_Geo_Proj_VeryAmple`, `Transcendence_Geo_QC_BaseChange`, `Transcendence_Geo_Scheme_FP`, `Transcendence_Geo_Smooth_Basic`, `Transcendence_Geo_Smooth_Closed`, `Transcendence_Geo_Smooth_Dimension`, `Transcendence_Geo_Smooth_NilLift`, `Transcendence_Geo_Smooth_PD`, `Transcendence_Geo_Smooth_Reduced`, `Transcendence_Geo_Smooth_Regular`, `Transcendence_Geo_Smooth_RegularSmooth`, `Transcendence_Geo_Smooth_RingCriterion`, `Transcendence_Geo_Smooth_RingDefs`, `Transcendence_Geo_Smooth_RingTangent`, `Transcendence_Geo_Smooth_RingTangentDefs`, `Transcendence_MatrixApprox_Defs`, `Transcendence_MumfordTate_Refine_Free`, `Transcendence_Schanuel_TensorPrice_Square`, `Transcendence_Shared_Matrix_BlockUnitriangular`, `Transcendence_Shared_MvPolynomial_Coefficient`, `Transcendence_Shared_MvPolynomial_Hasse`, `Transcendence_Shared_MvPolynomial_Norm`, `Transcendence_Shared_MvPolynomial_Sum`, `Transcendence_Shared_MvPolynomial_Support`, `Transcendence_Shared_Rank`, `Transcendence_Shared_SchemeFrobenius`, `Transcendence_Shared_Smooth`, `Transcendence_Tensor_Diagonal_GrammarSocket`, `Transcendence_Tensor_Diagonal_Soup`, `Unitriangular_Basic`, `WeakLimit`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ843VT005`, `OAIQ843VT006`, `OAIQ843VT007` and `OAIQ843VT009`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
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
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.ENat.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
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
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma

section
-- module Solutions.OAIQ843VT.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434

/-- Mathlib's newer `TensorProduct.inductionOn` (no `zero` case: it is the `tmul` case at
`0 ⊗ₜ 0`); ours has only `TensorProduct.induction_on`, which asks for one. Not named
`TensorProduct.inductionOn`: inside `namespace OAI` that would make `open TensorProduct` open
`OAI.TensorProduct` instead of Mathlib's. -/
@[elab_as_elim]
theorem tensorInductionOn {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : TensorProduct R M N → Prop} (z : TensorProduct R M N)
    (tmul : ∀ x y, motive (TensorProduct.tmul R x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add
/-- Mathlib d13f23b's `MvPolynomial.monomial_mul_monomial`; ours is `MvPolynomial.monomial_mul`. -/
theorem _root_.MvPolynomial.monomial_mul_monomial {σ R : Type*} [CommSemiring R] {s s' : σ →₀ ℕ}
    {a b : R} : MvPolynomial.monomial s a * MvPolynomial.monomial s' b =
      MvPolynomial.monomial (s + s') (a * b) := MvPolynomial.monomial_mul
/-- Mathlib d13f23b's `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean): the product structure
(InvariantIsing, q251). Explicitly named: the platform's `Def_InvariantIsing` declares an anonymous copy of the same
instance. -/
instance _root_.Matrix.compatMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs <| MeasurableSpace (m → n → α)
/-- Mathlib d13f23b's `BorelSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean; InvariantIsing, q258). -/
instance _root_.Matrix.compatBorelSpace {m n α : Type*} [Countable m] [Countable n] [MeasurableSpace α]
    [TopologicalSpace α] [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
  inferInstanceAs <| BorelSpace (m → n → α)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ843VT.ABC_Polar_Moments
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moment conditions for equivariant polarization

See `polar:moments` and `polar:signs` in §5.
-/

section
namespace OAI.NumberTheory.ABC.Polar

open Fintype

/-- Second and fourth moment conditions on the rows of an integral matrix. -/
structure Moments {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℤ) : Prop where
  second (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 2 = card I * ∑ j, v j ^ 2
  fourth (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 4 ≤ 3 * (card I : ℝ) * (∑ j, v j ^ 2) ^ 2

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ843VT.ABC_Scale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scale of the finite obstruction

We fix the parameters of Theorem 'Finite obstruction' explicitly using a
single scale `S`. The number of channels `n` can be chosen later and can be
arbitrarily large for fixed `S`. In the classical abc proof, `S` need be only
exponential in the inverse of the radical deficit.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC

/-- Master scale `S` and number of channels `n`. -/
structure Scale where
  /-- Upper bound on initial parameters such as Witt length. -/
  S : ℝ
  hS : 10 ^ 10 ≤ S
  /-- Number of channels. -/
  n : ℕ
  hn : 1 ≤ n

namespace Scale

variable (σ : Scale)

/-- Jet radius factor. -/
def rho : ℝ := 1 / σ.S ^ 3

/-- Local saving factor. -/
def zeta : ℝ := 1 / σ.S

/-- Input mask budget. -/
def B : ℝ := σ.S ^ 200

/-- Number of tests in activation up to this size. -/
def mstar : ℕ := ⌈Real.exp (100 * σ.n * σ.B)⌉₊

/-- Required separation of heights. -/
def separation : ℝ := 1 + 64 * σ.mstar / σ.zeta

/-- List length. -/
def N : ℕ := ⌈Real.exp (1000 * σ.n * σ.B)⌉₊

/-- Degree per-channel conversion (polarization). -/
def gamma : ℝ := 1 / σ.S ^ 3

/-- Packet aperture. -/
def a : ℝ := 1 / σ.S ^ 7

/-- Tolerated fraction of unrestricted channels. -/
def beta : ℝ := 1 / σ.S ^ 10

/-- Initial leakage exponent. -/
def lam : ℝ := 1 / σ.S ^ 5

/-- Follow-on leakage exponent. -/
def kappa : ℝ := σ.S ^ 11

/-- Output mask budget multiplier. -/
def cmask : ℝ := σ.S ^ 20

end Scale
end OAI.NumberTheory.ABC
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_ScaleBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic bounds for scale parameters
-/

section
namespace OAI.NumberTheory.ABC.Scale

variable (σ : Scale)

theorem S_pos : 0 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem S_gt_one : 1 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem n_pos : 0 < σ.n := σ.hn

theorem rho_pos : 0 < σ.rho := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem zeta_pos : 0 < σ.zeta := one_div_pos.mpr σ.S_pos

theorem gamma_pos : 0 < σ.gamma := σ.rho_pos

end OAI.NumberTheory.ABC.Scale
end
end

section
-- module Solutions.OAIQ843VT.ABC_Seed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inputs for the finite obstruction
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC

/-- Small integer vectors at separated heights, as in Theorem
'Finite obstruction' (i), at scale `σ`. We choose a power of two `Q`
big enough for polarization, and `σ.n` divisible by `Q^2`. There is no
upper bound on `Q` or `n`; in particular `k` can be fixed before these. -/
structure Seed (σ : Scale) where
  /-- Witt length. -/
  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : s ≤ σ.S
  /-- Dimension of the integer-vector input. -/
  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  /-- Power of two big enough for the sign design. -/
  Q : ℕ
  two_le_Q : 2 ≤ Q
  power_two : ∃ l : ℕ, Q = 2 ^ l
  card_le_Q : Fintype.card Axis ≤ Q
  n_mult : Q ^ 2 ∣ σ.n
  /-- Digit parameter. -/
  k : ℝ
  k_lo : Real.exp (σ.S ^ 225) ≤ k
  /-- Integer inputs. -/
  z : Fin σ.N → Axis → ℤ
  /-- Heights. -/
  H : Fin σ.N → ℝ
  H_ge_sq : ∀ i, k ^ 2 ≤ H i
  H_ge_log : ∀ i, k * Real.log (Fintype.card Axis) ≤ H i
  H_sep : ∀ i j, i < j → σ.separation * H i ≤ H j
  small : ∀ i x, |(z i x : ℝ)| ≤ Real.exp (2 * H i / k)

attribute [instance] Seed.axisFin Seed.axisDec Seed.axisNe

end OAI.NumberTheory.ABC
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Assembly_Plan
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Route planning for assembly

All these choices can be made in terms of the seed alone, before choosing
the probes.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Assembly

variable {σ : Scale}

/-- A polarization matrix and log scales for masks. -/
structure Plan (seed : Seed σ) where
  A : Fin σ.n → seed.Axis → ℤ
  signs : ∀ j x, |A j x| = 1
  moments : Polar.Moments A
  /-- Starting box scale, input masks. -/
  start : ℝ
  /-- Hub scale, output masks. -/
  hub : ℝ
  /-- Large box scale for each label. -/
  far : Fin σ.N → ℝ
  start_eq : start = 100 * σ.S ^ 196
  hub_grid : ∃ t : ℕ, hub = (1 + 1 / (8 * (seed.s : ℝ))) ^ t * start
  hub_lo : σ.S ^ 214 ≤ hub
  hub_hi : hub ≤ 2 * σ.S ^ 214
  far_grid (i) : ∃ t : ℕ, far i = (1 + 1 / (8 * (seed.s : ℝ))) ^ t * hub
  far_lo (i) : 10 * (seed.H i / seed.k) ≤ far i
  far_hi (i) : far i ≤ 20 * (seed.H i / seed.k)

/-- Signed encoding of the integer inputs. -/
def Plan.y {seed : Seed σ} (r : Plan seed) (i : Fin σ.N) (j : Fin σ.n) : ℤ :=
  ∑ x, r.A j x * seed.z i x

/-- Compatible multiplicity parameters, with subexponential growth
in `T`. (The square is just a convenient polynomial.) -/
structure Fits (σ : Scale) (T q : ℕ) : Prop where
  two_le_q : 2 ≤ q
  q_le : q ≤ T ^ 2
  lo : σ.gamma * σ.n * q ≤ T
  hi : (T : ℝ) ≤ 2 * σ.gamma * σ.n * q

end OAI.NumberTheory.ABC.Assembly
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_ScalePower
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing powers at the master scale
-/

section
namespace OAI.NumberTheory.ABC
namespace Scale

theorem mul_power_le (σ : Scale) {c : ℝ} {a b : ℕ} (hc : c ≤ 10 ^ 10) (hab : a < b) :
    c * σ.S ^ a ≤ σ.S ^ b := by
  calc
    _ ≤ σ.S * σ.S ^ a := mul_le_mul_of_nonneg_right (hc.trans σ.hS)
      (pow_nonneg σ.S_pos.le _)
    _ = σ.S ^ (a+1) := by rw [pow_succ']
    _ ≤ σ.S ^ b := pow_le_pow_right₀ σ.S_gt_one.le hab

end Scale
end OAI.NumberTheory.ABC
end
end

section
-- module Solutions.OAIQ843VT.ABC_Assembly_Setup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Making the advance choices
-/

section

namespace OAI.NumberTheory.ABC

open Real Filter

variable {σ : Scale}

namespace Seed

variable (seed : Seed σ)

theorem two_le_s : 2 ≤ seed.s := le_trans (by norm_num) seed.s_lo

theorem s_pos : 0 < seed.s := lt_of_lt_of_le (by decide) seed.two_le_s

instance instNeZeroNatS : NeZero seed.s := ⟨seed.s_pos.ne'⟩

theorem pow_le_k : σ.S ^ 225 ≤ seed.k :=
  (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans seed.k_lo)

theorem one_le_k : 1 ≤ seed.k := (one_le_pow₀ σ.S_gt_one.le).trans seed.pow_le_k

theorem k_pos : 0 < seed.k := zero_lt_one.trans_le seed.one_le_k

theorem one_le_H (i) : 1 ≤ seed.H i := (one_le_pow₀ seed.one_le_k).trans (seed.H_ge_sq i)

theorem H_pos (i) : 0 < seed.H i := zero_lt_one.trans_le (seed.one_le_H i)

end Seed

end OAI.NumberTheory.ABC
end
end

section
-- module Solutions.OAIQ843VT.ABC_Assembly_Estimates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC

open Real

variable {σ : Scale}

namespace Assembly.Plan

variable {seed : Seed σ} (r : Plan seed)

theorem start_le_hub : r.start ≤ r.hub := by
  rw [r.start_eq]
  exact (σ.mul_power_le (by norm_num) (by decide)).trans r.hub_lo

theorem start_pos : 0 < r.start := by
  rw [r.start_eq]
  exact mul_pos (by norm_num) (pow_pos σ.S_pos _)

theorem hub_pos : 0 < r.hub := r.start_pos.trans_le r.start_le_hub

theorem hub_le_far (i) : r.hub ≤ r.far i := by
  obtain ⟨t,h⟩ := r.far_grid i
  rw [h]
  apply le_mul_of_one_le_left r.hub_pos.le
  exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem far_pos (i) : 0 < r.far i := r.hub_pos.trans_le (r.hub_le_far i)

/-- Starting threshold for box expansion. -/
theorem threshold : (σ.S ^ 7)^8 ≤ r.start := by
  rw [r.start_eq, ← pow_mul]
  exact (pow_le_pow_right₀ σ.S_gt_one.le (by decide : 7*8 ≤ 196)).trans
    (le_mul_of_one_le_left (pow_nonneg σ.S_pos.le _) (by norm_num))

theorem threshold' : (seed.s : ℝ) ^ 4 ≤ r.start := by
  apply le_trans _ r.threshold
  rw [← pow_mul]
  exact (pow_le_pow_left₀ (by positivity) seed.s_hi 4).trans
    (pow_le_pow_right₀ σ.S_gt_one.le (by decide))

/-- Input mask budget. -/
theorem budget_start : 4 * (seed.s : ℝ)^3 * r.start ≤ σ.B := by
  have h := σ.S_pos
  rw [r.start_eq]
  calc
    _ ≤ 4 * σ.S^3 * (100 * σ.S^196) := by gcongr; exact seed.s_hi
    _ = 400 * σ.S^199 := by ring
    _ ≤ σ.S^200 := σ.mul_power_le (by norm_num) (by decide)

/-- Output mask budget. -/
theorem budget_hub : 4 * (seed.s : ℝ)^3 * r.hub ≤ σ.cmask * σ.B := by
  have h := σ.S_pos
  have h' := r.hub_pos
  calc
    _ ≤ 4 * σ.S^3 * (2 * σ.S^214) := by
      gcongr
      · exact seed.s_hi
      · exact r.hub_hi
    _ = 8 * σ.S^217 := by ring
    _ ≤ σ.S^220 := σ.mul_power_le (by norm_num) (by decide)
    _ = σ.S^20 * σ.S^200 := by ring

theorem travel_price :
    60 * exp r.hub / seed.k ≤ σ.zeta * σ.gamma / 4 := by
  have hS := σ.S_pos
  have h : (240 * σ.S ^ 4) * exp r.hub ≤ seed.k := by
    calc
      _ ≤ exp (σ.S ^ 214) * exp (2 * σ.S ^ 214) := by
        gcongr
        · calc
            _ ≤ σ.S ^ 214 := σ.mul_power_le (by norm_num) (by decide)
            _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
        · exact r.hub_hi
      _ = exp (3 * σ.S ^ 214) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (σ.S ^ 225) := exp_le_exp.mpr (σ.mul_power_le (by norm_num) (by decide))
      _ ≤ _ := seed.k_lo
  rw [div_le_iff₀ seed.k_pos]
  calc
    _ = σ.zeta * σ.gamma / 4 * ((240 * σ.S ^ 4) * exp r.hub) := by
      unfold Scale.zeta Scale.gamma
      field_simp <;> ring
    _ ≤ _ := by
      have := σ.zeta_pos
      have := σ.gamma_pos
      gcongr

/-- Height costs of the initial and follow-on transports together.
The order in the sum matches matrix multiplication. -/
theorem height {T q : ℕ} (f : Fits σ T q) (i) :
    let a := (q : ℝ) * r.hub * exp r.start
    let b := (q : ℝ) * r.far i * exp r.hub
    (b + 0 + b) + a ≤ σ.zeta * (T * seed.H i) / (4 * σ.n) := by
  intro a b
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hH := seed.H_pos i
  have hn : 0 < (σ.n : ℝ) := Nat.cast_pos.mpr σ.n_pos
  calc
    _ ≤ 3 * b := by
      have h : a ≤ b := by
        have := r.far_pos i
        unfold a b
        gcongr
        · exact r.hub_le_far i
        · exact r.start_le_hub
      linarith
    _ ≤ 3 * (q * (20 * (seed.H i / seed.k)) * exp r.hub) := by
      unfold b
      gcongr
      exact r.far_hi i
    _ = 60 * exp r.hub / seed.k * (q * seed.H i) := by ring
    _ ≤ σ.zeta * σ.gamma / 4 * (q * seed.H i) :=
      mul_le_mul_of_nonneg_right r.travel_price (by positivity)
    _ = σ.zeta * ((σ.gamma * σ.n * q) * seed.H i) / (4 * σ.n) := by field_simp
    _ ≤ _ := by
      have := σ.zeta_pos
      gcongr
      exact f.lo

end Assembly.Plan
end OAI.NumberTheory.ABC
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MatrixApprox_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approximation modulo low rank: shared definitions

`Near r h A B` means the matrices over a normed field differ by
a sum of a matrix of rank at most `r` and a matrix with entries of
norm at most `exp h`. No norm bound on the low rank part is required.

Absolute rather than relative rank; natural logs throughout. Keep
track that a sum over `d` terms may cost `Real.log d` in norm.

`Coord m n K` packages a change of coordinates from `n` to `m`.
`piKronecker` is the finite family variant of the Kronecker product.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

variable {m n K : Type*}

/-- Absolute rank bound as a real number. -/
def LowRank [Fintype n] [Field K] (r : ℝ) (A : Matrix m n K) : Prop :=
  (A.rank : ℝ) ≤ r

variable {ι : Type*} [Fintype ι] {μ ν : ι → Type*} [CommMonoid K]

/-- Kronecker product of a finite family of rectangular matrices. -/
def piKronecker (A : ∀ i, Matrix (μ i) (ν i) K) : Matrix (∀ i, μ i) (∀ i, ν i) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Cost_TailSplit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The common kernel requirement

Part of the transport-data interface (Section 8.1).
-/

section

noncomputable section
namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)

variable {I X Y F : Type} {n : ℕ}

/-- Stack the matrices vertically (shared input space). -/
def vcat (A : I → Matrix Y X F) : Matrix (I × Y) X F :=
  Matrix.of fun p x => A p.1 p.2 x

/--
The transport discrepancies admit the splitting used in Section 12.1 to estimate
a horizontal flattening rank.

For each channel `j`, all the discrepancies have a common input space. They split into
`E`, bounded in rank *after* stacking the labels (equivalently, the intersection of
the kernels has small codimension), and `E'`, with a stronger rank bound per label.
-/
def HasSplit [Field F] [Fintype X]
    (lam κ B : ℝ) (Δ : I → Fin n → Matrix Y X F) : Prop :=
  ∀ j, ∃ E E' : I → Matrix Y X F,
    (∀ i, Δ i j = E i + E' i) ∧
    LowRank (Real.exp (-lam * B) * Fintype.card X) (vcat E) ∧
    ∀ i, LowRank (Real.exp (-κ * B) * Fintype.card X) (E' i)

end OAI.NumberTheory.ABC.Cost
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Decoder_Decode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decoder contract

Matrix formulation of the decoder identities in Definition "Transport data"
of §8. Inputs in good channels are tested on the images of the section,
inputs in bad channels are arbitrary.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {k : Type*} [CommRing k]
  {n : ℕ} {L A R D B V M : Type*}
  [Fintype R] [DecidableEq D] [Fintype V]

/-- Robust decoding (§6 and §8), tested on input matrices of fixed shape. -/
def HasDecode (β : ℝ) (S : L → A → Matrix R D k) (first : A)
    (proj : Matrix B V k) (F : L → Fin n → M → Matrix V B k) : Prop :=
  ∀ (target : L) (mask : Fin n → M),
    ∃ dec : Matrix ((Fin n → B) × D) ((Fin n → V) × R) k,
      ∀ (i : L) (P : Fin n → Matrix V B k) (J : Finset (Fin n)),
        (J.card : ℝ) ≤ β * n →
        (∀ j ∉ J, P j = F i j (mask j)) →
        (∀ a, dec * (piKronecker P ⊗ₖ (S i first - S i a)) = 0) ∧
        (i = target → dec * (piKronecker P ⊗ₖ S i first)
          = piKronecker (fun j => proj * P j) ⊗ₖ (1 : Matrix D D k))

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Gauge_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic gauges

Elementary norm and determinant-cost formalism common to

* the adelic estimates in the growing-cover argument (Paper 1 §R),
* the Minkowski arguments for number fields (in particular Paper 6).

We work on finite-dimensional vector spaces over a field with a system
of absolute values and product formula. Two important instances:

* places of a number field (local degrees, natural logs);
* all local embeddings of an algebraic extension of ℚ, using an integration
  functional, to avoid fixing fields of definition.

Both norms and local determinant costs are defined on the space over the
base field itself, **without** extending scalars to completions.

No inner products, lattices, or measures on the vector spaces are needed to
define the costs here. This is a technical adaptation for proofs of estimates
and is not how targets such as subspace-theorem conclusions are defined.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

/-- A family of absolute values; `P` determines `K`. -/
class System (P : Type*) (K : outParam (Type*)) [outParam (Field K)] where
  /-- Normalized absolute values. -/
  abv : P → AbsoluteValue K ℝ
  /-- Mark the archimedean places. -/
  IsArch : P → Prop
  nonarch (v : P) : ¬ IsArch v → IsNonarchimedean (abv v)
  /-- Weighted sum (or integral); used on light functions only. -/
  mean : (P → ℝ) → ℝ
  /-- Class of functions on which we integrate. -/
  light : (P → ℝ) → Prop

export System (abv IsArch mean)

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Class of functions on which we integrate. -/
abbrev Light (f : P → ℝ) : Prop := System.light f

/-- A cost paid at infinity only. -/
def arch (v : P) (c : ℝ) : ℝ := if IsArch v then c else 0

/-! ## Gauges -/

/-! ## Constructions -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Place_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

section
noncomputable section

-- APIs intended for uniform use over number fields


open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

/-- Finite places, represented as prime ideals. Use the abbrev to
enable dot notation. -/
abbrev FinPlace := HeightOneSpectrum (𝓞 K)

/-- A place of a number field. -/
inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)

variable {K}
variable {L : Type*} [Field L] [NumberField L]

namespace FinPlace

variable (v : FinPlace K)

/-- The rational prime below a prime. -/
def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩

lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _

lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff

lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]

lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]

abbrev place : Place K := .fin v

/-- Absolute ramification index. -/
def e : ℕ := v.asIdeal.ramificationIdx ℤ

/-- Absolute inertia degree. -/
def f : ℕ := v.asIdeal.inertiaDeg ℤ

def deg : ℕ := v.e * v.f

lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..

lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..

lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos

/-- The Mathlib finite place (alternative absolute value normalization). -/
def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v

lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))

/-- The absolute value extending the usual p-adic one. For Mathlib's
normalization `v.mathlib`, take this to the power `v.deg`. -/
def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)

lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'

/-- Restrict a finite place along a field embedding. -/
def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w

omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl

@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm

end FinPlace

/-- A finite place of specified residue characteristic `p`. -/
abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}

variable {p : ℕ}

namespace PPlace

def place (v : PPlace K p) : Place K := .fin v.val

end PPlace

namespace Place

variable (v : Place K)

/-- Normalized to extend the usual absolute values on ℚ. -/
def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv

def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg

/-- The place of ℚ below this place (`none` denotes infinity). -/
def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime

def IsInf : Prop := v.base = none

def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)

section
variable (w : InfinitePlace K) (z : FinPlace K)

@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl

end

lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean

/-- Restrict along a field embedding. -/
def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)

@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]

@[simp] lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]

end Place

namespace Place

variable (v : Place K)

/-- Wrapped completion of K. -/
structure Completion where
  toRaw : AbsoluteValue.Completion v.abv

def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cast of a rational in place completions is defined by composing
with the map from K. This avoids a diamond for the ℚ-algebra instance in
the special case K = ℚ. -/
instance instNormedFieldCompletion : NormedField v.Completion :=
  letI : NormedField v.Completion := fast_instance% v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }

def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

instance instAlgebraCompletion : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }

@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)

end Place

namespace PPlace
variable (v : PPlace K p)

@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Gauge_NF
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

instance instSystemPlace : System (Place K) K where
  abv := Place.abv
  IsArch := Place.IsInf
  nonarch := Place.isNonarchimedean
  mean f := ∑ᶠ v, v.weight * f v
  light := Function.HasFiniteSupport

@[simp] theorem abv_place (w : Place K) : abv w = w.abv := rfl

@[simp] theorem isArch_place (w : Place K) : IsArch w ↔ w.IsInf := Iff.rfl

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Probes
attribute [-instance] _root_.OAI.NumberTheory.ABC.Seed.instNeZeroNatS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe matrices for the finite obstruction

We use the finite-weighted-sum gauge API on places of number fields. The
function witnessing `saving` is a finite-support upper bound on the placewise
minimum of the log norms; as we also need the identity of a small alternative
at each place, we ask for it explicitly.

The effective argument uses `LooseProbeData` with an arbitrary set of labels.
On an ordered list, `Wins` imposes saving and height separation at one label.
`ProbeData` requires these conditions at every label.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC
open NumberField
open OAI.NumberTheory.Transcendence.Arith

/-- Probe matrices as in the finite obstruction theorem, with dimensions and
labels stored as customizable types. The decoded
sections will imply the ranks required for the price argument. -/
structure LooseProbeData (K : Type) [Field K] [NumberField K] (σ : Scale)
    (Label : Type := Fin σ.N) where
  /-- Probe row index. -/
  Row : Type
  /-- Probe column index. -/
  Col : Type
  /-- Set of alternatives. -/
  Alt : Type
  [rowFin : Fintype Row]
  [colFin : Fintype Col]
  [altFin : Fintype Alt]
  [rowDec : DecidableEq Row]
  [colDec : DecidableEq Col]
  [altDec : DecidableEq Alt]
  [rowNe : Nonempty Row]
  [colNe : Nonempty Col]
  [altNe : Nonempty Alt]
  /-- Distinguished probe number 1. -/
  first : Alt
  another : ∃ l : Alt, l ≠ first
  halt : Fintype.card Alt ≤ σ.S
  /-- Scaled heights (`T * H i` in the construction). -/
  h : Label → ℝ
  h_pos : ∀ i, 0 < h i
  /-- Probe matrices. -/
  probe : Label → Alt → Matrix Row Col (𝓞 K)
  upper : ∀ i l (v : Place K) r c,
    v.abv (probe i l r c : K) ≤ Real.exp (Gauge.arch v (3 * h i))
  disjoint : ∀ i l, l ≠ first → ∀ r c, probe i first r c ≠ 0 →
    ∀ c', probe i l r c' = 0
  aspect : Real.log (Fintype.card Row) ≤ σ.n + Real.log (Fintype.card Col)

attribute [instance] LooseProbeData.rowFin LooseProbeData.colFin LooseProbeData.altFin
  LooseProbeData.rowDec LooseProbeData.colDec LooseProbeData.altDec
  LooseProbeData.rowNe LooseProbeData.colNe LooseProbeData.altNe

variable {K : Type} [Field K] [NumberField K] {σ : Scale} {L L' : Type}

/-- Local-minimum saving (see above). -/
def LooseProbeData.Saves (d : LooseProbeData K σ L) (i : L) : Prop :=
  ∃ f : Place K → ℝ, Gauge.Light f ∧
    Gauge.mean f ≤ -σ.zeta * d.h i ∧
    ∀ v, ∃ l, ∀ r c, v.abv (d.probe i l r c : K) ≤ Real.exp (f v)

end OAI.NumberTheory.ABC
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Transport_Core
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport primitives

Shared definitions for Section 7 of "Witt jets, the abc conjecture, and uniform heights
on marked curves".  Includes:

* `discrepancy x y R`: the defect of a transport matrix, as a matrix on packet coordinates;
* `red`: reduction of an integer matrix modulo a prime;
* `RowCost`: logarithmic row-sum bound at infinity;
* `Match`, `EvenFibers`: utilities for synchronizing the indexing of lists of masks.

We work directly with integer transport matrices of nonzero determinant. With this
convention only the archimedean term of the height can be nonzero. We do not insist
that a (separately built) transport in the opposite direction be given by the inverse
matrix.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport

variable {ι κ τ G V B K : Type}

/-- Transport discrepancy as in §7.1 (entry-wise form). `x j` and `y i` are packet
sections on input mask `j` and output mask `i`, respectively. -/
def discrepancy [Ring K] (x y : ι → Matrix V B K) (R : Matrix ι ι K) :
    Matrix (ι × V) (ι × B) K :=
  Matrix.of fun (i, v) (j, b) => R i j * (x j v b - y i v b)

/-- Reduction of an integer matrix modulo `p`. -/
def red (p : ℕ) (R : Matrix ι κ ℤ) : Matrix ι κ (ZMod p) :=
  R.map (Int.castRingHom (ZMod p))

/-- Log-scale bound on archimedean absolute row sums. -/
def RowCost [Fintype κ] (R : Matrix ι κ ℤ) (h : ℝ) : Prop :=
  ∀ i, ∑ j, |(R i j : ℝ)| ≤ Real.exp h

/-- Equal-sized fibers over all elements of the codomain. -/
def EvenFibers (f : κ → ι) : Prop :=
  ∀ a b, Nat.card {j // f j = a} = Nat.card {j // f j = b}

end OAI.NumberTheory.ABC.Transport
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Cost_Data
attribute [-instance] _root_.OAI.NumberTheory.ABC.Seed.instNeZeroNatS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Endpoint of transport, starting point of the price argument

Variant of the statement in `assembly:data`, `assembly:impossible`
of *Witt jets, the abc conjecture, and uniform heights on marked curves*.
Here:

* parameters are specialized to master-scale choices;
* arbitrary number fields are allowed (in universe 0 to match the price
  library; this suffices for abc);
* transport matrices are integral and we bound their archimedean
  entries in each channel;
* at arbitrarily large primes we require residue data, including a
  reduction homomorphism to the prime field (no unramified hypothesis);
* the robust decoder is expressed and used in a matrix identity form;
* split error ranks are expressed using vertical concatenation for the
  common-kernel requirement;
* needed probe rank is derived, not hypothesized;
* the initial-height condition (put here on every height, harmless since
  heights are increasing) uses a denominator also including log probe
  column dimension (bounded by log probe row dimension under full column rank).

The obstruction is stated separately as the proposition `NoTransport`.
It is this variant we use on the route to abc; we aren't claiming
to have derived `assembly:impossible` in full generality from it.

The effective argument uses arbitrary label types and pulls the data back
along maps of labels. `LooseProbeData.Wins` imposes separation and saving
at a given label. `NoTransport` requires these at every label of `Fin σ.N`.
-/

section

namespace OAI.NumberTheory.ABC.Cost

open NumberField Filter
open Fintype (card)
open Real (exp log)

/-- Fixed characteristic-zero data. -/
structure Data (K : Type) [Field K] [NumberField K]
    (σ : Scale) (Label : Type := Fin σ.N) extends LooseProbeData K σ Label where
  /-- Transport coordinates, row or column. -/
  D : Type
  /-- Input masks. -/
  Minus : Type
  /-- Output masks. -/
  Plus : Type
  [finD : Fintype D]
  [decD : DecidableEq D]
  [inhD : Nonempty D]
  [finMinus : Fintype Minus]
  [decMinus : DecidableEq Minus]
  [inhMinus : Nonempty Minus]
  [finPlus : Fintype Plus]
  [decPlus : DecidableEq Plus]
  [inhPlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  even_minus : Transport.EvenFibers minus
  even_plus : Transport.EvenFibers plus
  size_minus : log (card Minus) ≤ σ.B
  size_plus : log (card Plus) ≤ σ.cmask * σ.B
  /-- Transport on one channel at one label. -/
  R : Label → Fin σ.n → Matrix D D ℤ
  det_ne (i j) : (R i j).det ≠ 0
  small (i j y x) : |(R i j y x : ℝ)| ≤ exp (σ.zeta * h i / (4 * σ.n))

namespace Data

attribute [instance] finD decD inhD finMinus decMinus inhMinus finPlus decPlus inhPlus

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

/-- Residue evidence at a single prime. -/
structure Residue (d : Data K σ) (p : ℕ) [Fact p.Prime] where
  red : 𝓞 K →+* ZMod p
  /-- Ambient space coordinates. -/
  V : Type
  /-- Packet coordinates. -/
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  aspect : log (card V) ≤ σ.S ^ 5 + log (card B)
  π : Matrix B V (ZMod p)
  Fminus : d.Minus → Matrix V B (ZMod p)
  Fplus : Fin σ.N → Fin σ.n → d.Plus → Matrix V B (ZMod p)
  proj_minus (a) : π * Fminus a = 1
  proj_plus (i j b) : π * Fplus i j b = 1
  split : HasSplit σ.lam σ.kappa σ.B (fun i j =>
    Transport.discrepancy (Fminus ∘ d.minus) (Fplus i j ∘ d.plus)
      (Transport.red p (d.R i j)))
  decode : Decoder.HasDecode σ.beta (fun i a => (d.probe i a).map red) d.first π Fplus

attribute [instance] Residue.finV Residue.finB Residue.decV Residue.decB Residue.inhV Residue.inhB

variable (d : Data K σ)

/-- Residue evidence at arbitrarily large primes with polynomial growth. -/
def Decodable : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : d.Residue p), card r.V ≤ p ^ e

/-- Heights sufficiently large relative to dimensions. -/
def Tall (h₀ : ℝ) : Prop :=
  ∀ i, h₀ * (1 + log (card d.Row) + log (card d.Col) + log (card d.D)) ≤ d.h i

end Data

end OAI.NumberTheory.ABC.Cost
end
end

section
-- module Solutions.OAIQ843VT.Unitriangular_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Unitriangular matrices

An upper unitriangular matrix is determined by its entries strictly above the diagonal.
We construct the group law by decomposing a matrix into a leading principal block and
the last column. We also describe change of scalars, dilation and block sums.
-/

section

noncomputable section

namespace OAI.LinearAlgebra

/-- Upper unitriangular matrices. -/
structure Unitriangular (n : ℕ) (R : Type*) [CommRing R] where
  toMatrix : Matrix (Fin n) (Fin n) R
  diag_one : ∀ i, toMatrix i i = 1
  below_diag_zero : ∀ {i j}, j < i → toMatrix i j = 0

namespace Unitriangular

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {m n k : ℕ}

instance instCoeFunForallFinForall : CoeFun (Unitriangular n R) (fun _ => Fin n → Fin n → R) := ⟨toMatrix⟩

attribute [simp] diag_one

theorem toMatrix_injective : Function.Injective (toMatrix : Unitriangular n R → _) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl
  rfl

@[ext] theorem ext {x y : Unitriangular n R} (h : ∀ i j, x i j = y i j) : x = y :=
  toMatrix_injective (Matrix.ext h)

theorem ext_lt {x y : Unitriangular n R} (h : ∀ i j, i < j → x i j = y i j) : x = y := by
  ext i j
  rcases lt_trichotomy i j with h' | h' | h'
  · exact h i j h'
  · rw [h', diag_one, diag_one]
  · rw [x.below_diag_zero h', y.below_diag_zero h']

/-- Strictly upper triangular indices. -/
abbrev UpperIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

/-- Build from upper entries. -/
def ofUpper (f : UpperIndex n → R) : Unitriangular n R where
  toMatrix := Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else if i = j then 1 else 0
  diag_one i := by simp
  below_diag_zero h := by simp [h.not_gt, h.ne']

end Unitriangular

end OAI.LinearAlgebra
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Decoder_GroupDefs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates on the unitriangular group

The unitriangular group `G` and special elements `simple`, `central`
of Section 6, in terms of `OAI.LinearAlgebra.Unitriangular`.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.LinearAlgebra

variable {s : ℕ} {R : Type*} [CommRing R]

/-- Upper triangular position, or positive root. -/
@[ext] structure Root (s : ℕ) where
  i : Fin (s+1)
  j : Fin (s+1)
  lt : i < j
  deriving DecidableEq

/-- First superdiagonal (simple root). -/
def Root.simple (i : Fin s) : Root s :=
  ⟨i.castSucc, i.succ, Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)⟩

/-- Top right corner (highest root). -/
def Root.top (s : ℕ) [NeZero s] : Root s :=
  ⟨0, Fin.last _, Fin.mk_lt_mk.mpr (NeZero.pos _)⟩

/-- Superdiagonal number (height of the root). -/
def Root.step (r : Root s) : ℕ := r.j.val - r.i.val

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Decoder_Packet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Families of packets

The abstract projection/section data used by the decoding and transport
arguments (manuscript §§6–8). Concrete packets arise as low-order jets
at points of a unipotent homogeneous space.
-/

section

namespace OAI.NumberTheory.ABC.Decoder

/-- A family of packets in a common ambient space with common projection.
We use matrices throughout: spaces `V`, `B` here are coordinate index sets. -/
structure Packet (G : Type) (p : ℕ) [Fact p.Prime] where
  V : Type
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  π : Matrix B V (ZMod p)
  F : G → Matrix V B (ZMod p)
  left_inv (g : G) : π * F g = 1

attribute [instance]
  Packet.finV Packet.finB Packet.inhV Packet.inhB Packet.decV Packet.decB

/-- One family of packets per prime. -/
abbrev PacketSys (G : Type) := ∀ (p : ℕ) [Fact p.Prime], Packet G p

end OAI.NumberTheory.ABC.Decoder
end
end

section
-- module Solutions.OAIQ843VT.ABC_Transport_BoxSpec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of expansion (§7): interface

`Box s L` indexes the masks for a given length s and scale L. We vary
slightly from the paper by taking coordinate side intervals
`[0, exp(wL))`, instead of `[-exp(wL),exp(wL)]`, where `w` is distance from
the diagonal. Box cardinality and boundary estimates work equally well.

`BoxTheorems` packages all facts used later about these boxes. In
particular `exists_word` builds words of elementary moves for any mask
in the larger box. The matching guarantee on word prefixes supplies
the vertical arrows in the figure in “Expansion by elementary moves.”
The matches `match_mul` and `match_central` are used at the end of one
step of expansion and at the central translation of §8 respectively.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport

open Decoder Real

/-- Width of the interval of entries at a given root. -/
def boxWidth (L : ℝ) {s : ℕ} (r : Root s) : ℕ :=
  ⌈exp (r.step * L)⌉₊

/-- Masks in a box of logarithmic scale `L`. -/
structure Box (s : ℕ) (L : ℝ) where
  coord : (r : Root s) → Fin (boxWidth L r)

end OAI.NumberTheory.ABC.Transport
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Transport_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport interfaces

Definitions for Section 7 of "Witt jets, the abc conjecture, and uniform heights
on marked curves". A `Trip` asserts existence of an integer transport matrix from
one list of masks to another, valid simultaneously at all sufficiently large primes,
with bounds on log row sums and on leakage (= relative rank of the discrepancy). We
ask for the latter bound also after any simultaneous left translation: this stronger
invariant will let us bypass equivariance considerations in reversing box expansions.

A `Ride` is a bidirectional `Trip`, between two specific lists. A `Shuttle` is flexible
as to the indexing of the lists: one can realize given empirical laws on any common
index set of cardinality divisible by a given number.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport

open Decoder OAI.NumberTheory.Transcendence.MatrixApprox Filter

variable {G ι κ : Type} [Mul G] [Fintype ι] [Fintype κ]

/-- Transport estimates at a single prime (relative-rank bound). -/
def Leaks {p : ℕ} [Fact p.Prime] (P : Packet G p) (x y : ι → G)
    (R : Matrix ι ι ℤ) (ℓ : ℝ) : Prop :=
  LowRank (ℓ * Fintype.card ι * Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) (red p R))

/-- Transport estimates between fixed lists. -/
structure Good (P : PacketSys G) (x y : ι → G)
    (R : Matrix ι ι ℤ) (h ℓ : ℝ) : Prop where
  det_ne [DecidableEq ι] : R.det ≠ 0
  row : RowCost R h
  leaks : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : G), Leaks (P p) (g * x ·) (g * y ·) R ℓ

end OAI.NumberTheory.ABC.Transport
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Transport_Matrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Discrepancy and cost identities

Elementary identities used in composing transports (Section 7.1).
-/

section

namespace OAI.NumberTheory.ABC.Transport

open Matrix
open scoped Kronecker

variable {ι κ τ V B K : Type}

namespace RowCost

variable [Fintype κ] {R : Matrix ι κ ℤ} {h k : ℝ}

theorem mono (hR : RowCost R h) (hh : h ≤ k) : RowCost R k :=
  fun i => (hR i).trans (Real.exp_le_exp.mpr hh)

theorem entry_le (hR : RowCost R h) (i : ι) (j : κ) :
    |(R i j : ℝ)| ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => abs_nonneg (R i x : ℝ)) (Finset.mem_univ j)).trans (hR i)

theorem mul [Fintype τ] {S : Matrix κ τ ℤ}
    (hR : RowCost R h) (hS : RowCost S k) : RowCost (R * S) (h + k) := by
  intro i
  calc
    _ ≤ ∑ t, ∑ j, |(R i j : ℝ)| * |(S j t : ℝ)| := by
      simp only [mul_apply, Int.cast_sum, Int.cast_mul, ← abs_mul]
      exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(R i j : ℝ)| * Real.exp k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hS j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hR i) (Real.exp_pos _).le

end RowCost

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ843VT.ABC_Witt_Weight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Support conditions and real-weighted polynomials

In particular `Deg` gives a weighted degree bound and `High` a condition
of vanishing through some weight. All predicates below are definitionally
membership in `MvPolynomial.restrictSupport` for the corresponding set.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R : Type*} [CommSemiring R]

/-- Predicate holds on every monomial in the support. -/
def OnSupp (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) : Prop :=
  ∀ m ∈ f.support, P m

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ843VT.GeneralLinear_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal, permutation and inverse-transpose matrices -/

section
noncomputable section
open Matrix

namespace OAI.LinearAlgebra.GeneralLinear

abbrev Mat (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R
abbrev Gn (n : ℕ) (R : Type) [CommRing R] := GL (Fin n) R

namespace Gn

variable {m n : ℕ} {R S : Type} [CommRing R] [CommRing S]

-- Wrappers. `Gn.map` sometimes needs explicit (n:=n).
abbrev map (f : R →+* S) : Gn n R →* Gn n S := GeneralLinearGroup.map f

def perm (R : Type) [CommRing R] : Equiv.Perm (Fin n) →* Gn n R :=
  Matrix.permMatrixHom.toHomUnits

def diag : (Fin n → Rˣ) →* Gn n R := MonoidHom.toHomUnits {
  toFun a := diagonal fun i => (a i).val
  map_one' := diagonal_one
  map_mul' _ _ := (diagonal_mul_diagonal _ _).symm
}
@[simp] lemma val_diag (a : Fin n → Rˣ) :
    (diag a).val = diagonal (fun i => (a i).val) := rfl

def tinv : Gn n R ≃* Gn n R :=
  let t (g : Gn n R) : Gn n R := {
    val := g.invᵀ
    inv := g.valᵀ
    val_inv := by rw [← transpose_mul, g.val_inv, transpose_one]
    inv_val := by rw [← transpose_mul, g.inv_val, transpose_one]
  }
  { toFun := t, invFun := t
    left_inv := fun _ => rfl, right_inv := fun _ => rfl
    map_mul' := fun g h => Units.ext <| transpose_mul h.inv g.inv }

@[simp] lemma val_tinv (g : Gn n R) : (tinv g).val = (g⁻¹).valᵀ := rfl
@[simp] lemma tinv_symm : tinv.symm = (tinv : Gn n R ≃* Gn n R) := rfl
@[simp] lemma tinv_tinv (g : Gn n R) : tinv (tinv g) = g := rfl

end Gn
end OAI.LinearAlgebra.GeneralLinear
end
end
end

section
-- module Solutions.OAIQ843VT.GeneralLinear_Unitriangular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unipotent subgroups from root patterns (strict partial orders) -/

section
noncomputable section

open Matrix

namespace OAI.LinearAlgebra.GeneralLinear

@[ext] structure Pattern (n : ℕ) where
  lt : Fin n → Fin n → Prop
  irrefl (i) : ¬lt i i
  trans {i j k} : lt i j → lt j k → lt i k

namespace Pattern

variable {m n : ℕ} (r : Pattern n)

lemma ne {i j} (h : r.lt i j) : i ≠ j := by rintro rfl; exact r.irrefl _ h

def ofLT {ι : Type*} [Preorder ι] (f : Fin n → ι) : Pattern n where
  lt i j := f i < f j
  irrefl _ := lt_irrefl _
  trans := lt_trans

@[simp] lemma ofLT_lt {ι : Type*} [Preorder ι] (f : Fin n → ι) (i j) :
    (ofLT f).lt i j ↔ f i < f j := .rfl

def full (n : ℕ) : Pattern n := ofLT id

@[simp] lemma full_lt (i j) : (full n).lt i j ↔ i < j := .rfl

def op : Pattern n where
  lt i j := r.lt j i
  irrefl := r.irrefl
  trans h h' := r.trans h' h

@[simp] lemma op_lt (i j) : r.op.lt i j ↔ r.lt j i := .rfl
@[simp] lemma op_op : r.op.op = r := rfl

def rank (i) := ({j | r.lt j i} : Set (Fin n)).ncard

lemma rank_lt {i j} (h : r.lt i j) : r.rank i < r.rank j :=
  Set.ncard_lt_ncard ⟨fun _ h' => r.trans h' h, fun e => r.irrefl _ (e h)⟩

lemma wellFounded : WellFounded r.lt :=
  Subrelation.wf (fun {_ _} => r.rank_lt) (measure r.rank).wf

open Classical in
def between (i j : Fin n) : Finset (Fin n) := Finset.univ.filter fun k => r.lt i k ∧ r.lt k j

@[simp] lemma mem_between (i j k) : k ∈ r.between i j ↔ r.lt i k ∧ r.lt k j := by simp [between]

lemma between_empty {i j} (h : ¬r.lt i j) : r.between i j = ∅ := by
  ext k; simp; exact fun x y => h (r.trans x y)

variable {R : Type} [CommRing R]

def Fits (A : Mat n n R) : Prop :=
  ∀ ⦃i j⦄, ¬r.lt i j → A i j = (1 : Mat n n R) i j

lemma fits_one : r.Fits (1 : Mat n n R) := fun _ _ _ => rfl

namespace Fits

variable {r} {A B : Mat n n R}

lemma prod_aux (ha : r.Fits A) (i j)
    (hb : ∀ k, r.lt i k → ¬r.lt k j → B k j = (1 : Mat n n R) k j) :
    (A * B) i j =
    A i j + B i j - (1 : Mat n n R) i j + ∑ k ∈ r.between i j, A i k * B k j := by
  have : A * B = A + B - 1 + (A - 1) * (B - 1) := by
    rw [sub_mul, one_mul, mul_sub, mul_one]; abel
  rw [this, Matrix.add_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  classical
  rw [between, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply]
  split
  next h => simp [r.ne h.1, r.ne h.2]
  next h =>
    by_cases l : r.lt i k
    · rw [hb k l (fun l' => h ⟨l, l'⟩), sub_self, mul_zero]
    · rw [ha l, sub_self, zero_mul]

lemma mul (ha : r.Fits A) (hb : r.Fits B) : r.Fits (A * B) := by
  intro i j h
  rw [ha.prod_aux i j (fun _ _ l => hb l), ha h, hb h, r.between_empty h]; simp

lemma of_mul (ha : r.Fits A) (hab : r.Fits (A * B)) : r.Fits B := by
  intro i j
  induction i using r.op.wellFounded.induction with
  | h i ih =>
    intro hij
    have t := ha.prod_aux (B := B) i j ih
    rw [hab hij, ha hij, r.between_empty hij] at t
    simpa using t.symm

end Fits

def grp (R : Type) [CommRing R] : Subgroup (Gn n R) where
  carrier := {g | r.Fits g.val}
  one_mem' := r.fits_one
  mul_mem' := Fits.mul
  inv_mem' {g} h := Fits.of_mul h (by rw [Units.mul_inv]; exact r.fits_one)

end Pattern

namespace Gn
variable {m n : ℕ} {R : Type} [CommRing R]

abbrev N (n : ℕ) (R : Type) [CommRing R] := (Pattern.full n).grp R

end Gn
end OAI.LinearAlgebra.GeneralLinear
end
end
end

section
-- module Solutions.OAIQ843VT.GeneralLinear_Bruhat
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

/-- Shear clearing a column or row (after transpose). -/
def op (i : Fin m) (z : Fin m → F) : Mat m m F :=
  of fun r c => if c = i ∧ r ≠ i then z r else 0

lemma op_apply (i : Fin m) (z : Fin m → F) (r c : Fin m) :
    op i z r c = if c = i ∧ r ≠ i then z r else 0 := rfl

lemma op_mul (i : Fin m) (z : Fin m → F) (A : Mat m n F) (r c) :
    (op i z * A) r c = if r = i then 0 else z r * A i c := by
  by_cases h : r = i <;> simp [Matrix.mul_apply, op_apply, h]

lemma op_sq (i : Fin m) (z : Fin m → F) : op i z * op i z = 0 := by
  ext; simp [op_mul, op_apply]

def left (A : Mat m n F) (i : Fin m) (j : Fin n) : Gn m F :=
  let x := op i (fun r => A r j / A i j)
  ⟨1 - x, 1 + x, by simp [mul_add, sub_mul, x, op_sq], by simp [mul_sub, add_mul, x, op_sq]⟩

def right (A : Mat m n F) (i : Fin m) (j : Fin n) : Gn n F :=
  Gn.tinv ((left Aᵀ j i)⁻¹)

def clearPivot (A : Mat m n F) (i : Fin m) (j : Fin n) : Mat m n F :=
  (left A i j).val * A * (right A i j).val

structure Isolated (A : Mat m n F) (i : Fin m) (j : Fin n) : Prop where
  ne : A i j ≠ 0
  row : ∀ ⦃c⦄, c ≠ j → A i c = 0
  col : ∀ ⦃r⦄, r ≠ i → A r j = 0

structure Bad (A : Mat m n F) (i : Fin m) (j : Fin n) : Prop where
  ne : A i j ≠ 0
  not_iso : ¬ Isolated A i j

variable {A : Mat m n F} {i r : Fin m} {j c : Fin n}

def Reduced (A : Mat m n F) : Prop := ∀ ⦃i j⦄, A i j ≠ 0 → Isolated A i j

def Pivotable (H : Subgroup (Gn m F)) (K : Subgroup (Gn n F)) : Prop :=
  ∀ A : Mat m n F, (∃ i j, Bad A i j) →
    ∃ i j, Bad A i j ∧ left A i j ∈ H ∧ right A i j ∈ K

end OAI.LinearAlgebra.GeneralLinear.Elimination
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_CDGA_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weak graded-commutative (differential) rings

`GA` bundles a ring of "total" elements together with homogeneous
subgroups indexed by ℤ. We have strict graded commutativity (odd
elements square to zero). The grading is weak in that those subgroups
need neither span the ring nor be independent. This allows e.g. products,
germs and quotients without finiteness hypotheses. In particular, when
making cochain complexes we must take the actual indicated homogeneous
pieces, not the larger total ring! Calculations (e.g., building maps) can
stay mostly in the total ring, avoiding degree casts.

`CDGA` adds a differential of degree +1 on this same total ring.

Maps `GA.Hom`, `CDGA.Hom` work across universes. Write `φ.f` for the ring
map. `GA.deg0` is a central subring; write `φ.f0` for its induced map.

`A.Piece i` is the homogeneous piece (a typed wrapper with value `x.val`
and proof `x.property` of membership in `A.deg i`; reduces typeclass and
proof-term costs compared to the plain subtype). `A.deg0` means `A.Piece 0`.
`A.incl i` and `A.incl0` are bundled inclusions. `A.pieceEquiv` identifies
the wrapper with the usual mathlib submodule.

Implementation tip: for a concrete construction `def foo : GA` (or CDGA)
where users need to interchange `foo.carrier` with a concrete type, consider
`@[implicit_reducible] def` (as on `CDGA.only` below) for better interop.
This lets `rw` and typeclass resolution unfold it at implicit args/unification,
without the `simp` discrimination issues and performance risk of `abbrev`
(which can let `simp` reduce away just some occurrences of projections).
Prefer one form (concrete type vs GA carrier) consistently in a proof where
possible; e.g. extra instances indexed on the concrete type may not synthesize
on the carrier.

The separate file using `Cx` gives the actual complex of abelian groups.
-/

section

universe u

namespace OAI.NumberTheory.Transcendence

/-- A ring with designated homogeneous subgroups, strictly graded-commutative.
Not required to equal the direct sum! -/
structure GA where
  /-- The total ring. -/
  carrier : Type u
  [instRing : Ring carrier]
  /-- Elements of each degree. -/
  deg : ℤ → AddSubgroup carrier
  /-- Parity involution. -/
  sign : carrier →+* carrier
  sign_sign (x) : sign (sign x) = x
  one_mem : 1 ∈ deg 0
  mul_mem {i j x y} : x ∈ deg i → y ∈ deg j → x * y ∈ deg (i + j)
  sign_even {i x} : Even i → x ∈ deg i → sign x = x
  sign_odd {i x} : Odd i → x ∈ deg i → sign x = -x
  comm_even {i x} : Even i → x ∈ deg i → ∀ y, x * y = y * x
  comm_odd {i x} : Odd i → x ∈ deg i → ∀ y, x * y = sign y * x
  mul_self_odd {i x} : Odd i → x ∈ deg i → x * x = 0

namespace GA

attribute [instance] instRing
instance instCoeSortType : CoeSort GA (Type _) := ⟨carrier⟩

/-- A map preserving degrees and signs. -/
structure Hom (A B : GA) where
  f : A →+* B
  map_mem {i x} : x ∈ A.deg i → f x ∈ B.deg i
  map_sign (x : A) : f (A.sign x) = B.sign (f x)

attribute [simp] sign_sign one_mem Hom.map_sign

section
variable (A : GA) {i j : ℤ} {x y : A}

lemma sign_mem (h : x ∈ A.deg i) : A.sign x ∈ A.deg i := by
  rcases Int.even_or_odd i with hi | hi
  · rw [A.sign_even hi h]
    exact h
  · rw [A.sign_odd hi h]
    exact neg_mem h

@[simp] lemma sign_mem_iff : A.sign x ∈ A.deg i ↔ x ∈ A.deg i :=
  ⟨fun h => A.sign_sign x ▸ A.sign_mem h, A.sign_mem⟩

lemma sign_piece (h : x ∈ A.deg i) : A.sign x = if Odd i then -x else x := by
  split
  · exact A.sign_odd ‹_› h
  · exact A.sign_even (Int.not_odd_iff_even.mp ‹_›) h

lemma sign_deg_zero (h : x ∈ A.deg 0) : A.sign x = x :=
  A.sign_even Even.zero h

lemma sign_deg_one (h : x ∈ A.deg 1) : A.sign x = -x :=
  A.sign_odd odd_one h

lemma comm_deg_zero (h : x ∈ A.deg 0) (y : A) : x * y = y * x :=
  A.comm_even Even.zero h y

lemma comm_deg_one (h : x ∈ A.deg 1) (y : A) : x * y = A.sign y * x :=
  A.comm_odd odd_one h y

lemma mul_mem_of_add_eq {k} (e : i + j = k) (h : x ∈ A.deg i) (h' : y ∈ A.deg j) :
    x * y ∈ A.deg k :=
  e ▸ A.mul_mem h h'

/-- The commutative subring of degree zero elements. -/
def deg0Subring : Subring A where
  __ := A.deg 0
  one_mem' := A.one_mem
  mul_mem' := A.mul_mem

/-- Typed elements of a given degree. Isomorphic to the subtype
`↥(A.deg i)`; use this wrapper for better instance synthesis. -/
structure Piece (i : ℤ) where
  val : A
  property : val ∈ A.deg i

/-- The commutative ring of elements of degree zero. -/
abbrev deg0 := A.Piece 0

instance instCoeOutPieceCarrier : CoeOut (A.Piece i) A := ⟨Piece.val⟩
attribute [coe] Piece.val
attribute [simp] Piece.property

namespace Piece

variable {A}

@[ext] lemma ext {x y : A.Piece i} (h : (x : A) = y) : x = y := by
  cases x; cases y; cases h; rfl

lemma val_injective : Function.Injective (val : A.Piece i → _) :=
  fun _ _ => ext

@[simp, norm_cast] lemma val_inj {x y : A.Piece i} : (x : A) = y ↔ x = y :=
  val_injective.eq_iff

instance instZero : Zero (A.Piece i) := ⟨⟨0, zero_mem _⟩⟩
instance instAdd : Add (A.Piece i) := ⟨fun x y => ⟨_, add_mem x.property y.property⟩⟩
instance instNeg : Neg (A.Piece i) := ⟨fun x => ⟨_, neg_mem x.property⟩⟩
instance instSub : Sub (A.Piece i) := ⟨fun x y => ⟨_, sub_mem x.property y.property⟩⟩
instance instSMulNat : SMul ℕ (A.Piece i) := ⟨fun n x => ⟨_, nsmul_mem x.property n⟩⟩
instance instSMulInt : SMul ℤ (A.Piece i) := ⟨fun n x => ⟨_, zsmul_mem x.property n⟩⟩

instance instAddCommGroup : AddCommGroup (A.Piece i) :=
  val_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instOneDeg0 : One A.deg0 := ⟨⟨_, A.one_mem⟩⟩
instance instMulDeg0 : Mul A.deg0 := ⟨fun x y => ⟨_, A.mul_mem x.property y.property⟩⟩
instance instPowDeg0Nat : Pow A.deg0 ℕ := ⟨fun x n => ⟨_, A.deg0Subring.pow_mem x.property n⟩⟩
instance instNatCastDeg0 : NatCast A.deg0 := ⟨fun n => ⟨_, natCast_mem A.deg0Subring n⟩⟩
instance instIntCastDeg0 : IntCast A.deg0 := ⟨fun n => ⟨_, intCast_mem A.deg0Subring n⟩⟩

instance instCommRingDeg0 : CommRing A.deg0 where
  toRing := val_injective.ring _ rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
  mul_comm x y := ext (A.comm_deg_zero x.property y)

@[simp, norm_cast] lemma val_zero : ((0 : A.Piece i) : A) = 0 := rfl

@[simp, norm_cast] lemma val_add (x y : A.Piece i) :
    val (x + y) = (x : A) + y := rfl

@[simp, norm_cast] lemma val_sub (x y : A.Piece i) :
    val (x - y) = (x : A) - y := rfl

@[simp, norm_cast] lemma val_neg (x : A.Piece i) : val (-x) = -(x : A) := rfl

@[simp, norm_cast] lemma val_nsmul (n : ℕ) (x : A.Piece i) : val (n • x) = n • (x : A) := rfl

@[simp, norm_cast] lemma val_zsmul (n : ℤ) (x : A.Piece i) : val (n • x) = n • (x : A) := rfl

@[simp, norm_cast] lemma val_one : ((1 : A.deg0) : A) = 1 := rfl

@[simp, norm_cast] lemma val_mul (x y : A.deg0) : val (x * y) = (x : A) * y := rfl

@[simp, norm_cast] lemma val_pow (x : A.deg0) (n : ℕ) : val (x ^ n) = (x : A) ^ n := rfl

@[simp, norm_cast] lemma val_natCast (n : ℕ) : ((n : A.deg0) : A) = n := rfl

@[simp, norm_cast] lemma val_intCast (n : ℤ) : ((n : A.deg0) : A) = n := rfl

@[simp, norm_cast] lemma val_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : A.deg0) : A) = ofNat(n) := rfl

@[simp] lemma val_eq_zero {x : A.Piece i} : (x : A) = 0 ↔ x = 0 :=
  (val_inj (y := 0))

@[simp] lemma mk_val (x : A.Piece i) (h : (x : A) ∈ A.deg i) :
    (⟨x, h⟩ : A.Piece i) = x := rfl

end Piece

@[simp] lemma sign_deg0 (x : A.deg0) : A.sign x = x :=
  A.sign_deg_zero x.property

lemma comm_deg0 (x : A.deg0) (y : A) : x * y = y * x :=
  A.comm_deg_zero x.property y

/-- Inclusion of a piece. -/
def incl (i : ℤ) : A.Piece i →+ A where
  toFun := Piece.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Inclusion of the degree-zero piece. -/
def incl0 : A.deg0 →+* A where
  __ := A.incl 0
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma incl_apply (i : ℤ) (x : A.Piece i) : A.incl i x = x := rfl

@[simp] lemma incl0_apply (x : A.deg0) : A.incl0 x = x := rfl

@[simp] lemma Piece.val_sum {ι} (s : Finset ι) (f : ι → A.Piece i) :
    ((∑ k ∈ s, f k : A.Piece i) : A) = ∑ k ∈ s, (f k : A) :=
  map_sum (A.incl i) f s

-- Do not index the instance search by the carrier projection, which
-- can reduce away for concrete constructions. deg0 already controls it.
instance instAlgebraDeg0Carrier : Algebra A.deg0 (no_index A.carrier) :=
  A.incl0.toAlgebra' A.comm_deg0

@[simp] lemma algebraMap_deg0 : algebraMap A.deg0 A = A.incl0 := rfl

lemma deg0_smul (r : A.deg0) (x : A) : r • x = (r : A) * x := rfl

lemma deg0_smul_mem (r : A.deg0) (h : x ∈ A.deg i) : r • x ∈ A.deg i :=
  A.mul_mem_of_add_eq (zero_add i) r.property h

/-- Homogeneous component as submodule over degree zero. -/
def degSubmodule (i : ℤ) : Submodule A.deg0 A where
  __ := A.deg i
  smul_mem' r := A.deg0_smul_mem r

instance instSMulDeg0Piece : SMul A.deg0 (A.Piece i) :=
  ⟨fun r x => ⟨_, A.deg0_smul_mem r x.property⟩⟩

instance instModuleDeg0Piece : Module A.deg0 (A.Piece i) :=
  Function.Injective.module _ (A.incl i) Piece.val_injective (fun _ _ => rfl)

@[simp, norm_cast] lemma Piece.val_smul (r : A.deg0) (x : A.Piece i) :
    Piece.val (r • x) = r • (x : A) := rfl

def inclLinear (i : ℤ) : A.Piece i →ₗ[A.deg0] A where
  __ := A.incl i
  map_smul' _ _ := rfl

@[simp] lemma inclLinear_apply (x : A.Piece i) : A.inclLinear i x = x := rfl

/-- A piece is exactly the subtype of elements of this degree. -/
def pieceEquiv (i : ℤ) : A.Piece i ≃ₗ[A.deg0] A.degSubmodule i where
  toFun x := ⟨x, x.property⟩
  invFun x := ⟨x, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma coe_pieceEquiv (x : A.Piece i) : (A.pieceEquiv i x : A) = x := rfl

@[simp] lemma coe_pieceEquiv_symm (x : A.degSubmodule i) :
    ((A.pieceEquiv i).symm x : A) = x := rfl

def deg0Equiv : A.deg0 ≃+* A.deg0Subring where
  toFun x := ⟨x, x.property⟩
  invFun x := ⟨x, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma coe_deg0Equiv (x : A.deg0) : (A.deg0Equiv x : A) = x := rfl

@[simp] lemma coe_deg0Equiv_symm (x : A.deg0Subring) :
    (A.deg0Equiv.symm x : A) = x := rfl

/-- Factor an additive map through a degree piece. -/
def toPiece {G : Type*} [AddZeroClass G] (i : ℤ) (f : G →+ A)
    (h : ∀ z, f z ∈ A.deg i) : G →+ A.Piece i where
  toFun z := ⟨f z, h z⟩
  map_zero' := Piece.ext (map_zero f)
  map_add' x y := Piece.ext (map_add f x y)

@[simp] lemma coe_toPiece {G : Type*} [AddZeroClass G] (i : ℤ) (f : G →+ A)
    (h : ∀ z, f z ∈ A.deg i) (z : G) :
    (A.toPiece i f h z : A) = f z := rfl

/-- Factor a ring map through degree zero. -/
def toDeg0 {R : Type*} [NonAssocSemiring R] (f : R →+* A)
    (h : ∀ z, f z ∈ A.deg 0) : R →+* A.deg0 where
  __ := A.toPiece 0 f.toAddMonoidHom h
  map_one' := Piece.ext (map_one f)
  map_mul' x y := Piece.ext (map_mul f x y)

@[simp] lemma coe_toDeg0 {R : Type*} [NonAssocSemiring R] (f : R →+* A)
    (h : ∀ z, f z ∈ A.deg 0) (z : R) : (A.toDeg0 f h z : A) = f z := rfl

/-- A ring concentrating GA elements in nonnegative degrees, as regards
the designated homogeneous pieces. -/
def Nonneg : Prop := ∀ i : ℤ, i < 0 → A.deg i = ⊥

end

namespace Hom

variable {A B C D : GA}

lemma f_injective : Function.Injective (f : Hom A B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {φ ψ : Hom A B} (h : ∀ x, φ.f x = ψ.f x) : φ = ψ :=
  f_injective (RingHom.ext h)

/-- Restriction to degree zero. -/
def f0 (φ : Hom A B) : A.deg0 →+* B.deg0 :=
  B.toDeg0 (φ.f.comp A.incl0) (fun x => φ.map_mem x.property)

@[simp] lemma coe_f0 (φ : Hom A B) (x : A.deg0) : (φ.f0 x : B) = φ.f x := rfl

lemma map_smul (φ : Hom A B) (r : A.deg0) (x : A) :
    φ.f (r • x) = φ.f0 r • φ.f x := map_mul φ.f (r : A) x

/-- Restriction to each degree. -/
def component (φ : Hom A B) (i : ℤ) : A.Piece i →+ B.Piece i :=
  B.toPiece i (φ.f.toAddMonoidHom.comp (A.incl i))
    (fun x => φ.map_mem x.property)

@[simp] lemma coe_component (φ : Hom A B) (i : ℤ) (x : A.Piece i) :
    (φ.component i x : B) = φ.f x := rfl

lemma component_smul (φ : Hom A B) (i : ℤ) (r : A.deg0) (x : A.Piece i) :
    φ.component i (r • x) = φ.f0 r • φ.component i x := GA.Piece.ext (φ.map_smul r x)

def id (A : GA) : Hom A A where
  f := .id _
  map_mem h := h
  map_sign _ := rfl

def comp (ψ : Hom B C) (φ : Hom A B) : Hom A C where
  f := ψ.f.comp φ.f
  map_mem h := ψ.map_mem (φ.map_mem h)
  map_sign _ := by simp

@[simp] lemma id_f : (id A).f = .id _ := rfl
@[simp] lemma id_f0 : (id A).f0 = .id _ := rfl
@[simp] lemma id_component (i : ℤ) : (id A).component i = .id _ := rfl

@[simp] lemma comp_f (ψ : Hom B C) (φ : Hom A B) :
    (ψ.comp φ).f = ψ.f.comp φ.f := rfl

@[simp] lemma comp_f0 (ψ : Hom B C) (φ : Hom A B) :
    (ψ.comp φ).f0 = ψ.f0.comp φ.f0 := rfl

@[simp] lemma comp_component (ψ : Hom B C) (φ : Hom A B) (i : ℤ) :
    (ψ.comp φ).component i = (ψ.component i).comp (φ.component i) := rfl

@[simp] lemma id_comp (φ : Hom A B) : (id B).comp φ = φ := rfl

@[simp] lemma comp_id (φ : Hom A B) : φ.comp (id A) = φ := rfl

end Hom

/-- The derivation rules for an additive map d expected to define
a differential, before checking d² = 0. -/
structure IsD (A : GA) (d : A →+ A) : Prop where
  d_mem {i x} : x ∈ A.deg i → d x ∈ A.deg (i + 1)
  d_mul (x y : A) : d (x * y) = d x * y + A.sign x * d y
  d_sign (x : A) : d (A.sign x) = - A.sign (d x)

namespace IsD

variable {A : GA} {d : A →+ A}

lemma d_one (h : A.IsD d) : d 1 = 0 := by
  simpa using h.d_mul 1 1

lemma d_d_mul (h : A.IsD d) (x y : A) :
    d (d (x * y)) = d (d x) * y + x * d (d y) := by
  rw [h.d_mul, map_add, h.d_mul, h.d_mul, h.d_sign, A.sign_sign,
    neg_mul, add_assoc, add_neg_cancel_left]

end IsD
end GA

/-- Weakly graded, strictly graded-commutative differential ring. -/
structure CDGA extends GA where
  d : carrier →+ carrier
  d_mem {i x} : x ∈ deg i → d x ∈ deg (i + 1)
  d_mul (x y) : d (x * y) = d x * y + sign x * d y
  d_sign (x) : d (sign x) = - sign (d x)
  d_d (x) : d (d x) = 0

instance instCoeSortCDGAType : CoeSort CDGA (Type _) := ⟨fun A => A.carrier⟩
instance instCoeCDGAGA : Coe CDGA GA := ⟨CDGA.toGA⟩

/-- Equip with differential from checked derivation rules and d² = 0. -/
abbrev GA.IsD.cdga {A : GA} {d : A →+ A} (h : A.IsD d) (h' : ∀ x, d (d x) = 0) :
    CDGA where
  toGA := A
  d := d
  d_d := h'
  __ := h

namespace CDGA

/-- Morphism of differential graded rings. -/
structure Hom (A B : CDGA) extends toGA : GA.Hom A B where
  map_d (x) : f (A.d x) = B.d (f x)

attribute [simp] d_sign d_d Hom.map_d

section
variable (A : CDGA)

lemma isD : A.IsD A.d := ⟨A.d_mem, A.d_mul, A.d_sign⟩

@[simp] lemma d_one : A.d 1 = 0 := A.isD.d_one

/-- All cycles in total ring. -/
def cycles : Subring A where
  __ := A.d.ker
  one_mem' := A.d_one
  mul_mem' {x y} (hx : A.d x = 0) (hy : A.d y = 0) :=
    show A.d _ = 0 by rw [A.d_mul, hx, hy, zero_mul, mul_zero, add_zero]

lemma mem_cycles {x : A} : x ∈ A.cycles ↔ A.d x = 0 := Iff.rfl

/-- Cycles in degree zero. -/
def constants : Subring A.deg0 :=
  A.cycles.comap A.incl0

lemma mem_constants {x : A.deg0} : x ∈ A.constants ↔ A.d x = 0 := Iff.rfl

/-- Restriction of d to a degree. -/
def diff {i j : ℤ} (e : i + 1 = j) : A.Piece i →+ A.Piece j :=
  A.toPiece j (A.d.comp (A.incl i)) fun x => e ▸ A.d_mem x.property

@[simp] lemma coe_diff {i j : ℤ} (e : i + 1 = j) (x : A.Piece i) :
    (A.diff e x : A) = A.d x := rfl

@[simp] lemma diff_diff {i j k : ℤ} (e : i + 1 = j) (e' : j + 1 = k) (x : A.Piece i) :
    A.diff e' (A.diff e x) = 0 := GA.Piece.ext (A.d_d x)

end

namespace Hom
variable {A B C D : CDGA}

instance instCoeHom : Coe (Hom A B) (GA.Hom A B) := ⟨toGA⟩

lemma toGA_injective : Function.Injective (toGA : Hom A B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {φ ψ : Hom A B} (h : ∀ x, φ.f x = ψ.f x) : φ = ψ :=
  toGA_injective (GA.Hom.ext h)

lemma congr_f {φ ψ : Hom A B} (h : φ = ψ) (x : A) : φ.f x = ψ.f x := h ▸ rfl

def id (A : CDGA) : Hom A A where
  toGA := .id _
  map_d _ := rfl

def comp (ψ : Hom B C) (φ : Hom A B) : Hom A C where
  toGA := ψ.toGA.comp φ.toGA
  map_d _ := by simp

@[simp] lemma id_toGA : (id A).toGA = .id _ := rfl

@[simp] lemma comp_toGA (ψ : Hom B C) (φ : Hom A B) :
    (ψ.comp φ).toGA = ψ.toGA.comp φ.toGA := rfl

@[simp] lemma id_comp (φ : Hom A B) : (id B).comp φ = φ := rfl

@[simp] lemma comp_id (φ : Hom A B) : φ.comp (id A) = φ := rfl

lemma map_diff (φ : Hom A B) {i j : ℤ} (e : i + 1 = j) (x : A.Piece i) :
    φ.component j (A.diff e x) = B.diff e (φ.component i x) :=
  GA.Piece.ext (φ.map_d x)

lemma cycles (φ : Hom A B) {x : A} (hx : x ∈ A.cycles) : φ.f x ∈ B.cycles :=
  B.mem_cycles.mpr (by rw [← φ.map_d, A.mem_cycles.mp hx, map_zero])

def constants (φ : Hom A B) : A.constants →+* B.constants :=
  (φ.f0.comp A.constants.subtype).codRestrict B.constants
    fun x => φ.cycles (x := (x.val : A)) x.property

@[simp] lemma coe_constants (φ : Hom A B) (x : A.constants) :
    (φ.constants x : B.deg0) = φ.f0 x := rfl

end Hom

end CDGA

/-- Equip with zero differential. -/
abbrev GA.zeroD (A : GA) : CDGA where
  toGA := A
  d := 0
  d_mem _ := zero_mem _
  d_mul _ _ := by simp
  d_sign _ := by simp
  d_d _ := rfl

def GA.Hom.zeroD {A B : GA} (φ : Hom A B) : A.zeroD.Hom B.zeroD where
  toGA := φ
  map_d _ := map_zero _

/-! ## Rings concentrated in degree zero, and their adjunctions -/

section
variable (R : Type*) [CommRing R]

def GA.onlyDeg (i : ℤ) : AddSubgroup R := if i = 0 then ⊤ else ⊥

lemma mem_onlyDeg {i : ℤ} {x : R} : x ∈ GA.onlyDeg R i ↔ i = 0 ∨ x = 0 := by
  by_cases h : i = 0 <;> simp [h, GA.onlyDeg]

/-- A commutative ring as CDGA concentrated in degree zero. -/
@[implicit_reducible] def CDGA.only : CDGA where
  carrier := R
  deg := GA.onlyDeg R
  sign := RingHom.id R
  sign_sign _ := rfl
  one_mem := by simp [mem_onlyDeg]
  mul_mem hx hy := by
    rw [mem_onlyDeg] at hx hy ⊢
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl <;> simp
    · simp
  sign_even _ _ := rfl
  sign_odd hi hx := by
    rcases (mem_onlyDeg R).mp hx with e | rfl
    · simp [e] at hi
    · simp
  comm_even _ _ _ := mul_comm _ _
  comm_odd _ _ _ := mul_comm _ _
  mul_self_odd hi hx := by
    rcases (mem_onlyDeg R).mp hx with e | rfl
    · simp [e] at hi
    · simp
  d := 0
  d_mem _ := zero_mem _
  d_mul _ _ := by simp
  d_sign _ := by simp
  d_d _ := rfl

@[simp] lemma CDGA.only_d : (only R).d = 0 := rfl

namespace GA

/-- A commutative ring as GA concentrated in degree zero. -/
abbrev only : GA := (CDGA.only R).toGA

@[simp] lemma only_sign : (only R).sign = .id _ := rfl

lemma mem_only_deg (x : R) (i : ℤ) : x ∈ (only R).deg i ↔ i = 0 ∨ x = 0 :=
  mem_onlyDeg R

lemma mem_only_zero (x : R) : x ∈ (only R).deg 0 :=
  (mem_only_deg R x 0).mpr (Or.inl rfl)

/-- Identify R with the degree zero piece. -/
def onlyEquiv : R ≃+* (only R).deg0 where
  toFun x := ⟨x, mem_only_zero R x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] lemma coe_onlyEquiv (x : R) : (onlyEquiv R x : only R) = x := rfl

@[simp] lemma onlyEquiv_symm (x : (only R).deg0) : (onlyEquiv R).symm x = (x : only R) := rfl

variable {R} {A : GA}

/-- Extend a ring map into degree zero. -/
def onlyLift (φ : R →+* A.deg0) : Hom (only R) A where
  f := A.incl0.comp φ
  map_mem {i x} hx := by
    rcases (mem_only_deg R x i).mp hx with rfl | rfl
    · exact (φ x).property
    · simp
  map_sign x := (A.sign_deg0 (φ x)).symm

@[simp] lemma onlyLift_f (φ : R →+* A.deg0) (x : R) :
    (onlyLift φ).f x = φ x := rfl

@[simp] lemma onlyLift_f0 (φ : R →+* A.deg0) (x : (only R).deg0) :
    (onlyLift φ).f0 x = φ ((onlyEquiv R).symm x) := rfl

def onlyMap {S : Type*} [CommRing S] (φ : R →+* S) : Hom (only R) (only S) :=
  onlyLift ((onlyEquiv S).toRingHom.comp φ)

@[simp] lemma onlyMap_f {S : Type*} [CommRing S] (φ : R →+* S) :
    (onlyMap φ).f = φ := rfl

end GA
end

namespace CDGA
variable {R S : Type*} [CommRing R] [CommRing S] {A : CDGA}

/-- Extend a ring map into constants. -/
def onlyLift (φ : R →+* A.constants) : Hom (only R) A where
  toGA := GA.onlyLift (A.constants.subtype.comp φ)
  map_d x := (map_zero _).trans (A.mem_constants.mp (φ x).property).symm

@[simp] lemma onlyLift_f (φ : R →+* A.constants) (x : R) :
    (onlyLift φ).f x = (φ x : A.deg0) := rfl

@[simp] lemma onlyLift_f0 (φ : R →+* A.constants) (x : (only R).deg0) :
    (onlyLift φ).f0 x = φ ((GA.onlyEquiv R).symm x) := rfl

def onlyLiftEquiv : (R →+* A.constants) ≃ Hom (only R) A where
  toFun := onlyLift
  invFun φ := (φ.f0.comp (GA.onlyEquiv R).toRingHom).codRestrict A.constants fun x =>
    A.mem_constants.mpr ((φ.map_d x).symm.trans (map_zero _))
  left_inv _ := rfl
  right_inv _ := rfl

def onlyMap (φ : R →+* S) : Hom (only R) (only S) := (GA.onlyMap φ).zeroD

@[simp] lemma onlyMap_f (φ : R →+* S) : (onlyMap φ).f = φ := rfl

end CDGA

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_CDGA_Eps
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adjoining one exterior variable

For odd k, `A.Eps hk` is A[ε] with ε of degree k. Use
`Eps.pair A hk a b` for a + ε b (variable on the **left**) and
`Eps.re`, `Eps.im` for the projections.

This uses `TrivSqZeroExt` with the sign-twisted left module structure.
We give its graded universal property.

In particular for k = -1, sections of the projection A[ε] → A encode
candidate differentials d on A (degree +1, signs and Leibniz, not
necessarily square zero; cf. `GA.IsD`). This is useful for constructing d
on presented algebras; d² = 0 can then be checked on generators since
it's a derivation.
-/

section

namespace OAI.NumberTheory.Transcendence.GA

/-! First we construct the graded ring; `EpsRaw` and declarations
in its namespace are implementation details. -/

-- Distinct wrapper to avoid instance confusion with the untwisted extension.
structure EpsRaw (A : GA) where
  first : A
  second : A

namespace EpsRaw
variable {A : GA}

def equivTSZE (A : GA) : EpsRaw A ≃ TrivSqZeroExt A A where
  toFun x := (x.first, x.second)
  invFun x := ⟨x.fst, x.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instRing : Ring (EpsRaw A) :=
  @Equiv.ring _ _ (equivTSZE A)
    (@TrivSqZeroExt.ring A A _ _ (Module.compHom A A.sign) _
      (@SMulCommClass.mk _ _ _ (Module.compHom A A.sign).toSMul _
        (fun a b c => (mul_assoc (A.sign a) c b.unop).symm)))

lemma ext {x y : EpsRaw A} (h : first x = first y) (h' : second x = second y) :
    x = y := by cases x; cases y; cases h; cases h'; rfl

def flip (A : GA) : EpsRaw A →+* EpsRaw A where
  toFun x := ⟨A.sign x.first, -A.sign x.second⟩
  map_zero' := ext (map_zero A.sign) (show -A.sign 0 = 0 by simp)
  map_one' := ext (map_one A.sign) (show -A.sign 0 = 0 by simp)
  map_add' x y := ext (map_add A.sign x.first y.first)
    (show -A.sign (x.second + y.second) = -A.sign x.second + -A.sign y.second by
      rw [map_add, neg_add])
  map_mul' x y := ext (map_mul A.sign x.first y.first)
    (show -A.sign (A.sign x.first * y.second + x.second * y.first) =
      A.sign (A.sign x.first) * -A.sign y.second + -A.sign x.second * A.sign y.first by
      rw [map_add, neg_add, map_mul, map_mul, mul_neg, neg_mul])

def grade (A : GA) (k i : ℤ) : AddSubgroup (EpsRaw A) where
  carrier := {x | x.first ∈ A.deg i ∧ x.second ∈ A.deg (i - k)}
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  neg_mem' hx := ⟨neg_mem hx.1, neg_mem hx.2⟩

lemma even_comm {k i : ℤ} (hk : Odd k) (hi : Even i)
    {x : EpsRaw A} (hx : x ∈ grade A k i) (y : EpsRaw A) : x * y = y * x := by
  apply ext
  · exact A.comm_even hi hx.1 y.first
  · change A.sign x.first * y.second + x.second * y.first =
      A.sign y.first * x.second + y.second * x.first
    rw [A.sign_even hi hx.1, A.comm_even hi hx.1,
      A.comm_odd (hi.sub_odd hk) hx.2, add_comm]

lemma odd_comm {k i : ℤ} (hk : Odd k) (hi : Odd i)
    {x : EpsRaw A} (hx : x ∈ grade A k i) (y : EpsRaw A) :
    x * y = flip A y * x := by
  apply ext
  · exact A.comm_odd hi hx.1 y.first
  · change A.sign x.first * y.second + x.second * y.first =
      A.sign (A.sign y.first) * x.second + -A.sign y.second * x.first
    rw [A.sign_odd hi hx.1, neg_mul, A.comm_odd hi hx.1,
      A.comm_even (hi.sub_odd hk) hx.2, A.sign_sign, neg_mul, add_comm]

end EpsRaw

/-- Adjoin exterior ε of odd degree k. -/
def Eps (A : GA) {k : ℤ} (hk : Odd k) : GA where
  carrier := EpsRaw A
  sign := EpsRaw.flip A
  deg := EpsRaw.grade A k
  sign_sign x := EpsRaw.ext (A.sign_sign x.first)
    (show -A.sign (-A.sign x.second) = x.second by simp)
  one_mem := ⟨A.one_mem, zero_mem _⟩
  mul_mem {i j _ _} hx hy :=
    ⟨A.mul_mem hx.1 hy.1,
      add_mem
        (A.mul_mem_of_add_eq (by omega : i + (j - k) = i + j - k) (A.sign_mem hx.1) hy.2)
        (A.mul_mem_of_add_eq (by omega : i - k + j = i + j - k) hx.2 hy.1)⟩
  sign_even {_ x} hi hx := EpsRaw.ext (A.sign_even hi hx.1)
    (show -A.sign x.second = x.second by rw [A.sign_odd (hi.sub_odd hk) hx.2, neg_neg])
  sign_odd {_ x} hi hx := EpsRaw.ext (A.sign_odd hi hx.1)
    (show -A.sign x.second = -x.second by rw [A.sign_even (hi.sub_odd hk) hx.2])
  comm_even hi hx := EpsRaw.even_comm hk hi hx
  comm_odd hi hx := EpsRaw.odd_comm hk hi hx
  mul_self_odd {_ x} hi hx := EpsRaw.ext (A.mul_self_odd hi hx.1)
    (show A.sign x.first * x.second + x.second * x.first = 0 by
      rw [A.sign_odd hi hx.1, A.comm_even (hi.sub_odd hk) hx.2, neg_mul, neg_add_cancel])

namespace Eps

variable {A B C : GA} {k : ℤ} {hk : Odd k}

/-- Constant part. -/
def re (x : A.Eps hk) : A := EpsRaw.first x

/-- Coefficient of ε (variable on the **left**). -/
def im (x : A.Eps hk) : A := EpsRaw.second x

/-- `pair A hk a b` = a + ε b. -/
def pair (A : GA) (hk : Odd k) (a b : A) : A.Eps hk := ⟨a, b⟩

@[ext] lemma ext {x y : A.Eps hk} (h : re x = re y) (h' : im x = im y) : x = y :=
  EpsRaw.ext h h'

lemma mem_deg (x : A.Eps hk) (i) :
    x ∈ (A.Eps hk).deg i ↔ re x ∈ A.deg i ∧ im x ∈ A.deg (i - k) := Iff.rfl

@[simp] lemma re_pair (a b : A) : re (pair A hk a b) = a := rfl
@[simp] lemma im_pair (a b : A) : im (pair A hk a b) = b := rfl

@[simp] lemma re_zero : re (0 : A.Eps hk) = 0 := rfl
@[simp] lemma im_zero : im (0 : A.Eps hk) = 0 := rfl

@[simp] lemma re_one : re (1 : A.Eps hk) = 1 := rfl
@[simp] lemma im_one : im (1 : A.Eps hk) = 0 := rfl

@[simp] lemma re_add (x y : A.Eps hk) : re (x + y) = re x + re y := rfl
@[simp] lemma im_add (x y : A.Eps hk) : im (x + y) = im x + im y := rfl

@[simp] lemma re_sub (x y : A.Eps hk) : re (x - y) = re x - re y := rfl
@[simp] lemma im_sub (x y : A.Eps hk) : im (x - y) = im x - im y := rfl

@[simp] lemma re_neg (x : A.Eps hk) : re (-x) = -re x := rfl
@[simp] lemma im_neg (x : A.Eps hk) : im (-x) = -im x := rfl

@[simp] lemma re_mul (x y : A.Eps hk) : re (x * y) = re x * re y := rfl
@[simp] lemma im_mul (x y : A.Eps hk) : im (x * y) = A.sign (re x) * im y + im x * re y := rfl

@[simp] lemma re_natCast (n : ℕ) : re (n : A.Eps hk) = n := rfl
@[simp] lemma im_natCast (n : ℕ) : im (n : A.Eps hk) = 0 := rfl

@[simp] lemma re_intCast (n : ℤ) : re (n : A.Eps hk) = n := rfl
@[simp] lemma im_intCast (n : ℤ) : im (n : A.Eps hk) = 0 := rfl

@[simp] lemma re_sign (x : A.Eps hk) : re ((A.Eps hk).sign x) = A.sign (re x) := rfl
@[simp] lemma im_sign (x : A.Eps hk) : im ((A.Eps hk).sign x) = -A.sign (im x) := rfl

@[simp] lemma pair_eta (x : A.Eps hk) : pair A hk (re x) (im x) = x := rfl

/-- Bundled constant projection. -/
def proj (A : GA) (hk : Odd k) : Hom (A.Eps hk) A where
  f := {
    toFun := re
    map_zero' := re_zero
    map_one' := re_one
    map_add' := re_add
    map_mul' := re_mul
  }
  map_mem h := h.1
  map_sign := re_sign

@[simp] lemma proj_f (x : A.Eps hk) : (proj A hk).f x = re x := rfl

def imAdd (A : GA) (hk : Odd k) : A.Eps hk →+ A where
  toFun := im
  map_zero' := im_zero
  map_add' := im_add

@[simp] lemma imAdd_apply (x : A.Eps hk) : imAdd A hk x = im x := rfl

@[simp] lemma re_sum {ι} (s : Finset ι) (f : ι → A.Eps hk) :
    re (∑ i ∈ s, f i) = ∑ i ∈ s, re (f i) := map_sum (proj A hk).f _ _

@[simp] lemma im_sum {ι} (s : Finset ι) (f : ι → A.Eps hk) :
    im (∑ i ∈ s, f i) = ∑ i ∈ s, im (f i) := map_sum (imAdd A hk) _ _

@[simp] lemma re_pow (x : A.Eps hk) (n : ℕ) : re (x ^ n) = re x ^ n :=
  map_pow (proj A hk).f _ _

section

/-- Build an additive map into A[ε]. -/
def pairAdd (A : GA) (hk : Odd k) {G : Type*} [AddZeroClass G]
    (f g : G →+ A) : G →+ A.Eps hk where
  toFun x := pair A hk (f x) (g x)
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp] lemma pairAdd_apply {G : Type*} [AddZeroClass G] (f g : G →+ A) (x) :
    pairAdd A hk f g x = pair A hk (f x) (g x) := rfl

/-- Build a ring map into A[ε] from an ordinary ring map and a
"derivation" satisfying the sign-twisted Leibniz rule. -/
def pairRing (A : GA) (hk : Odd k) {R : Type*} [NonAssocSemiring R]
    (f : R →+* A) (δ : R →+ A)
    (hmul : ∀ x y, δ (x * y) = δ x * f y + A.sign (f x) * δ y) :
    R →+* A.Eps hk where
  __ := pairAdd A hk f.toAddMonoidHom δ
  map_one' := ext (map_one f) (show δ 1 = 0 by simpa using hmul 1 1)
  map_mul' x y := ext (map_mul f x y) ((hmul x y).trans (add_comm _ _))

@[simp] lemma pairRing_apply {R : Type*} [NonAssocSemiring R]
    (f : R →+* A) (δ : R →+ A) (hmul) (x) :
    pairRing A hk f δ hmul x = pair A hk (f x) (δ x) := rfl

/-- Build a graded map into B[ε]. -/
def pairHom (hk : Odd k) (φ : Hom A B) (δ : A →+ B)
    (hmul : ∀ x y, δ (x * y) = δ x * φ.f y + B.sign (φ.f x) * δ y)
    (hmem : ∀ ⦃i x⦄, x ∈ A.deg i → δ x ∈ B.deg (i - k))
    (hsign : ∀ x, δ (A.sign x) = -B.sign (δ x)) :
    Hom A (B.Eps hk) where
  f := pairRing B hk φ.f δ hmul
  map_mem h := ⟨φ.map_mem h, hmem h⟩
  map_sign x := ext (φ.map_sign x) (hsign x)

@[simp] lemma pairHom_f (φ : Hom A B) (δ : A →+ B)
    (hmul hmem hsign) (x) :
    (pairHom hk φ δ hmul hmem hsign).f x = pair B hk (φ.f x) (δ x) := rfl

end

/-- Constant inclusion. -/
def inc (A : GA) (hk : Odd k) : Hom A (A.Eps hk) :=
  pairHom hk (.id _) 0 (by simp) (by simp) (by simp)

@[simp] lemma re_inc (x : A) : re ((inc A hk).f x) = x := rfl

@[simp] lemma im_inc (x : A) : im ((inc A hk).f x) = 0 := rfl

@[simp] lemma proj_inc : (proj A hk).comp (inc A hk) = .id _ := rfl

/-- The adjoined variable. -/
def eps (A : GA) (hk : Odd k) : A.Eps hk := pair A hk 0 1

@[simp] lemma re_eps : re (eps A hk) = 0 := rfl

@[simp] lemma im_eps : im (eps A hk) = 1 := rfl

/-- Applying a map coefficientwise. -/
def map (hk : Odd k) (φ : Hom A B) : Hom (A.Eps hk) (B.Eps hk) :=
  pairHom hk (φ.comp (proj A hk)) (φ.f.toAddMonoidHom.comp (imAdd A hk))
    (by simp [add_comm])
    (fun _ _ h => φ.map_mem h.2)
    (by simp)

@[simp] lemma re_map (φ : Hom A B) (x : A.Eps hk) :
    re ((map hk φ).f x) = φ.f (re x) := rfl

@[simp] lemma im_map (φ : Hom A B) (x : A.Eps hk) :
    im ((map hk φ).f x) = φ.f (im x) := rfl

@[simp] lemma map_id : map hk (.id A) = .id _ := rfl

@[simp] lemma map_eps (φ : Hom A B) :
    (map hk φ).f (eps A hk) = eps B hk := by ext <;> simp

@[simp] lemma map_inc_f (φ : Hom A B) (x : A) :
    (map hk φ).f ((inc A hk).f x) = (inc B hk).f (φ.f x) := by ext <;> simp

lemma im_eq_zero (h : A.Nonneg) {i : ℤ} (hi : i < k) {x : A.Eps hk}
    (hx : x ∈ (A.Eps hk).deg i) : im x = 0 := by
  have ht := ((mem_deg _ _).mp hx).2
  rw [h _ (by omega)] at ht
  exact ht

/-- Degree-zero ring unchanged upon adjoining a positive-degree variable,
in the nonnegative case. -/
def deg0Equiv (hk : Odd k) (h : A.Nonneg) (hk' : 0 < k) :
    (A.Eps hk).deg0 ≃+* A.deg0 where
  toFun := (proj A hk).f0
  invFun := (inc A hk).f0
  map_add' := map_add _
  map_mul' := map_mul _
  left_inv x := Piece.ext <| ext rfl (im_eq_zero h hk' x.property).symm
  right_inv _ := rfl

@[simp] lemma deg0Equiv_apply (h : A.Nonneg) (hk' : 0 < k) (x : (A.Eps hk).deg0) :
    deg0Equiv hk h hk' x = (proj A hk).f0 x := rfl

@[simp] lemma deg0Equiv_symm_apply (h : A.Nonneg) (hk' : 0 < k) (x : A.deg0) :
    (deg0Equiv hk h hk').symm x = (inc A hk).f0 x := rfl

end Eps

/-! ## Constructing differentials -/

/-- Jet extension (ε has degree −1). -/
abbrev jet (A : GA) : GA := A.Eps odd_neg_one

section
open Eps
variable {A : GA}

def IsD.graph {d : A →+ A} (h : A.IsD d) : Hom A A.jet :=
  pairHom odd_neg_one (.id _) d h.d_mul
    (fun _ _ hx => by simpa using h.d_mem hx) h.d_sign

@[simp] lemma IsD.graph_re {d : A →+ A} (h : A.IsD d) (x) : re (h.graph.f x) = x := rfl
@[simp] lemma IsD.graph_im {d : A →+ A} (h : A.IsD d) (x) : im (h.graph.f x) = d x := rfl

/-- Additive map encoded by a map to the jet extension. -/
def Hom.jetD (θ : Hom A A.jet) : A →+ A :=
  (imAdd A odd_neg_one).comp θ.f.toAddMonoidHom

lemma Hom.jetD_apply (θ : Hom A A.jet) (x) : θ.jetD x = im (θ.f x) := rfl

/-- If θ is a section, this map satisfies the derivation rules. -/
lemma Hom.jetD_isD (θ : Hom A A.jet) (h : ∀ x, re (θ.f x) = x) :
    A.IsD θ.jetD where
  d_mem {i x} hx := by simpa [jetD_apply] using ((mem_deg _ i).mp (θ.map_mem hx)).2
  d_mul x y := by simp [jetD_apply, h, add_comm]
  d_sign x := by simp [jetD_apply]

end

/-! ## Prolonging ordinary derivations

To extend d on a de Rham algebra one wants a graded ring map into the jet
extension taking functions r to r + ε δr and generators like δr or dlog u
to themselves. We verify here that such an assignment respects Leibniz, log
and chain-rule relations.
-/

structure Jet (R : Type*) [CommRing R] (A : GA) where
  base : R →+* A.deg0
  δ : R →+ A.Piece 1
  δ_mul (x y : R) : δ (x * y) = base x • δ y + base y • δ x

namespace Jet

open Eps
variable {A : GA} {R : Type*} [CommRing R] (J : Jet R A)

@[simp] lemma δ_one : J.δ 1 = 0 := by simpa using J.δ_mul 1 1

/-- Jet-shift the functions. -/
def push : R →+* A.jet.deg0 where
  toFun x := ⟨pair A odd_neg_one (J.base x) (J.δ x),
    (mem_deg _ 0).mpr ⟨(J.base x).property, (J.δ x).property⟩⟩
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [J.δ_mul, A.deg0_smul]
      rw [A.comm_deg0 (J.base y)]

@[simp] lemma re_push (x) : re (J.push x : A.jet) = J.base x := rfl

@[simp] lemma im_push (x) : im (J.push x : A.jet) = J.δ x := rfl

/-- Include degree-one forms (as constants in ε). -/
def up (A : GA) : A.Piece 1 →+ A.jet.Piece 1 :=
  (inc A odd_neg_one).component 1

@[simp] lemma coe_up (z : A.Piece 1) : (up A z : A.jet) = (inc A odd_neg_one).f z := rfl

lemma skew (x y : A.Piece 1) : (x : A) * y = -((y : A) * x) := by
  rw [A.comm_deg_one x.property, A.sign_deg_one y.property, neg_mul]

lemma push_mul (x y : R) :
    up A (J.δ (x * y)) = J.push x • up A (J.δ y) + J.push y • up A (J.δ x) := by
  ext
  · simp [J.δ_mul, GA.deg0_smul]
  · simp [GA.deg0_smul]
    rw [skew, neg_add_cancel]

/-- For relations like δ(α(u)) = α(u) dlog(u). -/
lemma push_log {x : R} {z : A.Piece 1} (h : J.δ x = J.base x • z) :
    up A (J.δ x) = J.push x • up A z := by
  ext
  · simp [h, GA.deg0_smul]
  · simp [h, GA.deg0_smul, mul_assoc, A.mul_self_odd odd_one z.property]

lemma push_chain {ι : Type*} [Fintype ι] {u : R} {x du : ι → R}
    (hu : J.δ u = ∑ i, J.base (du i) • J.δ (x i))
    (h : ι → ι → R) (hs : ∀ i j, h i j = h j i)
    (hd : ∀ i, J.δ (du i) = ∑ j, J.base (h i j) • J.δ (x j)) :
    up A (J.δ u) = ∑ i, J.push (du i) • up A (J.δ (x i)) := by
  ext
  · simp [hu, GA.deg0_smul]
  · simp [GA.deg0_smul, hd, Finset.sum_mul, mul_assoc]
    symm
    rw [← Finset.sum_product _ _ (fun p =>
      (J.base (h p.1 p.2) : A) * ((J.δ (x p.2) : A) * J.δ (x p.1)))]
    apply Finset.sum_ninvolution Prod.swap
    · rintro ⟨i, j⟩
      simp only [Prod.swap_prod_mk]
      rw [hs i j, skew, mul_neg, neg_add_cancel]
    · rintro ⟨i, j⟩ hn e
      have hij : j = i := congrArg Prod.fst e
      subst j
      apply hn
      simp [A.mul_self_odd odd_one (J.δ (x i)).property]
    · simp
    · exact Prod.swap_swap

end Jet

end OAI.NumberTheory.Transcendence.GA
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_CDGA_Exterior
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.EpsRaw.instRing
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_symm_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.imAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_zero _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_id _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_inc_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairHom_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairRing_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pair_eta _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pow _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_zero _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_im _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_re _root_.OAI.NumberTheory.Transcendence.GA.Jet.coe_up _root_.OAI.NumberTheory.Transcendence.GA.Jet.im_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.re_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.δ_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exterior algebra as a weak graded ring

Strict graded commutativity; GA universal property;
comparison with exterior powers as individual pieces.
See `GA.Exterior` and its namespace.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.GA

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

namespace Exterior

/-- ℤ-indexed homogeneous subgroup. -/
def part : ℤ → AddSubgroup (ExteriorAlgebra R M)
  | .ofNat n => (⋀[R]^n M).toAddSubgroup
  | .negSucc _ => ⊥

open CliffordAlgebra

variable {R M} {i : ℤ} {x : ExteriorAlgebra R M}

lemma parity (hx : x ∈ part R M i) : x ∈ evenOdd 0 i := by
  cases i with
  | ofNat n =>
    exact Submodule.mem_iSup_of_mem ⟨n, by simp⟩ hx
  | negSucc n =>
    obtain rfl : x = 0 := hx
    exact zero_mem _

lemma parity_even (h : Even i) (hx : x ∈ part R M i) : x ∈ evenOdd 0 0 := by
  have e : (i : ZMod 2) = 0 := by
    obtain ⟨k, rfl⟩ := h
    rw [← two_mul, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  exact e ▸ parity hx

lemma parity_odd (h : Odd i) (hx : x ∈ part R M i) : x ∈ evenOdd 0 1 := by
  have e : (i : ZMod 2) = 1 := by
    obtain ⟨k, rfl⟩ := h
    rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 from rfl,
      zero_mul, zero_add, Int.cast_one]
  exact e ▸ parity hx

lemma comm_ι (m : M) (y : ExteriorAlgebra R M) : y * _root_.CliffordAlgebra.ι 0 m = _root_.CliffordAlgebra.ι 0 m * involute y := by
  induction y using ExteriorAlgebra.induction
  case algebraMap => rw [AlgHom.commutes, Algebra.commutes]
  case ι =>
    rw [involute_ι, mul_neg, eq_neg_iff_add_eq_zero]
    exact ExteriorAlgebra.ι_add_mul_swap _ _
  case mul ih ih' => rw [mul_assoc, ih', ← mul_assoc, ih, mul_assoc, map_mul]
  case add ih ih' => rw [add_mul, ih, ih', map_add, mul_add]

lemma comm_of_even (h : involute x = x) (y : ExteriorAlgebra R M) : x * y = y * x := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap => rw [Algebra.commutes]
  | ι => rw [comm_ι, h]
  | mul _ _ ih ih' => rw [← mul_assoc, ih, mul_assoc, ih', mul_assoc]
  | add _ _ ih ih' => rw [mul_add, ih, ih', add_mul]

lemma comm_of_odd (h : involute x = -x) (y : ExteriorAlgebra R M) :
    x * y = involute y * x := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap => rw [AlgHom.commutes, Algebra.commutes]
  | ι => rw [comm_ι, h, involute_ι, mul_neg, neg_mul]
  | mul _ _ ih ih' => rw [← mul_assoc, ih, mul_assoc, ih', map_mul, mul_assoc]
  | add _ _ ih ih' => rw [mul_add, ih, ih', map_add, add_mul]

lemma sq_odd (h : x ∈ evenOdd 0 1) : x * x = 0 := by
  induction x, h using odd_induction with
  | ι => exact ExteriorAlgebra.ι_sq_zero _
  | add x y hx hy ih kh =>
    rw [add_mul, mul_add, mul_add, ih, kh, zero_add, add_zero,
      comm_of_odd (involute_eq_of_mem_odd hx), involute_eq_of_mem_odd hy,
      neg_mul, neg_add_cancel]
  | ι_mul_ι_mul m m' x _ ih =>
    have H := involute_eq_of_mem_even (ι_mul_ι_mem_evenOdd_zero (R := R) 0 m m')
    rw [mul_assoc, ← mul_assoc x, ← comm_of_even H x, mul_assoc _ x, ih, mul_zero, mul_zero]

lemma part_mul {j : ℤ} {y : ExteriorAlgebra R M}
    (hx : x ∈ part R M i) (hy : y ∈ part R M j) : x * y ∈ part R M (i + j) := by
  cases i with
  | negSucc =>
    obtain rfl : x = 0 := hx
    rw [zero_mul]
    exact zero_mem _
  | ofNat n =>
    cases j with
    | negSucc =>
      obtain rfl : y = 0 := hy
      rw [mul_zero]
      exact zero_mem _
    | ofNat m =>
      exact SetLike.mul_mem_graded (A := fun k => ⋀[R]^k M) (i := n) (j := m) hx hy

end Exterior

open CliffordAlgebra Exterior in
/-- Exterior algebra with designation of its pieces as the exterior powers. -/
@[implicit_reducible] def Exterior : GA where
  carrier := ExteriorAlgebra R M
  deg := part R M
  sign := involute.toRingHom
  sign_sign := involute_involute
  one_mem := SetLike.one_mem_graded (fun k => ⋀[R]^k M)
  mul_mem := part_mul
  sign_even h hx := involute_eq_of_mem_even (parity_even h hx)
  sign_odd h hx := involute_eq_of_mem_odd (parity_odd h hx)
  comm_even h hx := comm_of_even (involute_eq_of_mem_even (parity_even h hx))
  comm_odd h hx := comm_of_odd (involute_eq_of_mem_odd (parity_odd h hx))
  mul_self_odd h hx := sq_odd (parity_odd h hx)

namespace Exterior

instance instAlgebraCarrier : Algebra R (Exterior R M) :=
  inferInstanceAs (Algebra R (ExteriorAlgebra R M))

variable {M} in
/-- Inclusion of generators. -/
def ι : M →ₗ[R] Exterior R M :=
  ExteriorAlgebra.ι R

variable {R M}

lemma mem_deg {n : ℕ} {x : Exterior R M} :
    x ∈ (Exterior R M).deg n ↔ x ∈ ⋀[R]^n M := Iff.rfl

lemma mem_deg_zero {x : Exterior R M} :
    x ∈ (Exterior R M).deg 0 ↔ ∃ r, algebraMap R _ r = x := by
  refine (mem_deg (n := 0)).trans ?_
  rw [ExteriorAlgebra.exteriorPower, pow_zero]
  exact Submodule.mem_one

lemma mem_deg_one {x : Exterior R M} :
    x ∈ (Exterior R M).deg 1 ↔ ∃ m, ι R m = x := by
  refine (mem_deg (n := 1)).trans ?_
  rw [ExteriorAlgebra.exteriorPower, pow_one]
  rfl

variable (M) in
@[simp] lemma algebraMap_mem (r : R) :
    algebraMap R _ r ∈ (Exterior R M).deg 0 := mem_deg_zero.mpr ⟨_, rfl⟩

variable (R) in
@[simp] lemma ι_mem (m : M) :
    ι R m ∈ (Exterior R M).deg 1 := mem_deg_one.mpr ⟨_, rfl⟩

@[simp] lemma sign_algebraMap (r : R) :
    (Exterior R M).sign (algebraMap R _ r) = algebraMap R _ r :=
  (Exterior R M).sign_deg_zero (algebraMap_mem M r)

@[simp] lemma sign_ι (m : M) : (Exterior R M).sign (ι R m) = -ι R m :=
  (Exterior R M).sign_deg_one (ι_mem R m)

@[elab_as_elim] lemma induction {p : Exterior R M → Prop} (x : Exterior R M)
    (algebraMap : ∀ r, p (algebraMap R _ r))
    (ι : ∀ m, p (ι R m))
    (mul : ∀ x y, p x → p y → p (x * y))
    (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  ExteriorAlgebra.induction algebraMap ι mul add x

lemma ι_mul_mem (m : M) {i : ℤ} {x : Exterior R M} (hx : x ∈ (Exterior R M).deg i) :
    ι R m * x ∈ (Exterior R M).deg (i + 1) :=
  (Exterior R M).mul_mem_of_add_eq (add_comm 1 i) (ι_mem R m) hx

@[elab_as_elim] lemma deg_induction
    {p : ∀ (i : ℤ) (x : Exterior R M), x ∈ (Exterior R M).deg i → Prop}
    {i x} (hx : x ∈ (Exterior R M).deg i)
    (zero : ∀ i, p i 0 (zero_mem _))
    (algebraMap : ∀ r, p 0 _ (algebraMap_mem M r))
    (ι_mul : ∀ m i x hx, p i x hx → p _ _ (ι_mul_mem m hx))
    (add : ∀ i x y hx hy, p i x hx → p i y hy → p i _ (add_mem hx hy)) :
    p i x hx := by
  cases i with
  | negSucc =>
    obtain rfl : x = 0 := hx
    exact zero _
  | ofNat n =>
    refine Submodule.pow_induction_on_left' _
      (C := fun n => p n) algebraMap (fun x y n => add n x y) ?_ hx
    rintro _ ⟨m, rfl⟩ k y hy ih
    exact ι_mul m k y hy ih

variable (R M)

/-- Degree zero equivalence. -/
def base : R ≃+* (Exterior R M).deg0 where
  __ := (Exterior R M).toDeg0 (algebraMap R _) (algebraMap_mem M)
  invFun x := ExteriorAlgebra.algebraMapInv x.val
  left_inv := ExteriorAlgebra.algebraMap_leftInverse M
  right_inv := by
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := mem_deg_zero.mp hx
    exact Piece.ext (congrArg (algebraMap R _) (ExteriorAlgebra.algebraMap_leftInverse M r))

@[simp] lemma coe_base (r : R) : (base R M r : Exterior R M) = algebraMap R _ r := rfl

variable {R M} {i : ℤ}

@[simp] lemma base_smul (r : R) (x : Exterior R M) : base R M r • x = r • x :=
  (Algebra.smul_def r x).symm

lemma smul_mem (r : R) {x : Exterior R M} (hx : x ∈ (Exterior R M).deg i) :
    r • x ∈ (Exterior R M).deg i := by
  rw [← base_smul]
  exact (Exterior R M).deg0_smul_mem _ hx

instance instSMulPiece : SMul R ((Exterior R M).Piece i) :=
  ⟨fun r x => ⟨_, smul_mem r x.property⟩⟩

@[simp, norm_cast] lemma coe_smul (r : R) (x : (Exterior R M).Piece i) :
    Piece.val (r • x) = r • x.val := rfl

instance instModulePiece : Module R ((Exterior R M).Piece i) :=
  Function.Injective.module _ ((Exterior R M).incl i) Piece.val_injective (fun _ _ => rfl)

@[simp] lemma base_smul_piece (r : R) (x : (Exterior R M).Piece i) :
    base R M r • x = r • x := Piece.ext (base_smul r x.val)

instance instAlgebraDeg0 : Algebra R (Exterior R M).deg0 where
  algebraMap := (base R M).toRingHom
  commutes' _ _ := mul_comm _ _
  smul_def' r x := (base_smul_piece r x).symm

@[simp] lemma algebraMap_deg0 :
    algebraMap R (Exterior R M).deg0 = (base R M).toRingHom := rfl

variable (R M)

/-- Generators are the degree-one piece. -/
def gen : M ≃ₗ[R] (Exterior R M).Piece 1 where
  toFun m := ⟨_, ι_mem R m⟩
  map_add' _ _ := Piece.ext (map_add (ι R) ..)
  map_smul' _ _ := Piece.ext (map_smul (ι R) ..)
  invFun x := ExteriorAlgebra.ιInv x.val
  left_inv := ExteriorAlgebra.ι_leftInverse
  right_inv := by
    rintro ⟨x, hx⟩
    obtain ⟨m, rfl⟩ := mem_deg_one.mp hx
    exact Piece.ext (congrArg (ι R) (ExteriorAlgebra.ι_leftInverse m))

@[simp] lemma coe_gen (m : M) : (gen R M m : Exterior R M) = ι R m := rfl

@[simp] lemma algebraMap_base_symm (x : (Exterior R M).deg0) :
    algebraMap R (Exterior R M) ((base R M).symm x) = x :=
  congrArg Piece.val ((base R M).apply_symm_apply x)

@[simp] lemma ι_gen_symm (x : (Exterior R M).Piece 1) :
    ι R ((gen R M).symm x) = x :=
  congrArg Piece.val ((gen R M).apply_symm_apply x)

lemma ι_injective : Function.Injective (ι R : M → _) :=
  ExteriorAlgebra.ι_leftInverse.injective

/-- Semilinear version of the degree-one identification. -/
def genSL : M →ₛₗ[(base R M).toRingHom] (Exterior R M).Piece 1 where
  toFun := gen R M
  map_add' := map_add _
  map_smul' r x := (map_smul (gen R M) r x).trans (base_smul_piece _ _).symm

@[simp] lemma genSL_apply (m : M) : genSL R M m = gen R M m := rfl

/-- Identification with the exterior powers. -/
def power (n : ℕ) : (⋀[R]^n M) ≃ₗ[R] (Exterior R M).Piece n where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma coe_power {n : ℕ} (x : ⋀[R]^n M) :
    (power R M n x : Exterior R M) = x.val := rfl

@[simp] lemma coe_power_symm {n : ℕ} (x : (Exterior R M).Piece n) :
    ((power R M n).symm x).val = x.val := rfl

/-! ## Universal property -/

variable {R M} {A : GA}

def ofRingHom (φ : Exterior R M →+* A)
    (h : ∀ r, φ (algebraMap R _ r) ∈ A.deg 0)
    (h' : ∀ m, φ (ι R m) ∈ A.deg 1) : Hom (Exterior R M) A where
  f := φ
  map_mem hx := by
    induction hx using deg_induction with
    | zero => simp
    | algebraMap => exact h _
    | add _ _ _ _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
    | ι_mul _ _ _ _ ih =>
      rw [map_mul]
      exact A.mul_mem_of_add_eq (add_comm 1 _) (h' _) ih
  map_sign x := by
    induction x using induction with
    | algebraMap => rw [sign_algebraMap, A.sign_deg_zero (h _)]
    | ι => rw [sign_ι, A.sign_deg_one (h' _), map_neg]
    | add _ _ ih ih' => simp only [map_add, ih, ih']
    | mul _ _ ih ih' => simp only [map_mul, ih, ih']

section Lift

variable (f : R →+* A.deg0) (g : M →ₛₗ[f] A.Piece 1)

lemma exists_lift : ∃ φ : Hom (Exterior R M) A,
    (∀ r, φ.f (algebraMap R _ r) = f r) ∧ (∀ m, φ.f (ι R m) = g m) := by
  let : Algebra R A := (A.incl0.comp f).toAlgebra' (fun r => A.comm_deg0 (f r))
  let l : M →ₗ[R] A := {
    toFun := fun m => (g m).val
    map_add' := fun x y => congrArg Piece.val (map_add g x y)
    map_smul' := fun r m => congrArg Piece.val (g.map_smulₛₗ r m) }
  have sq : ∀ m, l m * l m = 0 := fun m => A.mul_self_odd odd_one (g m).property
  let φ := ExteriorAlgebra.lift R ⟨l, sq⟩
  have h r : φ (algebraMap R _ r) = f r := φ.commutes r
  have k m : φ (ι R m) = g m := ExteriorAlgebra.lift_ι_apply R l sq m
  refine ⟨ofRingHom φ.toRingHom ?_ ?_, h, k⟩
  · intro r; exact (h r).symm ▸ (f r).property
  · intro m; exact (k m).symm ▸ (g m).property

/-- Extend generator images uniquely to a graded-algebra morphism. -/
def lift : Hom (Exterior R M) A := (exists_lift f g).choose

@[simp] lemma lift_algebraMap (r : R) :
    (lift f g).f (algebraMap R _ r) = f r := (exists_lift f g).choose_spec.1 r

@[simp] lemma lift_ι (m : M) :
    (lift f g).f (ι R m) = g m := (exists_lift f g).choose_spec.2 m

@[simp] lemma lift_base (r : R) :
    (lift f g).f0 (base R M r) = f r := Piece.ext (lift_algebraMap f g r)

@[simp] lemma lift_gen (m : M) :
    (lift f g).component 1 (gen R M m) = g m := Piece.ext (lift_ι f g m)

end Lift

/-! ## Functoriality -/

variable {S N T P : Type*}
  [CommRing S] [AddCommGroup N] [Module S N] {f : R →+* S}
  [CommRing T] [AddCommGroup P] [Module T P] {f' : S →+* T}

section
local instance triple : RingHomCompTriple f (base S N).toRingHom
    ((base S N).toRingHom.comp f) := ⟨rfl⟩

def map (g : M →ₛₗ[f] N) : Hom (Exterior R M) (Exterior S N) :=
  lift ((base S N).toRingHom.comp f) ((genSL S N).comp g)

@[simp] lemma map_algebraMap (g : M →ₛₗ[f] N) (r : R) :
    (map g).f (algebraMap R _ r) = algebraMap S _ (f r) :=
  lift_algebraMap ((base S N).toRingHom.comp f) ((genSL S N).comp g) r

@[simp] lemma map_ι (g : M →ₛₗ[f] N) (m : M) :
    (map g).f (ι R m) = ι S (g m) :=
  lift_ι ((base S N).toRingHom.comp f) ((genSL S N).comp g) m

@[simp] lemma map_base (g : M →ₛₗ[f] N) (r : R) :
    (map g).f0 (base R M r) = base S N (f r) := Piece.ext (map_algebraMap g r)

@[simp] lemma map_gen (g : M →ₛₗ[f] N) (m : M) :
    (map g).component 1 (gen R M m) = gen S N (g m) := Piece.ext (map_ι g m)
end

lemma map_f_smul (g : M →ₛₗ[f] N) (r : R) (x : Exterior R M) :
    (map g).f (r • x) = f r • (map g).f x := by
  rw [Algebra.smul_def, map_mul, map_algebraMap, Algebra.smul_def]

def component (g : M →ₛₗ[f] N) (i : ℤ) :
    (Exterior R M).Piece i →ₛₗ[f] (Exterior S N).Piece i where
  __ := (map g).component i
  map_smul' r x := Piece.ext (map_f_smul g r x.val)

@[simp] lemma coe_component (g : M →ₛₗ[f] N) (i : ℤ) (x : (Exterior R M).Piece i) :
    (component g i x : Exterior S N) = (map g).f x := rfl

/-! ## Directness of the grading -/

@[elab_as_elim] lemma add_induction {p : Exterior R M → Prop} (x : Exterior R M)
    (mem : ∀ i x, x ∈ (Exterior R M).deg i → p x)
    (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  DirectSum.Decomposition.inductionOn (M := ExteriorAlgebra R M) (fun n => ⋀[R]^n M) (motive := p)
    (mem 0 0 (zero_mem _)) (fun {n} m => mem n m.val m.property) add x

/-! ## Surjectivity and isomorphisms -/

end Exterior
end OAI.NumberTheory.Transcendence.GA
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_CDGA_Ideal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.EpsRaw.instRing _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraCarrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instModulePiece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instSMulPiece
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_symm_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.imAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_zero _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_id _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_inc_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairHom_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairRing_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pair_eta _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pow _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_zero _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_base_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_deg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_mem _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul_piece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_component _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.genSL_apply _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_gen_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_mem _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_im _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_re _root_.OAI.NumberTheory.Transcendence.GA.Jet.coe_up _root_.OAI.NumberTheory.Transcendence.GA.Jet.im_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.re_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.δ_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# dg ideals and quotients

A `DGIdeal` is a sign-stable two-sided differential ideal in the total
ring; it need not be generated by homogeneous elements. Its quotient
`I.quot` is again a weakly graded CDGA, with surjective map `I.π` and
the ordinary universal property.

The degree-zero quotient identifies with the usual ring quotient by the
degree-zero ideal (`I.quotDeg0Equiv`). In fact in every degree we have
the additive quotient; images of different pieces may of course overlap.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.CDGA
variable {A B C : CDGA}

section

/-- Two-sided differential ideal, stable under parity. -/
structure DGIdeal (A : CDGA) extends AddSubgroup A where
  mul_mem_left' (a) {x} : x ∈ carrier → a * x ∈ carrier
  mul_mem_right' (a) {x} : x ∈ carrier → x * a ∈ carrier
  sign_mem' {x} : x ∈ carrier → A.sign x ∈ carrier
  d_mem' {x} : x ∈ carrier → A.d x ∈ carrier

namespace DGIdeal

lemma inj : Function.Injective (toAddSubgroup : A.DGIdeal → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

instance instSetLikeCarrier : SetLike A.DGIdeal A where
  coe I := I.carrier
  coe_injective := fun _ _ h => inj (SetLike.coe_injective h)

@[ext] lemma ext {I J : A.DGIdeal} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J := SetLike.ext h

section
variable (I : A.DGIdeal) {x : A}

lemma mul_mem_left (a : A) : x ∈ I → a * x ∈ I := I.mul_mem_left' a

lemma mul_mem_right (a : A) : x ∈ I → x * a ∈ I := I.mul_mem_right' a

lemma smul_mem (r : A.deg0) : x ∈ I → r • x ∈ I := I.mul_mem_left r

lemma sign_mem : x ∈ I → A.sign x ∈ I := I.sign_mem'

lemma d_mem : x ∈ I → A.d x ∈ I := I.d_mem'

@[simp] lemma sign_mem_iff : A.sign x ∈ I ↔ x ∈ I :=
  ⟨fun h => A.sign_sign x ▸ I.sign_mem h, I.sign_mem⟩

@[simp] lemma mem_addSubgroup : x ∈ I.toAddSubgroup ↔ x ∈ I := Iff.rfl

/-- Submodule in a degree. -/
def piece (i : ℤ) : Submodule A.deg0 (A.Piece i) where
  __ := I.toAddSubgroup.comap (A.incl i)
  smul_mem' a := I.smul_mem a

@[simp] lemma mem_piece {i} {x : A.Piece i} :
    x ∈ I.piece i ↔ (x : A) ∈ I := Iff.rfl

/-- Ideal of degree-zero elements. -/
def deg0 : Ideal A.deg0 := I.piece 0

@[simp] lemma mem_deg0 {x : A.deg0} : x ∈ I.deg0 ↔ (x : A) ∈ I := Iff.rfl

end

/-! ## Lattice -/

/-- A subgroup preserved by all operators preserving every dg ideal
is itself a dg ideal. -/
def ofStable (G : AddSubgroup A)
    (h : ∀ f : A →+ A, (∀ (I : A.DGIdeal), I.toAddSubgroup ≤ I.toAddSubgroup.comap f) →
        G ≤ G.comap f) : A.DGIdeal where
  toAddSubgroup := G
  mul_mem_left' a _ hx := h (.mulLeft a) (fun I => fun _ => I.mul_mem_left a) hx
  mul_mem_right' a _ hx := h (.mulRight a) (fun I => fun _ => I.mul_mem_right a) hx
  sign_mem' hx := h A.sign.toAddMonoidHom (fun I => fun _ => I.sign_mem) hx
  d_mem' hx := h A.d (fun I => fun _ => I.d_mem) hx

instance instTop : Top A.DGIdeal := ⟨ofStable ⊤ (by simp)⟩

instance instBot : Bot A.DGIdeal := ⟨ofStable ⊥ (fun _ _ => bot_le)⟩

instance instMin : Min A.DGIdeal where
  min I J := ofStable (I.toAddSubgroup ⊓ J.toAddSubgroup)
    (fun _ h _ hx => ⟨h I hx.1, h J hx.2⟩)

instance instInfSet : InfSet A.DGIdeal where
  sInf S := ofStable (⨅ I ∈ S, I.toAddSubgroup) (by
    intro f h x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_iInf]
    intro I
    rw [AddSubgroup.mem_iInf]
    exact fun hI => h I (AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp hx I) hI))

section
variable {I J : A.DGIdeal} {x : A}

@[simp] lemma mem_top : x ∈ (⊤ : A.DGIdeal) := trivial

@[simp] lemma mem_bot : x ∈ (⊥ : A.DGIdeal) ↔ x = 0 := Iff.rfl

@[simp] lemma mem_inf : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

@[simp] lemma mem_sInf {S : Set A.DGIdeal} : x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  show x ∈ (⨅ I ∈ S, I.toAddSubgroup) ↔ _
  simp [AddSubgroup.mem_iInf]

@[simp] lemma mem_iInf {ι : Sort*} {S : ι → A.DGIdeal} :
    x ∈ iInf S ↔ ∀ i, x ∈ S i := by simp [iInf]

end

/-! ## Preimage and kernel -/

end DGIdeal
end

/-! ## Quotient -/
end OAI.NumberTheory.Transcendence.CDGA
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_CDGA_Graded
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.EpsRaw.instRing _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraCarrier
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_symm_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.imAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_zero _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_id _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_inc_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairHom_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairRing_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pair_eta _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pow _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_zero _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_base_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_mem _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_component _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_gen_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_mem _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_im _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_re _root_.OAI.NumberTheory.Transcendence.GA.Jet.coe_up _root_.OAI.NumberTheory.Transcendence.GA.Jet.im_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.re_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.δ_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct sum grading

`A.Graded` means that our designated homogeneous subgroups sum directly
to the total ring. Equivalently they define a Mathlib graded ring.
`h.proj i` is projection via this structure.

`A.stupid i` is the subgroup spanned by degrees ≥ i, becoming a dg ideal
in the graded/nonnegative case. More generally we build graded dg ideals
by specifying subgroups of the pieces.

`A.Graded` is a predicate and is passed explicitly, so that no typeclass
lookup depends on the syntactic spelling of a composite CDGA.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence

namespace GA
variable {A B : GA} {i j : ℤ}

/-- Direct sum grading. -/
@[expose, implicit_reducible] def Graded (A : GA) : Prop :=
  DirectSum.IsInternal A.deg

section
namespace Graded

variable (h : A.Graded)

@[expose, implicit_reducible] def gradedRing : GradedRing A.deg where
  toDecomposition := h.chooseDecomposition _
  one_mem := A.one_mem
  mul_mem := @GA.mul_mem A

include h in
@[elab_as_elim] lemma induction {p : A → Prop} (x : A)
    (mem : ∀ i x, x ∈ A.deg i → p x)
    (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  letI := h.gradedRing
  DirectSum.Decomposition.inductionOn A.deg
    (mem 0 _ (zero_mem _)) (fun m => mem _ _ m.property) add x

/-- Canonical projection in the direct sum grading. -/
def proj (i : ℤ) : A →+ A :=
  letI := h.gradedRing
  GradedRing.proj A.deg i

lemma proj_eq (i : ℤ) :
    letI := h.gradedRing
    h.proj i = GradedRing.proj A.deg i := by
  rw [proj]

lemma proj_apply (i : ℤ) (x : A) :
    letI := h.gradedRing
    h.proj i x = (DirectSum.decompose A.deg x i : A) := by
  let := h.gradedRing
  rw [h.proj_eq]; exact GradedRing.proj_apply A.deg i x

@[simp] lemma proj_mem (i : ℤ) (x : A) : h.proj i x ∈ A.deg i := by
  rw [h.proj_apply]
  exact Subtype.property _

end Graded

/-! ## Detecting a grading and testing it downstairs -/

/-! ## Stupid filtration -/

end
end GA

namespace CDGA

section

variable {A : CDGA} {i : ℤ}

namespace DGIdeal

/-- Homogeneous dg ideal. -/
@[expose] def Homogeneous (I : A.DGIdeal) (h : A.Graded) : Prop :=
  ∀ ⦃x⦄, x ∈ I → ∀ i, h.proj i x ∈ I

end DGIdeal
end
end CDGA

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_Prelog
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pre-log structures

Root API for log differential forms. Multiplicative notation throughout.
`Prelog A` bundles a commutative monoid mapping to a given ring `A`.
`Prelog.IsLog` says units lift uniquely (no integrality assumptions implicit).
`Prelog.Hom P Q f` is a map over a given ring hom `f`; `.map` is the monoid map.

`PLRing`, `PLRing.Hom` are wrappers also bundling the ring component.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

/-- A pre-log structure on a ring. -/
structure Prelog (A : Type u) [CommRing A] where
  M : Type v
  [monoid : CommMonoid M]
  α : M →* A

attribute [instance] Prelog.monoid

namespace Prelog

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

@[ext]
structure Hom (P : Prelog A) (Q : Prelog B) (f : A →+* B) where
  map : P.M →* Q.M
  comm (m : P.M) : Q.α (map m) = f (P.α m)

attribute [simp] Hom.comm

/-- A log structure: every unit has a unique lift. -/
def IsLog (P : Prelog A) : Prop :=
  ∀ u : Aˣ, ∃! m : P.M, P.α m = u

namespace Hom

variable {P : Prelog A} {Q : Prelog B} {R : Prelog C}
variable {f : A →+* B} {g : B →+* C}

def id (P : Prelog A) : Hom P P (RingHom.id A) :=
  ⟨MonoidHom.id _, fun _ => rfl⟩

@[simp] lemma id_map (P : Prelog A) : (id P).map = MonoidHom.id _ := rfl

def comp (ψ : Hom Q R g) (φ : Hom P Q f) : Hom P R (g.comp f) :=
  ⟨ψ.map.comp φ.map, by intro; simp⟩

@[simp] lemma comp_map (ψ : Hom Q R g) (φ : Hom P Q f) :
    (ψ.comp φ).map = ψ.map.comp φ.map := rfl

def ofEq (φ : Hom P Q f) {f' : A →+* B} (h : f = f') : Hom P Q f' :=
  ⟨φ.map, h ▸ φ.comm⟩

@[simp] lemma ofEq_map (φ : Hom P Q f) {f' : A →+* B} (h : f = f') :
    (φ.ofEq h).map = φ.map := rfl

/-- Constructor of a pre-log hom from an underlying function into a submonoid prelog. -/
def ofInj (i : P.M → Q.M) (comm : ∀ m, Q.α (i m) = f (P.α m))
    (inj : Function.Injective Q.α) : Hom P Q f where
  map := {
    toFun := i
    map_one' := inj (by simp [comm])
    map_mul' := fun x y => inj (by simp [comm]) }
  comm := comm

@[simp] lemma ofInj_map_apply (i : P.M → Q.M) (comm inj) (x : P.M) :
    (ofInj (f := f) i comm inj).map x = i x := rfl

end Hom

namespace IsLog

variable {P : Prelog A} (h : P.IsLog)

include h in
lemma inj {x y : P.M} (hx : IsUnit (P.α x)) (e : P.α x = P.α y) : x = y :=
  (h hx.unit).unique hx.unit_spec.symm (e.symm.trans hx.unit_spec.symm)

/-- Unique lift of units. -/
def unit : Aˣ →* P.M where
  toFun u := (h u).exists.choose
  map_one' := (h 1).unique (h 1).exists.choose_spec (map_one _)
  map_mul' u v := (h (u*v)).unique (h (u*v)).exists.choose_spec (by
    rw [map_mul, (h u).exists.choose_spec, (h v).exists.choose_spec]; rfl)

@[simp] lemma α_unit (u : Aˣ) : P.α (h.unit u) = u := (h u).exists.choose_spec

lemma eq_unit {x : P.M} {u : Aˣ} (e : P.α x = u) : x = h.unit u :=
  (h u).unique e (h.α_unit u)

@[simp] lemma unit_of (x : P.M) (hx : IsUnit (P.α x)) : h.unit hx.unit = x :=
  (h.eq_unit hx.unit_spec.symm).symm

end IsLog

lemma Hom.map_unit {P : Prelog A} {Q : Prelog B} {f : A →+* B}
    (φ : Hom P Q f) (hp : P.IsLog) (hq : Q.IsLog) (u : Aˣ) :
    φ.map (hp.unit u) = hq.unit (Units.map f u) :=
  hq.eq_unit (by simp)

variable (A) in
/-- Initial pre-log structure. -/
abbrev triv : Prelog A where
  M := Unit
  α := 1

def trivHom (Q : Prelog B) (f : A →+* B) : Hom (triv A) Q f :=
  ⟨1, fun _ => by simp [triv]⟩

variable (A) in
/-- Units log structure. -/
abbrev units : Prelog A where
  M := Aˣ
  α := Units.coeHom A

@[simp] lemma units_α (u : Aˣ) : (units A).α u = u := rfl

variable (A) in
lemma units_isLog : (units A).IsLog :=
  fun u => ⟨u, rfl, fun _ h => Units.ext h⟩

def unitsHom {Q : Prelog B} (h : Q.IsLog) (f : A →+* B) : Hom (units A) Q f :=
  ⟨h.unit.comp (Units.map f), fun _ => h.α_unit _⟩

abbrev submonoid (S : Submonoid A) : Prelog A where
  M := S
  α := S.subtype

@[simp] lemma submonoid_α {S : Submonoid A} (x : S) : (submonoid S).α x = x := rfl

lemma submonoid_isLog {S : Submonoid A} (h : ∀ u : Aˣ, (u : A) ∈ S) :
    (submonoid S).IsLog :=
  fun u => ⟨⟨u, h u⟩, rfl, fun _ h' => Subtype.ext h'⟩

/-- Change rings (without logifying). -/
abbrev push (P : Prelog A) (f : A →+* B) : Prelog B where
  M := P.M
  α := (f : A →* B).comp P.α

def pushHom (P : Prelog A) (f : A →+* B) : Hom P (P.push f) f :=
  ⟨MonoidHom.id _, fun _ => rfl⟩

@[simp] lemma pushHom_map (P : Prelog A) (f : A →+* B) :
    (pushHom P f).map = MonoidHom.id _ := rfl

def Hom.push {P : Prelog A} {Q : Prelog B} {f : A →+* B} (φ : P.Hom Q f) :
    Hom (P.push f) Q (RingHom.id B) :=
  ⟨φ.map, φ.comm⟩

@[simp] lemma Hom.push_map {P : Prelog A} {Q : Prelog B} {f : A →+* B} (φ : P.Hom Q f) :
    φ.push.map = φ.map := rfl

end Prelog

/-- A pre-log ring. -/
structure PLRing where
  A : Type u
  [ring : CommRing A]
  log : Prelog.{u,v} A

attribute [instance] PLRing.ring

abbrev PLRing.M (P : PLRing) := P.log.M
abbrev PLRing.α (P : PLRing) := P.log.α

abbrev Prelog.bundle {A : Type*} [CommRing A] (P : Prelog A) : PLRing where
  A := A
  log := P

structure PLRing.Hom (P Q : PLRing) where
  ring : P.A →+* Q.A
  log : Prelog.Hom P.log Q.log ring

namespace PLRing.Hom

variable {P : PLRing} {Q : PLRing} {R : PLRing}

abbrev map (φ : P.Hom Q) : P.M →* Q.M := φ.log.map

lemma comm (φ : P.Hom Q) (x : P.M) : Q.α (φ.map x) = φ.ring (P.α x) := φ.log.comm x

@[ext]
lemma ext {φ ψ : P.Hom Q} (h : φ.ring = ψ.ring) (h' : φ.map = ψ.map) : φ = ψ := by
  cases φ; cases ψ; cases h; cases Prelog.Hom.ext h'; rfl

def id (P : PLRing) : P.Hom P :=
  ⟨RingHom.id _, Prelog.Hom.id _⟩

def comp (ψ : Q.Hom R) (φ : P.Hom Q) : P.Hom R :=
  ⟨ψ.ring.comp φ.ring, ψ.log.comp φ.log⟩

@[simp] lemma id_ring (P : PLRing) : (id P).ring = RingHom.id _ := rfl
@[simp] lemma id_map (P : PLRing) : (id P).map = MonoidHom.id _ := rfl

@[simp] lemma comp_ring (ψ : Q.Hom R) (φ : P.Hom Q) :
    (ψ.comp φ).ring = ψ.ring.comp φ.ring := rfl

@[simp] lemma comp_map (ψ : Q.Hom R) (φ : P.Hom Q) :
    (ψ.comp φ).map = ψ.map.comp φ.map := rfl

@[simp] lemma comp_id (φ : P.Hom Q) : φ.comp (id P) = φ := rfl
@[simp] lemma id_comp (φ : P.Hom Q) : (id Q).comp φ = φ := rfl

end PLRing.Hom

abbrev Prelog.Hom.bundle {A B : Type*} [CommRing A] [CommRing B]
    {P : Prelog A} {Q : Prelog B} {f : A →+* B} (φ : P.Hom Q f) :
    PLRing.Hom P.bundle Q.bundle := ⟨f, φ⟩

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_Assoc
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Associated log structure

`P.assoc` is initial among maps from `P` to log structures (also for maps
over varying rings). We give the explicit equation criterion
`assoc_eq` as well as a pushout elimination principle.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Prelog

open Function

variable {A B : Type*} [CommRing A] [CommRing B]
variable (P : Prelog A)
variable {N : Type*} [CommMonoid N]

def con : Con (P.M × Aˣ) where
  r p q := ∃ x y, IsUnit (P.α x) ∧ IsUnit (P.α y) ∧ p.1 * x = q.1 * y ∧
    (p.2 : A) * P.α y = (q.2 : A) * P.α x
  iseqv := {
    refl := fun _ => ⟨1, 1, by simp⟩
    symm := fun ⟨x,y,a,b,c,d⟩ => ⟨y,x,b,a,c.symm,d.symm⟩
    trans := by
      rintro p q r ⟨x,y,a,b,c,d⟩ ⟨u,v,h,k,e,s⟩
      refine ⟨x*u,y*v,by rw [map_mul]; exact a.mul h,by rw [map_mul]; exact b.mul k,?_,?_⟩
      · rw [← mul_assoc, c, mul_right_comm, e, mul_assoc, mul_comm v]
      · rw [map_mul, map_mul, ← mul_assoc, d, mul_right_comm, s, mul_assoc, mul_comm (P.α u)]
  }
  mul' := by
    rintro _ _ _ _ ⟨x,y,a,b,c,d⟩ ⟨u,v,h,k,e,s⟩
    refine ⟨x*u,y*v,by rw [map_mul]; exact a.mul h,by rw [map_mul]; exact b.mul k,?_,?_⟩
    · rw [Prod.fst_mul, Prod.fst_mul, mul_mul_mul_comm, c, e, mul_mul_mul_comm]
    · simp only [Prod.snd_mul, Units.val_mul, map_mul]
      rw [mul_mul_mul_comm, d, s, mul_mul_mul_comm]

def liftAux (f : P.M →* N) (g : Aˣ →* N)
    (h : ∀ x (u : Aˣ), P.α x = (u : A) → f x = g u) :
    P.con.Quotient →* N :=
  P.con.lift (f.coprod g) <| by
    rintro p q ⟨x,y,a,b,c,d⟩
    change f p.1 * g p.2 = f q.1 * g q.2
    have e : p.2 * b.unit = q.2 * a.unit := Units.ext (by simpa using d)
    -- p*x = q*y, s*y=t*x.
    apply ((Group.isUnit a.unit).map g).mul_left_inj.mp
    rw [mul_right_comm, ← h x _ a.unit_spec.symm, ← map_mul, c, map_mul, mul_assoc,
      h y _ b.unit_spec.symm, ← map_mul, mul_comm _ p.2, e, map_mul,
      ← h x _ a.unit_spec.symm, mul_assoc]

/-- Logification of a pre-log structure. -/
def assoc : Prelog A where
  M := P.con.Quotient
  α := P.liftAux P.α (Units.coeHom A) (fun _ _ h => h)

/-- The canonical map to the associated log structure. -/
def toAssoc : P.Hom P.assoc (RingHom.id A) where
  map := P.con.mk'.comp (MonoidHom.inl ..)
  comm x := show P.α x * 1 = P.α x from mul_one _

@[simp] lemma α_toAssoc (x) : P.assoc.α (P.toAssoc.map x) = P.α x :=
  P.toAssoc.comm x

def uMap : Aˣ →* P.assoc.M := P.con.mk'.comp (MonoidHom.inr ..)

lemma u_spec (u : Aˣ) : P.assoc.α (P.uMap u) = u :=
  show P.α 1 * (u : A) = u by rw [map_one, one_mul]

lemma assoc_isLog : P.assoc.IsLog := by
  intro u
  refine ⟨P.uMap u, P.u_spec u, ?_⟩
  rintro ⟨m,v⟩ e
  change P.α m * (v : A) = u at e
  have hm : IsUnit (P.α m) := v.isUnit.mul_right_iff.mp (e.symm ▸ u.isUnit)
  change P.con.mk' (m,v) = P.con.mk' (1,u)
  exact (Con.eq _).mpr ⟨1,m,by simpa [hm, mul_comm] using e⟩

lemma pair (m : P.M) (u : Aˣ) :
    P.toAssoc.map m * P.assoc_isLog.unit u = P.con.mk' (m,u) := by
  rw [← P.assoc_isLog.eq_unit (P.u_spec u)]
  change P.con.mk' (m,1) * P.con.mk' (1,u) = _
  rw [← map_mul]; simp

lemma assoc_surj (x : P.assoc.M) :
    ∃ m u, x = P.toAssoc.map m * P.assoc_isLog.unit u := by
  obtain ⟨m,u⟩ := x
  exact ⟨m,u,(P.pair ..).symm⟩

/-- Pushout elimination. -/
def assocLift (f : P.M →* N) (g : Aˣ →* N)
    (h : ∀ x (u : Aˣ), P.α x = u → f x = g u) :
    P.assoc.M →* N :=
  P.liftAux f g h

@[simp] lemma assocLift_toAssoc (f : P.M →* N) (g : Aˣ →* N) (h) (m) :
    P.assocLift f g h (P.toAssoc.map m) = f m :=
  show f m * g 1 = _ by rw [map_one, mul_one]

@[simp] lemma assocLift_unit (f : P.M →* N) (g : Aˣ →* N) (h) (u) :
    P.assocLift f g h (P.assoc_isLog.unit u) = g u := by
  rw [← P.assoc_isLog.eq_unit (P.u_spec u)]
  change f 1 * g u = _
  rw [map_one, one_mul]

section

variable {P} {Q : Prelog B} {f : A →+* B}

namespace Hom

def liftAssoc (φ : P.Hom Q f) (hq : Q.IsLog) : P.assoc.Hom Q f where
  map := P.assocLift φ.map (hq.unit.comp (Units.map f)) fun x u e =>
    hq.eq_unit (by simp [e])
  comm x := by
    obtain ⟨m,u,rfl⟩ := P.assoc_surj x
    simp

@[simp] lemma liftAssoc_toAssoc (φ : P.Hom Q f) (hq : Q.IsLog) (m) :
    (φ.liftAssoc hq).map (P.toAssoc.map m) = φ.map m :=
  by simp [liftAssoc]

lemma assoc_ext (hq : Q.IsLog) {φ ψ : P.assoc.Hom Q f}
    (h : ∀ m, φ.map (P.toAssoc.map m) = ψ.map (P.toAssoc.map m)) : φ = ψ := by
  ext x
  obtain ⟨m,u,rfl⟩ := P.assoc_surj x
  rw [map_mul, map_mul, h, φ.map_unit _ hq, ψ.map_unit _ hq]

def assoc (φ : P.Hom Q f) : P.assoc.Hom Q.assoc f :=
  (Q.toAssoc.comp φ).liftAssoc Q.assoc_isLog

@[simp] lemma assoc_toAssoc (φ : P.Hom Q f) (m) :
    φ.assoc.map (P.toAssoc.map m) = Q.toAssoc.map (φ.map m) :=
  liftAssoc_toAssoc ..

@[simp] lemma assoc_id (P : Prelog A) : (id P).assoc = id P.assoc :=
  assoc_ext (assoc_isLog _) (by simp)

end Hom

/-! ## Strict maps -/

namespace Hom

variable {C : Type*} [CommRing C] {R : Prelog C} {g : B →+* C}

def inv {P Q : Prelog A} (φ : P.Hom Q (RingHom.id A))
    (h : Bijective φ.map) : Q.Hom P (RingHom.id A) where
  map := (MulEquiv.ofBijective φ.map h).symm
  comm x := by
    let e := MulEquiv.ofBijective φ.map h
    change P.α (e.symm x) = Q.α x
    calc
      _ = Q.α (e (e.symm x)) := (φ.comm _).symm
      _ = _ := by rw [e.apply_symm_apply]

@[simp] lemma inv_apply {P Q : Prelog A} (φ : P.Hom Q (RingHom.id A))
    (h : Bijective φ.map) (m) : (φ.inv h).map (φ.map m) = m :=
  (MulEquiv.ofBijective φ.map h).symm_apply_apply m

@[simp] lemma apply_inv {P Q : Prelog A} (φ : P.Hom Q (RingHom.id A))
    (h : Bijective φ.map) (m) : φ.map ((φ.inv h).map m) = m :=
  (MulEquiv.ofBijective φ.map h).apply_symm_apply m

/-- Strictness: isomorphism on associated log structures after change of rings. -/
def IsStrict (φ : P.Hom Q f) : Prop := Bijective φ.push.assoc.map

def asPush (g : B →+* C) (τ : P.Hom R (g.comp f)) : (P.push f).Hom R g :=
  ⟨τ.map, τ.comm⟩

namespace IsStrict

variable {φ : P.Hom Q f}

lemma assoc_surj (h : φ.IsStrict) (x : Q.assoc.M) :
    ∃ m u, x = Q.toAssoc.map (φ.map m) * Q.assoc_isLog.unit u := by
  obtain ⟨y,rfl⟩ := h.2 x
  obtain ⟨m,u,rfl⟩ := (P.push f).assoc_surj y
  refine ⟨m,u,?_⟩
  rw [map_mul, assoc_toAssoc, map_unit _ _ Q.assoc_isLog]
  rfl

lemma ext (h : φ.IsStrict) (hr : R.IsLog) {ψ τ : Q.Hom R g}
    (e : ∀ m, ψ.map (φ.map m) = τ.map (φ.map m)) : ψ = τ := by
  ext x
  rw [← ψ.liftAssoc_toAssoc hr, ← τ.liftAssoc_toAssoc hr]
  obtain ⟨m,u,t⟩ := h.assoc_surj (Q.toAssoc.map x)
  rw [t, map_mul, map_mul, liftAssoc_toAssoc, liftAssoc_toAssoc, e,
    (ψ.liftAssoc hr).map_unit _ hr, (τ.liftAssoc hr).map_unit _ hr]

/-- Descent across a strict map. -/
def desc (h : φ.IsStrict) (hr : R.IsLog) (g : B →+* C) (τ : P.Hom R (g.comp f)) : Q.Hom R g :=
  ((τ.asPush g).liftAssoc hr).comp ((φ.push.assoc.inv h).comp Q.toAssoc)

@[simp] lemma desc_apply (h : φ.IsStrict) (hr : R.IsLog)
    (g : B →+* C) (τ : P.Hom R (g.comp f)) (m) :
    (h.desc hr g τ).map (φ.map m) = τ.map m := by
  change ((τ.asPush g).liftAssoc hr).map
    ((φ.push.assoc.inv h).map (Q.toAssoc.map (φ.push.map m))) = _
  erw [← assoc_toAssoc, inv_apply, liftAssoc_toAssoc]
  rfl

lemma criterion (inv : Q.Hom (P.push f).assoc (RingHom.id B))
    (s : ∀ m, inv.map (φ.map m) = (P.push f).toAssoc.map m)
    (e : ∀ ψ τ : Q.Hom Q.assoc (RingHom.id B),
      (∀ m, ψ.map (φ.map m) = τ.map (φ.map m)) → ψ = τ) :
    φ.IsStrict := by
  let i := inv.liftAssoc (assoc_isLog _)
  have a : i.comp φ.push.assoc = .id _ := by
    apply assoc_ext (assoc_isLog _)
    intro m
    change i.map (φ.push.assoc.map _) = _
    dsimp only [i]
    rw [assoc_toAssoc, liftAssoc_toAssoc]
    exact s _
  have b : φ.push.assoc.comp inv = Q.toAssoc := by
    apply e
    intro m
    change φ.push.assoc.map (inv.map _) = _
    rw [s, assoc_toAssoc]
    rfl
  have c : φ.push.assoc.comp i = .id _ := by
    apply assoc_ext (assoc_isLog _)
    intro m
    change φ.push.assoc.map (i.map _) = _
    dsimp only [i]
    rw [liftAssoc_toAssoc]
    exact congrArg (fun x => Hom.map x m) b
  have left : LeftInverse i.map φ.push.assoc.map :=
    fun m => congrArg (fun x => Hom.map x m) a
  have right : RightInverse i.map φ.push.assoc.map :=
    fun m => congrArg (fun x => Hom.map x m) c
  exact ⟨left.injective, right.surjective⟩

lemma comp {ψ : Q.Hom R g} (k : ψ.IsStrict) (h : φ.IsStrict) :
    (ψ.comp φ).IsStrict := by
  let τ := (P.push (g.comp f)).toAssoc.comp (P.pushHom (g.comp f))
  refine criterion (k.desc (assoc_isLog _) (RingHom.id C)
    (h.desc (assoc_isLog _) g τ)) ?_ ?_
  · intro m
    rw [comp_map, MonoidHom.comp_apply, desc_apply, desc_apply]
    rfl
  · intro r s e
    have v : r.comp ψ = s.comp ψ := h.ext (assoc_isLog _) e
    exact k.ext (assoc_isLog _) (fun x => congrArg (fun y => Hom.map y x) v)

lemma of_bijective (h : Bijective φ.map) : φ.IsStrict := by
  refine criterion ((P.push f).toAssoc.comp (φ.push.inv h)) ?_ ?_
  · intro m
    change (P.push f).toAssoc.map ((φ.push.inv h).map (φ.push.map m)) = _
    erw [inv_apply]
  · intro _ _ e
    ext x
    obtain ⟨m,rfl⟩ := h.2 x
    exact e _

end IsStrict

end Hom

lemma toAssoc_strict (P : Prelog A) : P.toAssoc.IsStrict := by
  let τ := (P.push (RingHom.id A)).toAssoc.comp (P.pushHom _)
  exact .criterion (τ.liftAssoc (assoc_isLog _)) (τ.liftAssoc_toAssoc _) (fun _ _ =>
    Hom.assoc_ext (assoc_isLog _))

lemma pushHom_strict (P : Prelog A) (f : A →+* B) : (P.pushHom f).IsStrict :=
  .of_bijective bijective_id

end

end OAI.NumberTheory.Transcendence.Prelog
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_Diff
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.IsStrict.desc_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.apply_inv _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_id _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.inv_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.liftAssoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_unit _root_.OAI.NumberTheory.Transcendence.Prelog.α_toAssoc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Presentations for modules of differential forms

`Diff P`, for `P : Prelog A`, specifies what sort of differential forms
we are considering. In addition to the standard Kähler and log relations,
it can require:

* vanishing of d on specified scalars, and dlog on specified monoid elements;
* specified chain rules in finitely many variables (admitting symmetric
  second derivatives).

These suffice for relative, analytic, and PD situations, retaining
a simple generators-and-relations description and enabling one construction
of the de Rham complex. The presentation need not be saturated.

`D.Omega` is the actual `A`-module. Its universal property, in semilinear form,
is `IsDeriv.lift` and `omega_ext`.
Functoriality: `D.Allows E φ` is the condition that a pre-log ring map
`φ` respects the relations (in the resulting module); it gives `.omegaMap`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

section

variable {A : Type*} [CommRing A]

/-- Extra relations for a theory of differential forms. -/
@[ext]
structure Diff (P : Prelog A) where
  const : A → Prop
  logConst : P.M → Prop
  /-- Impose `d u = ∑ du i • d (x i)`. -/
  chain (n : ℕ) (u : A) (x du : Fin n → A) : Prop
  dd {n u x du} : chain n u x du →
    ∃ h : Fin n → Fin n → A, (∀ i j, h i j = h j i) ∧ ∀ i, chain n (du i) x (h i)

end

namespace Diff

variable {A : Type u} [CommRing A] {P : Prelog.{u,v} A}
variable {B C : Type*} [CommRing B] [CommRing C] {f : A →+* B}
variable {N : Type*} [AddCommGroup N] [Module B N]
variable (D : Diff P)

structure IsDeriv (f : A →+* B) (δ : A → N) (τ : P.M → N) : Prop where
  add (x y) : δ (x+y) = δ x + δ y
  mul (x y) : δ (x*y) = f x • δ y + f y • δ x
  log_mul (x y) : τ (x*y) = τ x + τ y
  α (x) : δ (P.α x) = f (P.α x) • τ x
  const {x} : D.const x → δ x = 0
  logConst {x} : D.logConst x → τ x = 0
  chain {n u x du} : D.chain n u x du → δ u = ∑ i, f (du i) • δ (x i)

/- Module presentation -/
variable (P) in
abbrev Free := A ⊕ P.M →₀ A

def X (x : A) : Free P := Finsupp.single (.inl x) 1
def L (x : P.M) : Free P := Finsupp.single (.inr x) 1

inductive Rel : Free P → Free P → Prop
  | add (x y) : Rel (X (x+y)) (X x + X y)
  | mul (x y) : Rel (X (x*y)) (x • X y + y • X x)
  | log_mul (x y) : Rel (L (x*y)) (L x + L y)
  | alpha (x) : Rel (X (P.α x)) (P.α x • L x)
  | const {x} (h : D.const x) : Rel (X x) 0
  | logConst {x} (h : D.logConst x) : Rel (L x) 0
  | chain {n u x du} (h : D.chain n u x du) : Rel (X u) (∑ i, du i • X (x i))

def submodule : Submodule A (Free P) :=
  Submodule.span A {z | ∃ x y, D.Rel x y ∧ z = x - y}

lemma criterion (g : Free P →ₛₗ[f] N) :
    D.submodule ≤ g.ker ↔ D.IsDeriv f (fun x => g (X x)) (fun x => g (L x)) := by
  simp only [submodule, Submodule.span_le, Set.subset_def, Set.mem_ofPred, forall_exists_index,
    and_imp, SetLike.mem_coe, LinearMap.mem_ker]
  constructor
  · intro h
    have t {x y} (r : D.Rel x y) : g x = g y := by rw [← sub_eq_zero, ← map_sub]; exact h _ _ _ r rfl
    exact {
      add _ _ := by rw [t (.add ..), map_add]
      mul _ _ := by rw [t (.mul ..), map_add, g.map_smulₛₗ, g.map_smulₛₗ]
      log_mul _ _ := by rw [t (.log_mul ..), map_add]
      α _ := by rw [t (.alpha ..), g.map_smulₛₗ]
      const a := (t (.const a)).trans (map_zero _)
      logConst a := (t (.logConst a)).trans (map_zero _)
      chain a := by rw [t (.chain a), map_sum]; simp only [g.map_smulₛₗ]
    }
  · rintro h _ x y r rfl
    rw [map_sub, sub_eq_zero]
    cases r <;> simp only [map_add, g.map_smulₛₗ, map_zero, map_sum]
    · exact h.add _ _
    · exact h.mul _ _
    · exact h.log_mul _ _
    · exact h.α _
    case const a => exact h.const a
    case logConst a => exact h.logConst a
    case chain a => exact h.chain a

/- Packaging trick to have an abstract type and instances in the public interface. -/
structure OmegaPack (A : Type*) [CommRing A] where
  carrier : Type v
  [add : AddCommGroup carrier]
  [smul : Module A carrier]

def omegaPack : OmegaPack A where
  carrier := Free P ⧸ D.submodule

/-- Module of differential forms. -/
@[expose] def Omega : Type (max u v) := D.omegaPack.carrier

instance instAddCommGroupOmega : AddCommGroup D.Omega := D.omegaPack.add

instance instModuleOmega : Module A D.Omega := D.omegaPack.smul

def proj : Free P →ₗ[A] D.Omega := D.submodule.mkQ

lemma proj_isDeriv :
    D.IsDeriv (RingHom.id A) (fun x => D.proj (X x)) (fun x => D.proj (L x)) :=
  (D.criterion D.proj).mp (le_of_eq D.submodule.ker_mkQ.symm)

def dx : A →+ D.Omega :=
  AddMonoidHom.mk' (fun x => D.proj (X x)) D.proj_isDeriv.add

def dlog (x : P.M) : D.Omega := D.proj (L x)

lemma isDeriv : D.IsDeriv (RingHom.id A) D.dx D.dlog := D.proj_isDeriv

variable {D} {δ : A → N} {τ : P.M → N}
def freeLift (f : A →+* B) (δ : A → N) (τ : P.M → N) : Free P →ₛₗ[f] N :=
  Finsupp.lsum ℕ fun i => {
    toFun := fun a => f a • Sum.elim δ τ i
    map_add' := by intros; rw [map_add, add_smul]
    map_smul' := by intros; rw [smul_eq_mul, map_mul, mul_smul] }

lemma freeLift_X (x) : freeLift f δ τ (X x) = δ x := by
  rw [freeLift, X, Finsupp.lsum_single]; simp

lemma freeLift_L (x) : freeLift f δ τ (L x) = τ x := by
  rw [freeLift, L, Finsupp.lsum_single]; simp

def IsDeriv.lift (h : D.IsDeriv f δ τ) : D.Omega →ₛₗ[f] N :=
  D.submodule.liftQ (freeLift f δ τ) <| (D.criterion _).mpr <| by
    simpa only [freeLift_X, freeLift_L]

@[simp] lemma IsDeriv.lift_dx (h : D.IsDeriv f δ τ) (x) :
    h.lift (D.dx x) = δ x :=
  freeLift_X (f := f) (τ := τ) x

@[simp] lemma IsDeriv.lift_dlog (h : D.IsDeriv f δ τ) (x) :
    h.lift (D.dlog x) = τ x :=
  freeLift_L (f := f) (δ := δ) x
section

@[elab_as_elim]
lemma omega_induction {p : D.Omega → Prop} (w : D.Omega)
    (dx : ∀ x, p (D.dx x)) (dlog : ∀ x, p (D.dlog x))
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : A) x, p x → p (a • x)) : p w := by
  have surj : Function.Surjective D.proj := D.submodule.mkQ_surjective
  obtain ⟨w, rfl⟩ := surj w
  induction w using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using dx 0
  | add _ _ h k => rw [map_add]; exact add _ _ h k
  | single i a =>
    rw [← Finsupp.smul_single_one, map_smul]
    apply smul
    cases i
    case inl x => exact dx x
    case inr x => exact dlog x

lemma omega_ext {g g' : D.Omega →ₛₗ[f] N}
    (dx : ∀ x, g (D.dx x) = g' (D.dx x))
    (dlog : ∀ x, g (D.dlog x) = g' (D.dlog x)) : g = g' := by
  refine LinearMap.ext fun w => omega_induction w dx dlog ?_ ?_
  · intro _ _ h k; rw [map_add, map_add, h, k]
  · intro _ _ h; rw [g.map_smulₛₗ, g'.map_smulₛₗ, h]

namespace IsDeriv

variable (h : D.IsDeriv f δ τ)

include h

lemma one : δ 1 = 0 := by simpa using h.mul 1 1

lemma log_one : τ 1 = 0 := by simpa using h.log_mul 1 1

lemma map {N' : Type*} [AddCommGroup N'] [Module C N'] {g : B →+* C} (l : N →ₛₗ[g] N') :
    D.IsDeriv (g.comp f) (fun x => l (δ x)) (fun x => l (τ x)) where
  add _ _ := by rw [h.add, map_add]
  mul _ _ := by rw [h.mul, map_add, l.map_smulₛₗ, l.map_smulₛₗ]; rfl
  log_mul _ _ := by rw [h.log_mul, map_add]
  α _ := by rw [h.α, l.map_smulₛₗ]; rfl
  const a := by rw [h.const a, map_zero]
  logConst a := by rw [h.logConst a, map_zero]
  chain a := by rw [h.chain a, map_sum]; simp only [l.map_smulₛₗ, RingHom.comp_apply]

end IsDeriv

variable (D)

@[simp] lemma dx_one : D.dx 1 = 0 := D.isDeriv.one

lemma dx_mul (x y) : D.dx (x*y) = x • D.dx y + y • D.dx x :=
  D.isDeriv.mul ..

lemma dlog_mul (x y) : D.dlog (x*y) = D.dlog x + D.dlog y :=
  D.isDeriv.log_mul ..

@[simp] lemma dlog_one : D.dlog 1 = 0 := D.isDeriv.log_one

lemma dx_α (x) : D.dx (P.α x) = P.α x • D.dlog x := D.isDeriv.α ..

lemma dx_chain {n u x du} (a : D.chain n u x du) :
    D.dx u = ∑ i, du i • D.dx (x i) :=
  D.isDeriv.chain a

lemma dx_const {x} (a : D.const x) : D.dx x = 0 := D.isDeriv.const a

lemma dlog_const {x} (a : D.logConst x) : D.dlog x = 0 := D.isDeriv.logConst a

variable {Q : Prelog B} {R : Prelog C} {g : B →+* C}

/-- The given hom respects the relations. -/
structure Allows (E : Diff Q) (φ : P.Hom Q f) : Prop where
  const {x} : D.const x → E.dx (f x) = 0
  logConst {x} : D.logConst x → E.dlog (φ.map x) = 0
  chain {n u x du} : D.chain n u x du → E.dx (f u) = ∑ i, f (du i) • E.dx (f (x i))

variable {D} {E : Diff Q} {φ : P.Hom Q f} {F : Diff R} {ψ : Q.Hom R g}

namespace Allows

lemma isDeriv (h : D.Allows E φ) :
    D.IsDeriv f (fun x => E.dx (f x)) (fun x => E.dlog (φ.map x)) where
  add _ _ := by rw [map_add, map_add]
  mul _ _ := by rw [map_mul, dx_mul]
  log_mul _ _ := by rw [map_mul, dlog_mul]
  α _ := by rw [← φ.comm, dx_α]
  const := h.const
  logConst := h.logConst
  chain := h.chain

def omegaMap (h : D.Allows E φ) : D.Omega →ₛₗ[f] E.Omega := h.isDeriv.lift

@[simp] lemma omegaMap_dx (h : D.Allows E φ) (x) :
    h.omegaMap (D.dx x) = E.dx (f x) :=
  h.isDeriv.lift_dx x

@[simp] lemma omegaMap_dlog (h : D.Allows E φ) (x) :
    h.omegaMap (D.dlog x) = E.dlog (φ.map x) :=
  h.isDeriv.lift_dlog x

lemma of_raw
    (c : ∀ x, D.const x → E.const (f x))
    (l : ∀ x, D.logConst x → E.logConst (φ.map x))
    (ch : ∀ n u x du, D.chain n u x du → E.chain n (f u) (f ∘ x) (f ∘ du)) :
    D.Allows E φ where
  const a := E.dx_const (c _ a)
  logConst a := E.dlog_const (l _ a)
  chain a := E.dx_chain (ch _ _ _ _ a)

end Allows

/-! ## Basic presentations -/

/-- Just constants, no chain rules. -/
def constants (P : Prelog A) (c : A → Prop) (l : P.M → Prop) : Diff P where
  const := c
  logConst := l
  chain _ _ _ _ := False
  dd h := h.elim

/-- Differentials over a base ring. -/
def «over» (Q : Prelog B) (f : A →+* B) : Diff Q :=
  constants Q (Set.range f) (fun _ => False)

/-- Relative pre-log differentials. -/
def rel (φ : P.Hom Q f) : Diff Q :=
  constants Q (Set.range f) (Set.range φ.map)

@[simp] lemma over_dx (Q : Prelog B) (f : A →+* B) (x) :
    («over» Q f).dx (f x) = 0 :=
  dx_const _ ⟨x,rfl⟩

@[simp] lemma rel_dx (φ : P.Hom Q f) (x) :
    (rel φ).dx (f x) = 0 :=
  dx_const _ ⟨x,rfl⟩

@[simp] lemma rel_dlog (φ : P.Hom Q f) (x) :
    (rel φ).dlog (φ.map x) = 0 :=
  dlog_const _ ⟨x,rfl⟩

end

end Diff

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Frob_LiftChart
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recognizing log lift coordinates

* Strict base change with the target a localization of the tensor product.
* Strict maps with no coordinates (étale).
* Passing from ring coordinates to log coordinates when the base log structure
  is trivial and a free chart is given on the target.
-/

section
noncomputable section

universe w

namespace RingHom

variable {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*}

/-- Full chart testing against elementwise nil thickenings. -/
structure NilCoord (f : A →+* B) (z : ι → B) : Prop where
  lift {T S : Type w} [CommRing T] [CommRing S] {g : T →+* S}
      (hs : Function.Surjective g) (hn : ∀ a, g a = 0 → IsNilpotent a)
      {a : A →+* T} {b : B →+* S} (he : g.comp a = b.comp f)
      (t : ι → T) (ht : ∀ i, g (t i) = b (z i)) :
      ∃ c : B →+* T, g.comp c = b ∧ c.comp f = a ∧ ∀ i, c (z i) = t i
  ext {T S : Type w} [CommRing T] [CommRing S] {g : T →+* S}
      (hs : Function.Surjective g) (hn : ∀ a, g a = 0 → IsNilpotent a)
      {a b : B →+* T} (he : g.comp a = g.comp b)
      (h : a.comp f = b.comp f) (hz : ∀ i, a (z i) = b (z i)) :
      a = b

end RingHom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Ideal_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stalks of ideal sheaves
* `Scheme.IdealSheafData.map_germOs_ideal`: on affine opens the stalk is
  obtained by extending the ideal of sections.
* `le_iff_stalk`: stalks detect inclusion of ideals (in particular equality).
* `ofStalk` constructor from locally presented stalks of ideals.
* Formula `stalk_comap` for stalks of pullbacks. Kernel formulas.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme

universe u
variable {X Y : Scheme.{u}}

open IdealSheafData

namespace IdealSheafData

variable (I : Y.IdealSheafData) (f : X ⟶ Y)

lemma comap_eq_bot_iff : I.comap f = ⊥ ↔ I ≤ f.ker := by
  rw [← le_bot_iff, ← le_map_iff_comap_le, map_bot]

end IdealSheafData

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_RingDefs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local coordinates, ring definitions

AG foundation. Parameters in the smooth sense (not necessarily vanishing).
The coordinates need not be global coordinates: the map to affine space
is required to be formally smooth (formally étale for a full chart).
-/

section
noncomputable section

open scoped TensorProduct
open scoped KaehlerDifferential

namespace RingHom

variable {R A : Type*} [CommRing R] [CommRing A] {ι : Type*}

/-- Relative dimension, for formally smooth essentially finite type maps to a local ring.
Only intended in settings with a well-defined rank. -/
def rdim (f : R →+* A) : ℕ :=
  letI := f.toAlgebra
  Module.finrank A Ω[A⁄R]

end RingHom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Basic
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

variable {ι κ : Type*}

section affine

variable {U : Y.Opens} {V : X.Opens}

lemma exists_affine_pair_nhds (f : X ⟶ Y) (x : X) :
    ∃ (U : Y.Opens) (V : X.Opens), IsAffineOpen U ∧ IsAffineOpen V ∧
      V ≤ f ⁻¹ᵁ U ∧ x ∈ V := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨V, hV, hxV, e⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ f ⁻¹ᵁ U from hx)
  exact ⟨U, V, hU, hV, e, hxV⟩

end affine

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_RingTangentDefs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative tangent vectors for rings

A spelling of `Derivation` with explicit ring maps. Works at arbitrary
ring-valued points. We'll use it in particular on stalks.
-/

section
noncomputable section

namespace RingHom

variable {R A k : Type*} [CommRing R] [CommRing A] [CommRing k]

/-- The `k`-module of relative tangent vectors for `f` at `x`. -/
def Tangent (f : R →+* A) (x : A →+* k) :=
  letI := f.toAlgebra
  letI := x.toAlgebra
  letI := (x.comp f).toAlgebra
  Derivation R A k

namespace Tangent

variable {f : R →+* A} {x : A →+* k}

instance instFunLike : FunLike (f.Tangent x) A k := by unfold Tangent; infer_instance
instance instAddMonoidHomClass : AddMonoidHomClass (f.Tangent x) A k := by unfold Tangent; infer_instance
instance instAddCommGroup : AddCommGroup (f.Tangent x) := by unfold Tangent; infer_instance
instance instModule : Module k (f.Tangent x) := by
  letI := f.toAlgebra
  letI := x.toAlgebra
  letI := (x.comp f).toAlgebra
  change Module k (Derivation R A k)
  infer_instance

@[ext]
lemma ext {u v : f.Tangent x} (h : ∀ a, u a = v a) : u = v :=
  DFunLike.ext _ _ h

variable (v w : f.Tangent x)

@[simp] lemma zero_apply (a : A) : (0 : f.Tangent x) a = 0 := rfl
@[simp] lemma add_apply (a : A) : (v + w) a = v a + w a := rfl
@[simp] lemma neg_apply (a : A) : (-v) a = -v a := rfl
@[simp] lemma sub_apply (a : A) : (v - w) a = v a - w a := rfl
@[simp] lemma smul_apply (c : k) (a : A) : (c • v) a = c * v a := rfl

@[simp]
lemma base (r : R) : v (f r) = 0 := by
  let := f.toAlgebra
  let := x.toAlgebra
  let := (x.comp f).toAlgebra
  change Derivation R A k at v
  exact Derivation.map_algebraMap v r

lemma leibniz (a b : A) : v (a * b) = x a * v b + x b * v a := by
  let := f.toAlgebra
  let := x.toAlgebra
  let := (x.comp f).toAlgebra
  change Derivation R A k at v
  exact Derivation.leibniz v a b

@[simp]
lemma one : v 1 = 0 := by simpa using v.base 1

def mk (g : A → k) (add : ∀ a b, g (a + b) = g a + g b)
    (mul : ∀ a b, g (a * b) = x a * g b + x b * g a) (base : ∀ r, g (f r) = 0) :
    f.Tangent x := by
  letI := f.toAlgebra
  letI := x.toAlgebra
  letI := (x.comp f).toAlgebra
  change Derivation R A k
  exact
    { toFun := g
      map_add' := add
      map_smul' := fun r a ↦ show g (f r * a) = x (f r) * g a by
        rw [mul, base, mul_zero, add_zero]
      leibniz' := mul
      map_one_eq_zero' := show g 1 = 0 by simpa using base 1 }

@[simp]
lemma mk_apply (g add mul base) (a : A) : (mk g add mul base : f.Tangent x) a = g a := rfl

def eval (a : A) : f.Tangent x →ₗ[k] k where
  toFun v := v a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma eval_apply (a : A) : eval a v = v a := rfl

variable (f x) in
def evalPi {ι : Type*} (z : ι → A) : f.Tangent x →ₗ[k] (ι → k) where
  toFun v i := v (z i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma evalPi_apply {ι : Type*} (z : ι → A) (i : ι) : evalPi f x z v i = v (z i) := rfl

@[simp]
lemma sum_apply {ι : Type*} (s : Finset ι) (g : ι → f.Tangent x) (a : A) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a :=
  map_sum (eval a) _ _

section

variable [Algebra R A] [Algebra A k] [Algebra R k] [IsScalarTower R A k]

variable (R A k) in
def derivationEquiv :
    (algebraMap R A).Tangent (algebraMap A k) ≃ₗ[k] Derivation R A k where
  toFun v :=
    { toFun := v
      map_add' := map_add v
      map_smul' := fun r a ↦ by
        rw [Algebra.smul_def, leibniz, base, mul_zero, add_zero]
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply R A k]
      leibniz' := fun a b ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]; exact v.leibniz ..
      map_one_eq_zero' := v.one }
  invFun D := mk D (map_add D)
    (fun a b ↦ by simpa only [Algebra.smul_def] using D.leibniz a b) D.map_algebraMap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma derivationEquiv_apply (v) (a : A) : derivationEquiv R A k v a = v a := rfl

@[simp]
lemma derivationEquiv_symm_apply (D) (a : A) : (derivationEquiv R A k).symm D a = D a := rfl

end

variable {ℓ : Type*} [CommRing ℓ]

/-- Map tangent vectors along change of coefficients. -/
def map (e : k →+* ℓ) : f.Tangent x →ₛₗ[e] f.Tangent (e.comp x) where
  toFun v := mk (e ∘ v) (by simp) (by simp [leibniz]) (by simp)
  map_add' u v := ext fun a ↦ map_add e (u a) (v a)
  map_smul' c u := ext fun a ↦ map_mul e c (u a)

@[simp]
lemma map_apply (e : k →+* ℓ) (a : A) : map e v a = e (v a) := rfl

variable {S B : Type*} [CommRing S] [CommRing B] {g : S →+* B} {y : B →+* k}

/-- Functoriality under morphisms. -/
def push (a : S →+* R) (b : B →+* A) (h : b.comp g = f.comp a)
    (he : x.comp b = y) : f.Tangent x →ₗ[k] g.Tangent y where
  toFun v := mk (v ∘ b) (by simp) (by simp [leibniz, ← he]) (fun s ↦ by
    change v (b (g s)) = _
    rw [show b (g s) = f (a s) from RingHom.congr_fun h _, base])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma push_apply (a b) (h) (he) (c : B) :
    push (g := g) (y := y) a b h he v c = v (b c) := rfl

end RingHom.Tangent
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_RingTangent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two descriptions of relative tangent vectors

Lifts to dual numbers, and the dual of the module of differentials
at the given point. Consequences including finite dimensionality and
compatibility with field extension in the essentially finite type case.
-/

section
noncomputable section

open Function

variable {R A k ℓ : Type*} [CommRing R] [CommRing A] [CommRing k] [CommRing ℓ]

section dualNumbers

open scoped DualNumber
open TrivSqZeroExt

namespace DualNumber

/-- Reduction modulo ε. -/
def red (k : Type*) [CommRing k] : k[ε] →+* k :=
  (fstHom k k k).toRingHom

@[simp] lemma red_algebraMap (a : k) : red k (algebraMap k k[ε] a) = a :=
  (fstHom k k k).commutes _

lemma red_surjective : Surjective (red k) :=
  fun x ↦ ⟨_, red_algebraMap x⟩

lemma red_nilpotent : IsNilpotent (RingHom.ker (red k)) :=
  ⟨2, TrivSqZeroExt.kerIdeal_sq k k⟩

def mapCoeff (e : k →+* ℓ) : k[ε] →+* ℓ[ε] where
  toFun a := ⟨e (fst a), e (snd a)⟩
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp <;> rfl
  map_one' := by ext <;> simp
  map_mul' := by intros; ext <;> simp <;> rfl

@[simp] lemma fst_mapCoeff (e : k →+* ℓ) (a : k[ε]) :
    fst (mapCoeff e a) = e (fst a) := rfl
@[simp] lemma snd_mapCoeff (e : k →+* ℓ) (a : k[ε]) :
    snd (mapCoeff e a) = e (snd a) := rfl

@[simp] lemma fst_self_algebraMap (a : k) : fst (algebraMap k k[ε] a) = a := rfl
@[simp] lemma snd_self_algebraMap (a : k) : snd (algebraMap k k[ε] a) = 0 := rfl

end DualNumber

namespace RingHom

variable {f : R →+* A} {x : A →+* k}

namespace Tangent

/-- The dual-numbers lift associated to a tangent vector. -/
def dualHom (v : f.Tangent x) : A →+* k[ε] where
  toFun a := ⟨x a, v a⟩
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp <;> rfl
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · exact map_mul x a b
    · change v (a * b) = x a * v b + v a * x b
      rw [leibniz, mul_comm (v a)]

variable (v : f.Tangent x)

@[simp] lemma fst_dualHom (a : A) : TrivSqZeroExt.fst (v.dualHom a) = x a := rfl
@[simp] lemma snd_dualHom (a : A) : TrivSqZeroExt.snd (v.dualHom a) = v a := rfl

lemma red_comp_dualHom : (DualNumber.red k).comp v.dualHom = x := RingHom.ext fun _ ↦ rfl

lemma dualHom_comp : v.dualHom.comp f = (algebraMap k _).comp (x.comp f) := by
  ext <;> simp

lemma dualHom_injective : Injective (dualHom : f.Tangent x → _) :=
  fun _ _ h ↦ ext fun a ↦ congrArg TrivSqZeroExt.snd (RingHom.congr_fun h a)

lemma exists_dualHom (g : A →+* k[ε]) (hg : (DualNumber.red k).comp g = x)
    (h : g.comp f = (algebraMap k _).comp (x.comp f)) :
    ∃ v : f.Tangent x, v.dualHom = g := by
  have h1 (a) : TrivSqZeroExt.fst (g a) = x a := RingHom.congr_fun hg _
  have h2 (r) : g (f r) = algebraMap k _ (x (f r)) := RingHom.congr_fun h _
  refine ⟨mk (fun a ↦ TrivSqZeroExt.snd (g a)) (by simp) (by simp [h1, mul_comm]) (by simp [h2]), ?_⟩
  ext <;> simp [h1]

end Tangent

end RingHom

end dualNumbers

open scoped KaehlerDifferential TensorProduct

namespace RingHom.Tangent

section Kaehler

variable [Algebra R A] [Algebra A k]

variable (R A k) in
/-- A tangent vector pairs with differentials. -/
def cotangentEquiv :
    (Ω[A⁄R] →ₗ[A] k) ≃ₗ[k] (algebraMap R A).Tangent (algebraMap A k) := by
  letI : Algebra R k := ((algebraMap A k).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A k := .of_algebraMap_eq' rfl
  let e := KaehlerDifferential.linearMapEquivDerivation R A (M := k)
  let e' : (Ω[A⁄R] →ₗ[A] k) ≃ₗ[k] Derivation R A k :=
    { e with
      map_smul' := fun c D ↦ Derivation.ext fun a ↦ rfl }
  exact e'.trans (derivationEquiv R A k).symm

lemma cotangentEquiv_apply (φ : Ω[A⁄R] →ₗ[A] k) (a : A) :
    cotangentEquiv R A k φ a = φ (KaehlerDifferential.D R A a) := rfl

variable (R A k) in
/-- Tangent vectors are dual to the fiber of the module of differentials. -/
def dualEquiv :
    Module.Dual k (k ⊗[A] Ω[A⁄R]) ≃ₗ[k] (algebraMap R A).Tangent (algebraMap A k) :=
  (LinearMap.liftBaseChangeEquiv k).symm.trans (cotangentEquiv R A k)

end Kaehler

end RingHom.Tangent
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_RingCriterion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Differential criteria for formal coordinates

Partial coordinates (over a formally smooth map) iff the differentials are
split independent; full charts iff basis. In particular existence of
charts in the essentially finite type smooth local case.
-/

section
noncomputable section

open Function KaehlerDifferential
open scoped TensorProduct

universe u v w

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
  {ι κ : Type*} {f : R →+* A} {z : ι → A}

namespace RingHom
open Module

section Local

variable [IsLocalRing A]

open IsLocalRing
local notation "k" => ResidueField A

variable [Algebra R A] [Algebra.EssFiniteType R A]
    {K : Type*} [Field K] [Algebra A K] [IsLocalHom (algebraMap A K)]

/-- Nakayama in dual form. -/
lemma _root_.IsLocalRing.span_eq_top_of_dual_field {M : Type*}
    [AddCommGroup M] [Module A M] [Module.Finite A M] {v : ι → M}
    (h : ∀ l : M →ₗ[A] K, (∀ i, l (v i) = 0) → l = 0) :
    Submodule.span A (Set.range v) = ⊤ := by
  let N := Submodule.span A (Set.range v)
  rw [← Submodule.Quotient.subsingleton_iff, ← subsingleton_tensorProduct (R := A)]
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨x, rfl⟩ := ((TensorProduct.mk_surjective A (M ⧸ N) k
    Ideal.Quotient.mk_surjective).comp N.mkQ_surjective) x
  let b := Free.chooseBasis k (k ⊗[A] (M ⧸ N))
  apply b.repr.injective
  ext j
  let e : k →ₐ[A] K := ⟨ResidueField.lift (algebraMap A K), fun _ => rfl⟩
  have he := h (e.toLinearMap ∘ₗ ((b.coord j).restrictScalars A) ∘ₗ
    TensorProduct.mk A k _ 1 ∘ₗ N.mkQ) (fun i => by
      have : N.mkQ (v i) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr
        (Submodule.subset_span ⟨i, rfl⟩)
      simp only [LinearMap.comp_apply, this, map_zero])
  rw [map_zero, Finsupp.zero_apply]
  apply e.injective
  rw [map_zero]
  exact LinearMap.congr_fun he x

end Local

end RingHom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_NilLift
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extension to nil thickenings

Smooth coordinates lift along nil thickenings, not necessarily
nilpotent. Étale coordinates give uniqueness; in fact two lifts
agree as soon as their reductions agree modulo an ideal contained
in the Jacobson radical.

Finally, a global lifting result for étale morphisms through any
universal homeomorphism. The proof is topological: a section after
base change is open. Thus its image comes from an open downstairs;
this open is itself isomorphic to the base by Mathlib's results on
universal injectivity, unramified morphisms and flat monomorphisms.
-/

section
noncomputable section

namespace RingHom

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {f : R →+* A} {p : B →+* C} {ι : Type*} {z : ι → A}

open MvPolynomial

/-- A solution of a finite presentation modulo a kernel
descends modulo a finitely generated subideal. -/
lemma FinitePresentation.exists_lift_fg (fp : f.FinitePresentation)
    (surj : Function.Surjective p)
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f) :
    ∃ (I : Ideal B) (_ : I.FG) (g : B ⧸ I →+* C),
      g.comp (Ideal.Quotient.mk I) = p ∧
      ∃ b : A →+* B ⧸ I, g.comp b = a ∧ b.comp f = (Ideal.Quotient.mk I).comp r := by
  let := f.toAlgebra
  have : Algebra.FinitePresentation R A := fp
  obtain ⟨n, e, se, fg⟩ := Algebra.FinitePresentation.out (R := R) (A := A)
  let q := e.toRingHom
  have qf : q.comp MvPolynomial.C = f := e.comp_algebraMap
  choose v hv using fun i ↦ surj (a (q (X i)))
  let t := eval₂Hom r v
  have tf : t.comp MvPolynomial.C = r := eval₂Hom_comp_C ..
  have pt : p.comp t = a.comp q := by
    refine ringHom_ext' (by rw [RingHom.comp_assoc, RingHom.comp_assoc, qf, tf, h])
      fun i ↦ ?_
    simpa [t] using hv i
  let I := (ker q).map t
  have hi : I ≤ ker p := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    change (p.comp t) x = 0
    rw [pt, comp_apply, mem_ker.mp hx, map_zero]
  let k := Ideal.Quotient.mk I
  let g := Ideal.Quotient.lift I p (fun _ hx ↦ hi hx)
  have gk : g.comp k = p := rfl
  have hk : ker q ≤ ker (k.comp t) :=
    fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  let b := q.liftOfSurjective se ⟨k.comp t, hk⟩
  have bq : b.comp q = k.comp t := q.liftOfSurjective_comp ..
  refine ⟨I, Ideal.FG.map fg t, g, gk, b, (cancel_right (f := q) se).mp ?_, ?_⟩
  · rw [RingHom.comp_assoc, bq, ← RingHom.comp_assoc, gk, pt]
  · rw [← qf, ← RingHom.comp_assoc, bq, RingHom.comp_assoc, tf]

lemma local_of_nil (surj : Function.Surjective p) (hp : ker p ≤ nilradical B) :
    IsLocalHom p := by
  constructor
  intro x hx
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  obtain ⟨b, rfl⟩ := surj y
  have h : IsNilpotent (1 - x * b) :=
    mem_nilradical.mp (hp (by rw [mem_ker, map_sub, map_one, map_mul, hy, sub_self]))
  have hu : IsUnit (x * b) := by simpa using h.isUnit_one_sub
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  exact .of_mul_eq_one (b * c) (by rwa [← mul_assoc])

lemma localization_lift [Algebra R A] (M : Submonoid R) [IsLocalization M A]
    (surj : Function.Surjective p) (hp : ker p ≤ nilradical B)
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp (algebraMap R A)) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp (algebraMap R A) = r := by
  have := local_of_nil surj hp
  have hr (x : M) : IsUnit (r x) := by
    rw [← isUnit_map_iff p, ← comp_apply, h]
    exact (IsLocalization.map_units _ x).map a
  let b : A →+* B := IsLocalization.lift hr
  have hb : b.comp (algebraMap R A) = r := RingHom.ext (IsLocalization.lift_eq hr)
  exact ⟨b, IsLocalization.ringHom_ext M (by rw [RingHom.comp_assoc, hb, h]), hb⟩

end RingHom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_SchemeFrobenius
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absolute Frobenius of a scheme of characteristic p

Base map definitionally the identity; on sections and stalks is p-th power.
Hypothesis is that p is zero as a global section, works too on empty schemes.
Also packaged on `SchFT (ZMod p)`.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

namespace Scheme

/-- Ring power map using vanishing rather than CharP. -/
def powMapChar (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] (h : (p : R) = 0)
    (n : ℕ) : R →+* R where
  toFun x := x ^ p ^ n
  map_one' := one_pow _
  map_mul' x y := mul_pow _ _ _
  map_zero' := zero_pow (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)
  map_add' x y := by
    nontriviality R
    have := (CharP.charP_iff_prime_eq_zero (R := R) Fact.out).mpr h
    exact add_pow_char_pow _ _ _ _

theorem powMapChar_apply {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime]
    (h : (p : R) = 0) (n : ℕ) (r : R) : powMapChar R p h n r = r ^ p ^ n := rfl

variable (X : Scheme.{u})

theorem natCast_zero_app {p : ℕ} (h : (p : Γ(X, ⊤)) = 0) (U : X.Opens) :
    (p : Γ(X, U)) = 0 := by
  rw [← map_natCast (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom, h, map_zero]

variable (p : ℕ) [Fact p.Prime] (h : (p : Γ(X, ⊤)) = 0) (n : ℕ)

def iterateFrobeniusPsh (h : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    X.toPresheafedSpace ⟶ X.toPresheafedSpace where
  base := 𝟙 _
  c := {
    app U := CommRingCat.ofHom (powMapChar _ p (X.natCast_zero_app h U.unop) n)
    naturality U V i := by
      ext s
      exact (map_pow (X.presheaf.map i).hom s (p ^ n)).symm
  }

lemma iterateFrobeniusPsh_stalkMap (x : X) (a : X.presheaf.stalk x) :
    (X.iterateFrobeniusPsh p h n).stalkMap x a = (a ^ p ^ n : X.presheaf.stalk x) := by
  obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq a
  exact (PresheafedSpace.stalkMap_germ_apply (X.iterateFrobeniusPsh p h n) U x hU s).trans
    (map_pow (X.presheaf.germ U x hU).hom s _)

/-- Absolute Frobenius, `n` times iterated. -/
def iterateFrobenius (h : (p : Γ(X, ⊤)) = 0) (n : ℕ) : X ⟶ X :=
  ⟨⟨X.iterateFrobeniusPsh p h n, by
    intro x
    constructor
    intro a ha
    rw [show ((X.iterateFrobeniusPsh p h n).stalkMap x).hom a = _
      from X.iterateFrobeniusPsh_stalkMap p h n x a] at ha
    exact (isUnit_pow_iff (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)).mp ha⟩⟩

@[simp] lemma iterateFrobenius_apply (x : X) :
    X.iterateFrobenius p h n x = x := rfl

lemma iterateFrobenius_stalkMap (x : X) (a : X.presheaf.stalk x) :
    (X.iterateFrobenius p h n).stalkMap x a = (a ^ p ^ n : X.presheaf.stalk x) :=
  X.iterateFrobeniusPsh_stalkMap p h n x a

@[simp] lemma iterateFrobenius_zero : X.iterateFrobenius p h 0 = 𝟙 X := by
  refine Hom.ext rfl fun U => ?_
  erw [eqToHom_refl, op_id, X.presheaf.map_id, Category.comp_id]
  ext s
  change s ^ p ^ 0 = s
  rw [pow_zero, pow_one]

@[reassoc] lemma iterateFrobenius_naturality
    {X Y : Scheme.{u}} (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ)
    (f : X ⟶ Y) :
    f ≫ Y.iterateFrobenius p hY n = X.iterateFrobenius p hX n ≫ f := by
  refine Hom.ext rfl fun U => ?_
  erw [eqToHom_refl, op_id, X.presheaf.map_id, Category.comp_id]
  ext s
  exact map_pow (f.app U).hom s _

variable {R : Type u} [CommRing R]

/-- Absolute Frobenius of a scheme of characteristic p. -/
def frobenius (h : (p : Γ(X, ⊤)) = 0) : X ⟶ X :=
  X.iterateFrobenius p h 1

@[simp] lemma frobenius_apply (x : X) : X.frobenius p h x = x := rfl

lemma frobenius_stalkMap (x : X) (a : X.presheaf.stalk x) :
    (X.frobenius p h).stalkMap x a = (a ^ p : X.presheaf.stalk x) := by
  have := iterateFrobenius_stalkMap X p h 1 x a
  rw [pow_one] at this
  exact this

@[reassoc] lemma frobenius_naturality
    {X Y : Scheme.{u}} (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (f : X ⟶ Y) :
    f ≫ Y.frobenius p hY = X.frobenius p hX ≫ f :=
  iterateFrobenius_naturality p hX hY 1 f

end Scheme

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Frob_Scheme
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Log schemes and Frobenius

Geometric ingredients for crystalline operations:

* The coordinate hypothesis `LogSch.Hom.HasCoord`, its stability under strict base
  change, and recognition of local models via ordinary smooth coordinates. Includes
  affine charts, étaleness of separable extensions of fields and of usual étale maps.
* Absolute log Frobenius, also for family diagrams, and a relative version.
* `IsReduction`: strict closed reduction cut out by an ideal from an affine chart.
  We give descriptions via base change, stalk equations, topology, and lifting.
* `Crys.Base`: the affine log PD bases used for operations. Morphisms must respect
  the chart but strictness isn't required.

-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

universe w u v

open Scheme.IdealSheafData

lemma CategoryTheory.IsPullback.closed_ker {X Y Z W : Scheme.{u}}
    {f : X ⟶ Z} {i : Y ⟶ Z} {j : W ⟶ X} {g : W ⟶ Y}
    (sq : IsPullback j g f i) (hi : IsClosedImmersion i) :
    IsClosedImmersion j ∧ j.ker = i.ker.comap f := by
  rw [← sq.isoPullback_hom_fst]
  exact ⟨inferInstance, (Scheme.Hom.ker_comp_of_isIso ..).trans
    (ker_fst_of_isClosedImmersion i f)⟩
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Primitive_ValPair
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Valuation pairs

Building blocks of the primitive comparison theorem used to construct
p-adic periods in the proof of G and of V-period in paper 1.
A valuation pair consists of two comparable valuations of one algebraically
closed field. The more refined valuation will model a 'closed' specialization,
the other one marks a characteristic zero generization (not necessarily the
generic point of the valuation ring). Recording this mark allows a direct
primitive comparison for open varieties; it also supplies the strict
functoriality on Godement cochains needed for comparison applied to pairs.

This file defines valuation pairs and their points in the algebraic geometry
setting. It also collects some facts about arrows of schemes, in particular
finiteness properties needed to set up the site.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false in
lemma LocallyOfFinitePresentation.of_comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [hfg : LocallyOfFinitePresentation (f ≫ g)] [hg : LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f := by
  wlog h : IsAffine Z generalizing X Y Z
  · apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation)
        _ (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top Z))).mpr
    intro U
    have H := IsZariskiLocalAtTarget.restrict (P := @LocallyOfFinitePresentation) hfg U.1
    rw [morphismRestrict_comp] at H
    exact @this _ _ _ _ _ H
      (IsZariskiLocalAtTarget.restrict (P := @LocallyOfFiniteType) hg U.1)
      inferInstance
  constructor
  intro U hU V hV e
  have hZ : IsAffineOpen (⊤ : Z.Opens) := isAffineOpen_top _
  apply RingHom.FinitePresentation.of_comp_finiteType (g.appLE ⊤ U le_top).hom
  · erw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
    exact LocallyOfFinitePresentation.finitePresentation_appLE _ hZ hV _
  · exact LocallyOfFiniteType.finiteType_appLE _ hZ hU _

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Fields_Core
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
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

section

variable {I J : Type*} {a : I → E} {b : J → E}

variable {F' B : Type*} [Field F'] [Field B] [Algebra F' B] (g : E →+* B) (e : F ≃+* F')

theorem ai_of_ringHom (f : F →+* F')
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (f x))
    (h : AlgebraicIndependent F' (g ∘ a)) : AlgebraicIndependent F a := by
  let := f.toAlgebra
  let := ((algebraMap F' B).comp f).toAlgebra
  have : IsScalarTower F F' B := .of_algebraMap_eq fun _ => rfl
  let j : E →ₐ[F] B := { g with commutes' := he }
  exact (h.restrictScalars (algebraMap F F').injective).of_comp j

theorem ai_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    AlgebraicIndependent F' (g ∘ a) ↔ AlgebraicIndependent F a := by
  refine ⟨ai_of_ringHom g e.toRingHom he, fun h => ?_⟩
  let := (g.comp (algebraMap F E)).toAlgebra
  let j : E →ₐ[F] B := { g with commutes' := fun _ => rfl }
  apply ai_of_ringHom (RingHom.id B) e.symm.toRingHom _ (h.map' j.injective)
  intro x
  change algebraMap F' B x = g (algebraMap F E (e.symm x))
  rw [he, RingEquiv.apply_symm_apply]

theorem isAlgebraic_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    IsAlgebraic F' (g x) ↔ IsAlgebraic F x := by
  have h := ai_ringHom_iff (a := fun _ : Unit => x) g e he
  rw [algebraicIndependent_singleton_iff (), algebraicIndependent_singleton_iff ()] at h
  exact not_iff_not.mp h

end

/-! ## Algebraic closure -/

/-- Relative algebraic closure in the ambient field. -/
def acl (K : IntermediateField F E) : IntermediateField F E :=
  (algebraicClosure K E).restrictScalars F

theorem mem_acl : x ∈ K.acl ↔ IsAlgebraic K x :=
  mem_algebraicClosure_iff

instance instIsAlgClosedSubtypeMemAcl (K : IntermediateField F E) [IsAlgClosed E] : IsAlgClosed K.acl :=
  show IsAlgClosed (algebraicClosure K E) from IsAlgClosure.isAlgClosed K

theorem acl_bot : (⊥ : IntermediateField F E).acl = algebraicClosure F E := by
  ext x
  rw [mem_acl, mem_algebraicClosure_iff]
  exact isAlgebraic_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)

/-! ## Finitary character -/

/-! ## Relative transcendence degree -/

open AlgebraicIndependent

variable {I : Type u} {a : I → E}

/-! ## Independence criteria and bases -/

theorem tb_iff {J : Type*} {b : J → E} :
    IsTranscendenceBasis F b ↔ AlgebraicIndependent F b ∧ (adjoin F (range b)).acl = ⊤ := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← isAlgebraic_adjoin_iff_top]
  refine and_congr_right fun _ => ?_
  rw [eq_top_iff]
  exact ⟨fun h x _ => mem_acl.mpr (h.1 x), fun h => ⟨fun _ => mem_acl.mp (h trivial)⟩⟩

/-! ## Changing generators -/

end IntermediateField
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Fields_Disjoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic disjointness and linear disjointness

Characterization via differentials and relative change-of-base calculus.
In characteristic zero over an algebraically closed base this agrees with
linear disjointness.
-/

section
noncomputable section

universe u

namespace IntermediateField

open Set Module Cardinal

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
    {K L A B C : IntermediateField F E} {ι : Type*} {a : ι → E}

/-- Algebraic disjointness of two subfields over the base field. -/
def AlgebraicDisjoint (A B : IntermediateField F E) : Prop :=
  ∀ ⦃I : Type u⦄ ⦃x : I → E⦄, AlgebraicIndependent F x → (∀ i, x i ∈ A) →
    AlgebraicIndependent B x

/-! ## Differential criterion -/

/-! ## Relative disjointness -/

end IntermediateField

/-! ## Persistence of polynomial relations -/
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Analytic_Plots
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Plot spaces

A small framework for complex and smooth manifolds used throughout the analytic geometry part
of the project. Following the idea of diffeology, equip a topological space with distinguished
germs of maps from model spaces (“plots”). We use **two** types of plot: smooth and holomorphic,
with the latter finer. A smooth map preserves smooth plots; a holomorphic map preserves **both**
kinds of plot. Always require continuity, and that regularity holds on a neighbourhood --
`SmoothAt` means smooth **near** a point, i.e. a single neighbourhood for all derivative orders;
`SmoothOn` similarly means smooth near a set.

This permits products, arbitrary subspaces, quotients and spaces of varying dimension in
addition to pure manifolds, with pullbacks along maps defined even just near a point. We'll
build differential forms in this generality. On manifolds we can just use charts, and on open
sets in model spaces we recover ordinary analysis (Mathlib's `ContDiff` and `AnalyticAt`).
The terminology “holomorphic” for more general plot structures does not imply that the
structure comes from analytic geometry, e.g. we make no claim of agreement of function
sheaves on singular complex spaces!

Main notions:

* `Plots X` typeclass defining `PlotAt` (`Cn` denotes coordinate space);
* `RegAt k f x`, `RegOn k f s`, also denoted `SmoothAt` etc. if regularity `k` is `.smooth`,
  and `HolAt` etc. if `.hol`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open scoped ContDiff

/-- Coordinate space. -/
abbrev Cn (n : ℕ) := Fin n → ℂ

/-- Regularity. `.smooth ≤ .hol`. -/
inductive Reg where
| smooth
| hol
deriving DecidableEq

namespace Reg

instance instPartialOrder : PartialOrder Reg where
  le i j := i = smooth ∨ j = hol
  le_refl i := by cases i <;> simp
  le_trans i j k := by cases i <;> cases j <;> cases k <;> simp
  le_antisymm i j := by cases i <;> cases j <;> simp

@[simp] lemma smooth_le (k : Reg) : smooth ≤ k := .inl rfl
@[simp] lemma le_hol (k : Reg) : k ≤ hol := .inr rfl
@[simp] lemma not_hol_le_smooth : ¬ hol ≤ smooth := by rintro (h|h) <;> cases h
@[simp] lemma le_smooth {k : Reg} : k ≤ smooth ↔ k = smooth :=
  ⟨(·.antisymm (smooth_le k)), le_of_eq⟩
@[simp] lemma hol_le {k : Reg} : hol ≤ k ↔ k = hol :=
  ⟨(le_hol k).antisymm, fun h => le_of_eq h.symm⟩

end Reg

variable {k l : Reg}

/-- Smooth on a neighbourhood (vector-space version). -/
def SmoothNear {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

namespace SmoothNear
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {f f' : E → F} {g : F → G} {x : E}

protected lemma contDiffAt (h : SmoothNear f x) : ContDiffAt ℝ ∞ f x :=
  mem_of_mem_nhds h

protected lemma eventually (h : SmoothNear f x) : ∀ᶠ y in 𝓝 x, SmoothNear f y :=
  eventually_eventually_nhds.mpr h

protected lemma continuousAt (h : SmoothNear f x) : ContinuousAt f x :=
  h.contDiffAt.continuousAt

protected lemma congr (h : SmoothNear f x) (he : f =ᶠ[𝓝 x] f') : SmoothNear f' x :=
  (Eventually.and h (eventually_eventually_nhds.mpr he.symm)).mono fun _ hy =>
    hy.1.congr_of_eventuallyEq hy.2

protected lemma comp (hg : SmoothNear g (f x)) (hf : SmoothNear f x) :
    SmoothNear (g ∘ f) x :=
  (Eventually.and hf (hf.continuousAt.tendsto.eventually hg)).mono fun _ hy => hy.2.comp _ hy.1

lemma of_contDiff (h : ContDiff ℝ ∞ f) : SmoothNear f x :=
  .of_forall (fun _ => h.contDiffAt)

lemma of_analyticAt [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace F]
    (h : AnalyticAt ℂ f x) : SmoothNear f x :=
  h.eventually_analyticAt.mono fun _ hy => hy.contDiffAt.restrict_scalars ℝ

end SmoothNear

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]
  {f f' : E → F} {g : F → G} {x : E}

/-- Regularity in model spaces. -/
def ModelRegAt (k : Reg) (f : E → F) (x : E) : Prop := match k with
  | .smooth => SmoothNear f x
  | .hol => AnalyticAt ℂ f x

namespace ModelRegAt

protected lemma congr (h : ModelRegAt k f x) (he : f =ᶠ[𝓝 x] f') : ModelRegAt k f' x := by
  cases k
  · exact SmoothNear.congr h he
  · exact AnalyticAt.congr h he

protected lemma comp (hg : ModelRegAt k g (f x)) (hf : ModelRegAt k f x) :
    ModelRegAt k (g ∘ f) x := by
  cases k
  · exact SmoothNear.comp hg hf
  · exact AnalyticAt.comp hg hf

protected lemma const {y : F} : ModelRegAt k (fun _ => y) x := by
  cases k
  · exact SmoothNear.of_contDiff contDiff_const
  · exact analyticAt_const

protected lemma id : ModelRegAt k id x := by
  cases k
  · exact SmoothNear.of_contDiff contDiff_id
  · exact analyticAt_id

variable [CompleteSpace F]

protected lemma smoothNear (h : ModelRegAt k f x) : SmoothNear f x := by
  cases k
  · exact h
  · exact .of_analyticAt h

protected lemma mono (h : ModelRegAt k f x) (le : l ≤ k) : ModelRegAt l f x := by
  cases l
  · exact h.smoothNear
  · cases Reg.hol_le.mp le; exact h

protected lemma continuousAt (h : ModelRegAt k f x) : ContinuousAt f x :=
  h.smoothNear.continuousAt

protected lemma eventually (h : ModelRegAt k f x) : ∀ᶠ y in 𝓝 x, ModelRegAt k f y := by
  cases k
  · exact SmoothNear.eventually h
  · exact AnalyticAt.eventually_analyticAt h

end ModelRegAt
end

/-- A space with specified smooth and holomorphic plots. See the module docstring. -/
class Plots (X : Type*) [TopologicalSpace X] where
  /-- A plot of regularity `k` near a point in `Cn n`. -/
  PlotAt (k : Reg) {n : ℕ} : (Cn n → X) → Cn n → Prop
  congr {k : Reg} {n : ℕ} {f g : Cn n → X} {x : Cn n} :
    PlotAt k f x → f =ᶠ[𝓝 x] g → PlotAt k g x
  eventually {k : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → ∀ᶠ y in 𝓝 x, PlotAt k f y
  continuousAt {k : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → ContinuousAt f x
  const {k : Reg} {n : ℕ} {x : Cn n} {c : X} : PlotAt k (fun _ => c) x
  mono {k l : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → l ≤ k → PlotAt l f x
  precomp {k : Reg} {m n : ℕ} {f : Cn n → X} {g : Cn m → Cn n} {x : Cn m} :
    PlotAt k f (g x) → ModelRegAt k g x → PlotAt k (f ∘ g) x

export Plots (PlotAt)

namespace Plots.PlotAt

alias congr := Plots.congr
alias eventually := Plots.eventually
alias continuousAt := Plots.continuousAt
alias mono := Plots.mono
alias precomp := Plots.precomp

end Plots.PlotAt

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Plots X] [Plots Y] [Plots Z]

/-- A map between plot spaces, smooth or holomorphic near a point. -/
@[fun_prop]
def RegAt (k : Reg) (f : X → Y) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
    ∀ ⦃l : Reg⦄, l ≤ k → ∀ ⦃n : ℕ⦄ ⦃p : Cn n → X⦄ ⦃t : Cn n⦄,
      p t = y → PlotAt l p t → PlotAt l (f ∘ p) t

/-- See `RegAt`. -/
scoped notation "SmoothAt" => RegAt Reg.smooth
/-- See `RegAt`. -/
scoped notation "HolAt" => RegAt Reg.hol

/-- Regular near a set. This is a condition on the germs at every point of the set,
not on the restriction. -/
def RegOn (k : Reg) (f : X → Y) (s : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ s → RegAt k f x

/-- See `RegOn`. -/
scoped notation "SmoothOn" => RegOn Reg.smooth
/-- See `RegOn`. -/
scoped notation "HolOn" => RegOn Reg.hol

variable {f f' : X → Y} {x : X} {g : Y → Z}

namespace RegAt

protected lemma eventually (h : RegAt k f x) : ∀ᶠ y in 𝓝 x, RegAt k f y :=
  eventually_eventually_nhds.mpr h

protected lemma continuousAt (h : RegAt k f x) : ContinuousAt f x :=
  (Filter.Eventually.self_of_nhds h).1

lemma comp_plot_of_le {n : ℕ} {p : Cn n → X} {t : Cn n} (h : RegAt k f (p t))
    (le : l ≤ k) (hp : PlotAt l p t) : PlotAt l (f ∘ p) t :=
  (Filter.Eventually.self_of_nhds h).2 le rfl hp

lemma comp_plot {n : ℕ} {p : Cn n → X} {t : Cn n} (h : RegAt k f (p t))
    (hp : PlotAt k p t) : PlotAt k (f ∘ p) t :=
  h.comp_plot_of_le le_rfl hp

protected lemma mono (h : RegAt k f x) (le : l ≤ k) : RegAt l f x :=
  Eventually.mono h fun _ hy => ⟨hy.1, fun _ hl' => hy.2 (hl'.trans le)⟩

lemma of_holAt (h : HolAt f x) : RegAt k f x := h.mono (Reg.le_hol k)

protected lemma congr (h : RegAt k f x) (he : f =ᶠ[𝓝 x] f') : RegAt k f' x := by
  filter_upwards [h, eventually_eventually_nhds.mpr he] with y hy he'
  refine ⟨hy.1.congr he', ?_⟩
  rintro _ le _ _ _ rfl hp
  exact (hy.2 le rfl hp).congr (hp.continuousAt.tendsto.eventually he')

protected lemma comp (hg : RegAt k g (f x)) (hf : RegAt k f x) : RegAt k (g ∘ f) x := by
  filter_upwards [hf.eventually, hf.continuousAt.tendsto.eventually hg.eventually] with y hf' hg'
  refine ⟨hg'.continuousAt.comp hf'.continuousAt, ?_⟩
  rintro _ le _ p t rfl hp
  exact hg'.comp_plot_of_le (p := f ∘ p) le (hf'.comp_plot_of_le le hp)

@[fun_prop]
lemma fun_comp (hg : RegAt k g (f x)) (hf : RegAt k f x) : RegAt k (fun y => g (f y)) x :=
  hg.comp hf

end RegAt

@[fun_prop]
lemma regAt_const {c : Y} : RegAt k (fun _ => c) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_const, fun _ _ _ _ _ _ _ => Plots.const⟩

@[fun_prop]
lemma regAt_id : RegAt k (fun x => x) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_id, fun _ _ _ _ _ _ hp => hp⟩


variable {s t : Set X} {u : Set Y}

namespace RegOn

protected lemma continuousOn (h : RegOn k f s) : ContinuousOn f s :=
  fun _ hx => (h hx).continuousAt.continuousWithinAt

protected lemma mono (h : RegOn k f s) (ht : t ⊆ s) : RegOn k f t := fun _ hx => h (ht hx)

protected lemma of_le (h : RegOn k f s) (le : l ≤ k) : RegOn l f s :=
  fun _ hx => (h hx).mono le

end RegOn

lemma regOn_id : RegOn k id s := fun _ _ => regAt_id

/-! ## Initial structures -/

section Initial
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (pr : ∀ i, A → T i) (d : I → Set A)

/-- Initial structure for a family of maps on local domains.
Usually `pr i` is continuous on an open `d i`. -/
@[implicit_reducible] def Plots.initial : Plots A where
  PlotAt k _ p t :=
    ∀ᶠ b in 𝓝 t, ContinuousAt p b ∧ ∀ i, p b ∈ d i → PlotAt k (pr i ∘ p) b
  congr h he := by
    filter_upwards [h, he, eventually_eventually_nhds.mpr he] with b hb he' he''
    refine ⟨hb.1.congr he'', fun i hi => ?_⟩
    rw [← he'] at hi
    exact (hb.2 i hi).congr (EventuallyEq.fun_comp he'' (pr i))
  eventually := eventually_eventually_nhds.mpr
  continuousAt h := (Eventually.self_of_nhds h).1
  const := Eventually.of_forall fun _ => ⟨continuousAt_const, fun _ _ => Plots.const⟩
  mono h le := h.mono fun _ hb => ⟨hb.1, fun i hi => (hb.2 i hi).mono le⟩
  precomp hp hg := by
    filter_upwards [hg.continuousAt.tendsto.eventually hp, hg.eventually] with b hb hg'
    exact ⟨hb.1.comp hg'.continuousAt, fun i hi => (hb.2 i hi).precomp hg'⟩

lemma regOn_initial (i : I) (hd : IsOpen (d i)) (hc : ContinuousOn (pr i) (d i)) :
    letI := Plots.initial pr d
    RegOn k (pr i) (d i) := by
  intro a ha
  filter_upwards [hd.eventually_mem ha] with b hb
  refine ⟨hc.continuousAt (hd.mem_nhds hb), ?_⟩
  rintro l _ _ _ _ rfl hp
  exact (Eventually.self_of_nhds hp).2 i hb

lemma regAt_initial {h : X → A}
    (hreg : ∀ᶠ y in 𝓝 x, ContinuousAt h y ∧
      ∀ i, h y ∈ d i → RegAt k (pr i ∘ h) y) :
    letI := Plots.initial pr d
    RegAt k h x := by
  filter_upwards [hreg, eventually_eventually_nhds.mpr hreg] with y hy hy'
  refine ⟨hy.1, ?_⟩
  rintro l le _ p t rfl hp
  filter_upwards [hp.continuousAt.tendsto.eventually hy', hp.eventually] with b hb hp'
  exact ⟨hb.1.comp hp'.continuousAt, fun i hi => (hb.2 i hi).comp_plot_of_le le hp'⟩

end Initial
section Induced
variable {A : Type*} [TopologicalSpace A] (j : A → Y)

/-- Initial structure for a single map. -/
@[implicit_reducible] def Plots.induced : Plots A :=
  Plots.initial (fun _ : Unit => j) (fun _ => univ)

lemma regAt_induced (hj : Continuous j) {a : A} :
    letI := Plots.induced j
    RegAt k j a :=
  regOn_initial (k := k) (fun _ => j) (fun _ => univ) () isOpen_univ hj.continuousOn (mem_univ a)

lemma regAt_induced_of_comp {h : X → A} (hc : ∀ᶠ y in 𝓝 x, ContinuousAt h y)
    (hreg : RegAt k (j ∘ h) x) :
    letI := Plots.induced j
    RegAt k h x :=
  regAt_initial (fun _ : Unit => j) (fun _ => univ)
    ((hc.and hreg.eventually).mono fun _ hy => ⟨hy.1, fun _ _ => hy.2⟩)

lemma regAt_induced_iff (hj : IsInducing j) {h : X → A} :
    letI := Plots.induced j
    RegAt k h x ↔ RegAt k (j ∘ h) x := by
  let := Plots.induced j
  refine ⟨fun hh => (regAt_induced j hj.continuous).comp hh, fun hh =>
    regAt_induced_of_comp j ?_ hh⟩
  exact hh.eventually.mono fun _ hy => hj.continuousAt_iff.mpr hy.continuousAt

end Induced

section Subtype

instance instPlotsSubtype {p : X → Prop} : Plots (Subtype p) :=
  Plots.induced Subtype.val

lemma regAt_subtype {p : Y → Prop} {h : X → Subtype p} :
    RegAt k h x ↔ RegAt k (fun x => (h x : Y)) x :=
  regAt_induced_iff Subtype.val (IsInducing.subtypeVal (t := {y | p y}))

@[fun_prop]
lemma regAt_subtype_val {p : X → Prop} {x : Subtype p} :
    RegAt k (fun y => y.1) x :=
  regAt_induced Subtype.val continuous_subtype_val

@[fun_prop]
lemma RegAt.subtype_mk {p : Y → Prop} (hf : RegAt k f x) (hp : ∀ x, p (f x)) :
    RegAt k (fun x => (⟨f x, hp x⟩ : Subtype p)) x :=
  regAt_subtype.mpr hf

end Subtype

/-! ## Products -/

instance instPlotsProd : Plots (X × Y) where
  PlotAt k _ p t := PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t
  congr h he := ⟨h.1.congr (he.fun_comp _), h.2.congr (he.fun_comp _)⟩
  eventually h := h.1.eventually.and h.2.eventually
  continuousAt h := h.1.continuousAt.prodMk_nhds h.2.continuousAt
  mono h le := ⟨h.1.mono le, h.2.mono le⟩
  precomp hp hg := ⟨hp.1.precomp hg, hp.2.precomp hg⟩
  const := ⟨Plots.const, Plots.const⟩

lemma plotAt_prod {n : ℕ} {p : Cn n → X × Y} {t : Cn n} :
    PlotAt k p t ↔ PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t := Iff.rfl

lemma regAt_fst {xy : X × Y} : RegAt k Prod.fst xy :=
  Eventually.of_forall fun _ => ⟨continuous_fst.continuousAt, fun _ _ _ _ _ _ hp => hp.1⟩

lemma regAt_snd {xy : X × Y} : RegAt k Prod.snd xy :=
  Eventually.of_forall fun _ => ⟨continuous_snd.continuousAt, fun _ _ _ _ _ _ hp => hp.2⟩

@[fun_prop]
lemma RegAt.fst {h : X → Y × Z} (hh : RegAt k h x) : RegAt k (fun x => (h x).1) x :=
  regAt_fst.comp hh

@[fun_prop]
lemma RegAt.snd {h : X → Y × Z} (hh : RegAt k h x) : RegAt k (fun x => (h x).2) x :=
  regAt_snd.comp hh

@[fun_prop]
lemma RegAt.prodMk {h : X → Z} (hf : RegAt k f x) (hh : RegAt k h x) :
    RegAt k (fun x => (f x, h x)) x := by
  filter_upwards [hf, hh] with y hf' hh'
  exact ⟨hf'.1.prodMk_nhds hh'.1, fun _ le _ _ _ he hp =>
    ⟨hf'.2 le he hp, hh'.2 le he hp⟩⟩

section Pi
variable {I : Type*} {T : I → Type*} [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  {h : X → ∀ i, T i}

instance instPlotsForall : Plots (∀ i, T i) :=
  Plots.initial (fun i h => h i) (fun _ => univ)

@[fun_prop]
lemma regAt_apply (i : I) {a : ∀ i, T i} : RegAt k (fun u => u i) a :=
  regOn_initial (k := k) (fun i (h : ∀ i, T i) => h i) (fun _ => univ) i isOpen_univ
    (continuous_apply i).continuousOn (mem_univ a)

lemma RegAt.apply (hh : RegAt k h x) (i : I) : RegAt k (fun x => h x i) x :=
  (regAt_apply i).comp hh

lemma regAt_pi' :
    RegAt k h x ↔ ∀ᶠ y in 𝓝 x, ∀ i, RegAt k (fun x => h x i) y :=
  ⟨fun hh => hh.eventually.mono fun _ hy => hy.apply,
    fun hh => regAt_initial (fun i (h : ∀ i, T i) => h i) (fun _ => univ)
      (hh.mono fun _ hy => ⟨continuousAt_pi.mpr fun i => (hy i).continuousAt, fun i _ => hy i⟩)⟩

lemma plotAt_pi [Finite I] {n : ℕ} {p : Cn n → ∀ i, T i} {t : Cn n} :
    PlotAt k p t ↔ ∀ i, PlotAt k (fun t => p t i) t := by
  refine ⟨fun hp i => (regAt_apply i).comp_plot hp, fun hp => ?_⟩
  have he : ∀ᶠ b in 𝓝 t, ∀ i, PlotAt k (fun t => p t i) b :=
    eventually_all.mpr fun i => (hp i).eventually
  exact he.mono fun _ hb => ⟨continuousAt_pi.mpr (fun i => (hb i).continuousAt), fun i _ => hb i⟩

end Pi

/-! ## Standard structures on vector spaces -/

/-- The smooth plots are standard. -/
class IsSmoothModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E] : Prop where
  plotAt_smooth {n : ℕ} {f : Cn n → E} {x : Cn n} :
    PlotAt .smooth f x ↔ SmoothNear f x

/-- Both kinds of plots are standard. -/
class IsHolModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] : Prop extends IsSmoothModel E where
  plotAt_hol {n : ℕ} {f : Cn n → E} {x : Cn n} : PlotAt .hol f x ↔ AnalyticAt ℂ f x

export IsSmoothModel (plotAt_smooth)
export IsHolModel (plotAt_hol)

section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Structure on a real vector space where **all smooth plots** count as holomorphic.
This is not used as the structure on ℝ or ℂ. -/
@[implicit_reducible] def Plots.ofReal : Plots E where
  PlotAt _ := SmoothNear
  congr := SmoothNear.congr
  eventually := SmoothNear.eventually
  continuousAt := SmoothNear.continuousAt
  const := .of_contDiff contDiff_const
  mono h _ := h
  precomp h hg := h.comp hg.smoothNear

variable [NormedSpace ℂ E] [CompleteSpace E]

/-- Standard plots for a complex Banach space. -/
@[implicit_reducible] def Plots.ofComplex : Plots E where
  PlotAt k := ModelRegAt k
  congr := ModelRegAt.congr
  eventually := ModelRegAt.eventually
  continuousAt := ModelRegAt.continuousAt
  const := .const
  mono := ModelRegAt.mono
  precomp := ModelRegAt.comp

instance isHolModel_ofComplex : @IsHolModel E _ _ _ (Plots.ofComplex E) := by
  let := Plots.ofComplex E
  exact { plotAt_smooth := .rfl, plotAt_hol := .rfl }

end

instance instPlotsComplex : Plots ℂ := Plots.ofComplex ℂ

instance instIsHolModelComplex : IsHolModel ℂ := isHolModel_ofComplex ℂ

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]

lemma plotAt_model [NormedSpace ℂ E] [IsHolModel E] {n : ℕ} {p : Cn n → E} {t : Cn n} :
    PlotAt k p t ↔ ModelRegAt k p t := by
  cases k
  · exact plotAt_smooth
  · exact plotAt_hol

instance instIsSmoothModelProd [IsSmoothModel E] [IsSmoothModel F] : IsSmoothModel (E × F) where
  plotAt_smooth := by
    intros
    rw [plotAt_prod, plotAt_smooth, plotAt_smooth]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact (Eventually.and h₁ h₂).mono fun _ hb => hb.1.prodMk hb.2
    · intro h
      exact ⟨Eventually.mono h fun _ hb => hb.fst, Eventually.mono h fun _ hb => hb.snd⟩

instance instIsHolModelProd [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F] :
    IsHolModel (E × F) where
  toIsSmoothModel := inferInstance
  plotAt_hol := by
    intros
    rw [plotAt_prod, plotAt_hol, plotAt_hol]
    exact ⟨fun h => h.1.prod h.2, fun h =>
      ⟨analyticAt_fst.comp h, analyticAt_snd.comp h⟩⟩

section
variable {I : Type*} [Fintype I] {T : I → Type*}
  [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)] [∀ i, Plots (T i)]

instance instIsSmoothModelForall [∀ i, IsSmoothModel (T i)] : IsSmoothModel (∀ i, T i) where
  plotAt_smooth := by
    intros
    rw [plotAt_pi]
    simp only [plotAt_smooth, SmoothNear, contDiffAt_pi, eventually_all]

instance instIsHolModelForall [∀ i, NormedSpace ℂ (T i)] [∀ i, IsHolModel (T i)] :
    IsHolModel (∀ i, T i) where
  toIsSmoothModel := inferInstance
  plotAt_hol := by
    intro n p t
    rw [plotAt_pi]
    simp only [plotAt_hol]
    exact (analyticAt_pi_iff (f := fun i t => p t i)).symm

end

/-! Thus `Cn` has the standard plots. A map from it to **any** space is regular
if and only if it is a plot. -/

lemma regAt_cn {n : ℕ} {p : Cn n → X} {t : Cn n} :
    RegAt k p t ↔ PlotAt k p t := by
  constructor
  · intro h
    have hid : PlotAt k id t := plotAt_model.mpr .id
    exact h.comp_plot (p := id) hid
  · intro hp
    filter_upwards [hp.eventually] with b hb
    refine ⟨hb.continuousAt, ?_⟩
    rintro l le _ _ _ rfl hq
    exact (hb.mono le).precomp (plotAt_model.mp hq)

alias ⟨RegAt.plotAt, Plots.PlotAt.regAt⟩ := regAt_cn


lemma SmoothNear.smoothAt [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : SmoothNear f x) : SmoothAt f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  cases Reg.le_smooth.mp le
  exact plotAt_smooth.mpr (hy.comp (plotAt_smooth.mp hp))

lemma smoothAt_of_contDiff [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : ContDiff ℝ ∞ f) : SmoothAt f x :=
  (SmoothNear.of_contDiff h).smoothAt

section
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [CompleteSpace F] {f : E → F} {x : E}

lemma ModelRegAt.regAt (h : ModelRegAt k f x) : RegAt k f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  exact plotAt_model.mpr ((hy.mono le).comp (plotAt_model.mp hp))

lemma holAt_of_analyticAt (h : AnalyticAt ℂ f x) : HolAt f x :=
  ModelRegAt.regAt h

end

end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Analytic_Models
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Model spaces

Between standard finite-dimensional spaces, plot-regularity is equivalent to the standard
notion of smoothness (throughout: **on a neighbourhood**) or holomorphy. Also, regularity of
algebraic operations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open scoped ContDiff

variable {k : Reg}

/-- A splitting of a real vector space through complex coordinate space. -/
structure CnSplit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  inc : E →L[ℝ] Cn n
  proj : Cn n →L[ℝ] E
  proj_inc (x : E) : proj (inc x) = x

attribute [simp] CnSplit.proj_inc

section Model

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
  {f : E → F} {x : E}

section Smooth
variable [IsSmoothModel E] [IsSmoothModel F]

@[fun_prop]
lemma smoothAt_clm (L : E →L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff

@[fun_prop]
lemma smoothAt_cle (L : E ≃L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff

end Smooth

variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]

lemma holAt_of_smooth_analytic (hs : SmoothAt f x)
    (ha : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ f y) : HolAt f x := by
  filter_upwards [hs.eventually, ha] with y hs' ha'
  refine ⟨hs'.continuousAt, ?_⟩
  rintro (_|_) _ _ _ _ rfl hp
  · exact hs'.comp_plot hp
  · exact plotAt_hol.mpr (ha'.comp (plotAt_hol.mp hp))

lemma regAt_of_entire (hs : ContDiff ℂ ∞ f) (ha : ∀ x, AnalyticAt ℂ f x) :
    RegAt k f x :=
  (holAt_of_smooth_analytic (smoothAt_of_contDiff (hs.restrict_scalars ℝ))
    (Eventually.of_forall ha)).of_holAt

@[fun_prop]
lemma regAt_clm (L : E →L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt

@[fun_prop]
lemma regAt_cle (L : E ≃L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt

end Model


/-! ## Algebra operations

These classes allow using e.g. `RegAt.add` uniformly for real smooth addition, complex analytic
addition, or even group laws on manifolds.
-/

class RegAdd (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Add Y] : Prop where
  regAt_add {y : Y × Y} : RegAt k (fun z => z.1 + z.2) y

class RegMul (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Mul Y] : Prop where
  regAt_mul {y : Y × Y} : RegAt k (fun z => z.1 * z.2) y

class RegInv₀ (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Zero Y] [Inv Y] : Prop where
  regAt_inv {y : Y} : y ≠ 0 → RegAt k Inv.inv y

variable {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {x : X}

namespace RegAt

variable {f g : X → Y}

@[fun_prop]
protected lemma add [Add Y] [RegAdd k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x + g x) x :=
  RegAdd.regAt_add.comp (hf.prodMk hg)

@[fun_prop]
protected lemma mul [Mul Y] [RegMul k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x * g x) x :=
  RegMul.regAt_mul.comp (hf.prodMk hg)

@[fun_prop]
protected lemma inv [Zero Y] [Inv Y] [RegInv₀ k Y] (hf : RegAt k f x) (h : f x ≠ 0) :
    RegAt k (fun x => (f x)⁻¹) x :=
  (RegInv₀.regAt_inv h).comp hf

@[fun_prop]
protected lemma div [GroupWithZero Y] [RegMul k Y] [RegInv₀ k Y]
    (hf : RegAt k f x) (hg : RegAt k g x) (h : g x ≠ 0) :
    RegAt k (fun x => f x / g x) x := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)

@[fun_prop]
protected lemma pow [Monoid Y] [RegMul k Y] (hf : RegAt k f x) (n : ℕ) :
    RegAt k (fun x => f x ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact regAt_const
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

@[fun_prop]
protected lemma sum [AddCommMonoid Y] [RegAdd k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∑ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

@[fun_prop]
protected lemma prod [CommMonoid Y] [RegMul k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∏ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end RegAt

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E]
  {A : Type*} [NormedRing A] [Plots A]

section Complex
variable [NormedSpace ℂ E] [IsHolModel E]
  [NormedAlgebra ℂ A] [NormedSpace ℝ A] [IsHolModel A]

instance instRegAdd : RegAdd k E where
  regAt_add := regAt_of_entire (contDiff_fst.add contDiff_snd)
    fun _ => analyticAt_fst.add analyticAt_snd

instance instRegMul : RegMul k A where
  regAt_mul := regAt_of_entire (contDiff_fst.mul contDiff_snd)
    fun _ => analyticAt_fst.mul analyticAt_snd

end Complex

end

instance instRegInv₀Complex : RegInv₀ k ℂ where
  regAt_inv h := (holAt_of_analyticAt (analyticAt_inv h)).of_holAt

@[fun_prop]
lemma RegAt.conj {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (starRingEnd ℂ) (f y)) x :=
  (smoothAt_cle Complex.conjCLE).comp hf
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Analytic_Chart
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Charts, complex manifolds

Charts are regular open partial homeomorphisms between plot spaces, regular in both directions.
A complex manifold here is a plot space locally admitting holomorphic charts to coordinate
spaces. We allow varying dimension; separation/countability assumptions, if needed, are separate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open scoped ContDiff

/-- Chart of regularity `k`. -/
structure RegChart (k : Reg) (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] extends OpenPartialHomeomorph X Y where
  regOn : RegOn k toOpenPartialHomeomorph source
  regOn_symm : RegOn k toOpenPartialHomeomorph.symm target

/-- Biholomorphic chart. -/
abbrev Chart (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] := RegChart .hol X Y

variable {k l : Reg}
  {X Y Z W : Type*}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W]
  {x : X} {y : Y}

namespace RegChart
variable (e : RegChart k X Y)

@[coe, implicit_reducible] def coeFn : X → Y := e.toOpenPartialHomeomorph

instance instCoeFunForall : CoeFun (RegChart k X Y) fun _ => X → Y := ⟨coeFn⟩

/-- Inverse chart. -/
protected def symm : RegChart k Y X :=
  ⟨e.toOpenPartialHomeomorph.symm, e.regOn_symm, e.regOn⟩

@[simp] lemma symm_symm : e.symm.symm = e := rfl
@[simp] lemma symm_source : e.symm.source = e.target := rfl
@[simp] lemma symm_target : e.symm.target = e.source := rfl

@[simp] lemma coe_toOpenPartialHomeomorph : ⇑e.toOpenPartialHomeomorph = e := rfl

@[simp] lemma coe_toOpenPartialHomeomorph_symm : ⇑e.toOpenPartialHomeomorph.symm = e.symm := rfl

@[simp] lemma map_source (hx : x ∈ e.source) : e x ∈ e.target := e.map_source' hx
@[simp] lemma map_target (hy : y ∈ e.target) : e.symm y ∈ e.source := e.map_target' hy
@[simp] lemma left_inv (hx : x ∈ e.source) : e.symm (e x) = x := e.left_inv' hx
@[simp] lemma right_inv (hy : y ∈ e.target) : e (e.symm y) = y := e.right_inv' hy

lemma eventually_left_inv (hx : x ∈ e.source) : ∀ᶠ z in 𝓝 x, e.symm (e z) = z :=
  (e.open_source.eventually_mem hx).mono fun _ hz => e.left_inv hz

lemma eventually_right_inv (hy : y ∈ e.target) : ∀ᶠ z in 𝓝 y, e (e.symm z) = z :=
  e.symm.eventually_left_inv hy

@[fun_prop]
lemma regAt (hx : x ∈ e.source) : RegAt k (fun x => e x) x := e.regOn hx

lemma symm_regAt (hy : y ∈ e.target) : RegAt k (fun y => e.symm y) y :=
  e.symm.regAt hy

lemma regAt_comp_iff (le : l ≤ k) (hx : x ∈ e.source) {g : Y → Z} :
    RegAt l (g ∘ e) x ↔ RegAt l g (e x) := by
  refine ⟨fun h => ?_, fun h => h.comp ((e.regAt hx).mono le)⟩
  have he := e.map_source hx
  have h' : RegAt l (g ∘ e) (e.symm (e x)) := (e.left_inv hx).symm ▸ h
  exact (h'.comp ((e.symm_regAt he).mono le)).congr
    ((e.eventually_right_inv he).mono fun _ hy => congrArg g hy)

/-- Lower regularity. -/
def ofLE (le : l ≤ k) : RegChart l X Y :=
  ⟨e.toOpenPartialHomeomorph, e.regOn.of_le le, e.regOn_symm.of_le le⟩

@[simp] lemma ofLE_source (le : l ≤ k) : (e.ofLE le).source = e.source := rfl
@[simp] lemma ofLE_target (le : l ≤ k) : (e.ofLE le).target = e.target := rfl
@[simp] lemma coe_ofLE (le : l ≤ k) : ⇑(e.ofLE le) = e := rfl
@[simp] lemma coe_ofLE_symm (le : l ≤ k) : ⇑(e.ofLE le).symm = e.symm := rfl

section
variable (k X)

/-- Identity chart. -/
protected def refl : RegChart k X X :=
  ⟨.refl _, regOn_id, regOn_id⟩

@[simp] lemma refl_source : (RegChart.refl k X).source = univ := rfl
@[simp] lemma refl_target : (RegChart.refl k X).target = univ := rfl
@[simp] lemma refl_symm : (RegChart.refl k X).symm = RegChart.refl k X := rfl
@[simp] lemma coe_refl : ⇑(RegChart.refl k X) = id := rfl

end

section
variable (e' : RegChart k Y Z)

/-- Compose charts. -/
protected def trans : RegChart k X Z where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.trans e'.toOpenPartialHomeomorph
  regOn := by
    rw [OpenPartialHomeomorph.trans_source]
    exact fun _ hx => (e'.regAt hx.2).comp (e.regAt hx.1)
  regOn_symm := by
    rw [OpenPartialHomeomorph.trans_target]
    exact fun _ hz => (e.symm_regAt hz.2).comp (e'.symm_regAt hz.1)

@[simp] lemma trans_source : (e.trans e').source = e.source ∩ e ⁻¹' e'.source :=
  OpenPartialHomeomorph.trans_source _ _

@[simp] lemma trans_target : (e.trans e').target = e'.target ∩ e'.symm ⁻¹' e.target :=
  OpenPartialHomeomorph.trans_target _ _

@[simp] lemma coe_trans : ⇑(e.trans e') = e' ∘ e := rfl
@[simp] lemma coe_trans_symm : ⇑(e.trans e').symm = e.symm ∘ e'.symm := rfl

end

section
variable (s : Set X)

/-- Restrict to the interior of a set. -/
protected def restr : RegChart k X Y where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.restr s
  regOn := by
    rw [OpenPartialHomeomorph.restr_source]
    exact e.regOn.mono inter_subset_left
  regOn_symm := by
    rw [OpenPartialHomeomorph.restr_target]
    exact e.regOn_symm.mono inter_subset_left

@[simp] lemma restr_source : (e.restr s).source = e.source ∩ interior s :=
  OpenPartialHomeomorph.restr_source _ _

@[simp] lemma restr_target : (e.restr s).target = e.target ∩ e.symm ⁻¹' interior s :=
  OpenPartialHomeomorph.restr_target _ _

@[simp] lemma coe_restr : ⇑(e.restr s) = e := rfl
@[simp] lemma coe_restr_symm : ⇑(e.restr s).symm = e.symm := rfl

end

section
variable (e' : RegChart k Z W)

/-- Product charts. -/
protected def prod : RegChart k (X × Z) (Y × W) where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.prod e'.toOpenPartialHomeomorph
  regOn _ h := ((e.regAt h.1).comp regAt_fst).prodMk ((e'.regAt h.2).comp regAt_snd)
  regOn_symm _ h := ((e.symm_regAt h.1).comp regAt_fst).prodMk ((e'.symm_regAt h.2).comp regAt_snd)

@[simp] lemma prod_source : (e.prod e').source = e.source ×ˢ e'.source := rfl
@[simp] lemma prod_target : (e.prod e').target = e.target ×ˢ e'.target := rfl

@[simp] lemma prod_apply (x : X × Z) : e.prod e' x = (e x.1, e' x.2) := rfl
@[simp] lemma prod_symm_apply (y : Y × W) :
    (e.prod e').symm y = (e.symm y.1, e'.symm y.2) := rfl

end

section
variable (h : X ≃ₜ Y) (h₁ : ∀ x, RegAt k h x) (h₂ : ∀ y, RegAt k h.symm y)

/-- View a global homeomorphism as a chart. -/
def ofHomeomorph : RegChart k X Y :=
  ⟨h.toOpenPartialHomeomorph, fun _ _ => h₁ _, fun _ _ => h₂ _⟩

@[simp] lemma ofHomeomorph_source : (ofHomeomorph h h₁ h₂).source = univ := rfl
@[simp] lemma ofHomeomorph_target : (ofHomeomorph h h₁ h₂).target = univ := rfl
@[simp] lemma coe_ofHomeomorph : ⇑(ofHomeomorph h h₁ h₂) = h := rfl
@[simp] lemma coe_ofHomeomorph_symm : ⇑(ofHomeomorph h h₁ h₂).symm = h.symm := rfl

end

end RegChart

section
variable (e : PartialEquiv X Y) (hs : IsOpen e.source) (ht : IsOpen e.target)
  (hf : RegOn k e e.source) (hg : RegOn k e.symm e.target)

/-- Constructor starting from a partial equivalence. -/
def RegChart.ofPartialEquiv : RegChart k X Y where
  toPartialEquiv := e
  continuousOn_toFun := hf.continuousOn
  continuousOn_invFun := hg.continuousOn
  open_source := hs
  open_target := ht
  regOn := hf
  regOn_symm := hg

end

section
variable (s : Set X) (hs : s.Nonempty)

/-- Subtype inclusion is a chart on the interior. -/
def Chart.subtype : Chart s X := by
  classical
  let g : X → s := fun x => if h : x ∈ s then ⟨x,h⟩ else ⟨_,hs.some_mem⟩
  have hg : ∀ x ∈ interior s, (g x : X) = x :=
    fun x hx => by simp [g, interior_subset hx]
  let e : PartialEquiv s X := {
    toFun := Subtype.val
    invFun := g
    source := Subtype.val ⁻¹' interior s
    target := interior s
    map_source' := fun _ hx => hx
    map_target' := fun x hx => show (g x : X) ∈ interior s by rwa [hg x hx]
    left_inv' := fun _ hx => Subtype.ext (hg _ hx)
    right_inv' := fun _ hx => hg _ hx
  }
  exact RegChart.ofPartialEquiv e (isOpen_interior.preimage continuous_subtype_val)
    isOpen_interior (fun _ _ => regAt_subtype_val)
    (fun _ hx => regAt_subtype.mpr <| regAt_id.congr
      ((isOpen_interior.eventually_mem hx).mono fun _ hy => (hg _ hy).symm))

@[simp] lemma Chart.subtype_source : (Chart.subtype s hs).source = Subtype.val ⁻¹' interior s :=
  rfl

@[simp] lemma Chart.subtype_target : (Chart.subtype s hs).target = interior s := rfl

@[simp] lemma Chart.coe_subtype : ⇑(Chart.subtype s hs) = Subtype.val := rfl

end

/-! ## Building plots and charts using an atlas -/

namespace Plots
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (e : ∀ i, OpenPartialHomeomorph A (T i))

/-- Initial structure for an atlas. -/
@[implicit_reducible] def ofAtlas : Plots A :=
  initial (fun i => e i) (fun i => (e i).source)

end Plots

/-! ## Differentials of charts between vector spaces -/

section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [Plots E] [Plots F]

namespace Chart

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
  [IsHolModel E] [IsHolModel F] (L : E ≃L[ℂ] F)

/-- Chart from a complex linear equivalence. -/
def ofCLE : Chart E F :=
  RegChart.ofHomeomorph L.toHomeomorph (fun _ => regAt_cle L) (fun _ => regAt_cle L.symm)

@[simp] lemma ofCLE_source : (ofCLE L).source = univ := rfl
@[simp] lemma ofCLE_target : (ofCLE L).target = univ := rfl
@[simp] lemma coe_ofCLE : ⇑(ofCLE L) = L := rfl
@[simp] lemma coe_ofCLE_symm : ⇑(ofCLE L).symm = L.symm := rfl

end Chart

end

/-! ## Complex manifolds -/

end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_An_Proper
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Universal closedness implies analytic properness

Extending absolute complex point functoriality to properness, with **no**
finite type or separation assumptions.

We use an ultrafilter test. First get a limit on underlying scheme points,
after enlarging by auxiliary affine coordinates realizing every family of
complex numbers converging along our ultrafilter. This gives control of
evaluation on the stalk of the candidate limit: a product cannot be
eventually 1 if one factor is a nonunit there. Consequently every regular
function has converging evaluations and every nonunit evaluates to 0 in the
limit.
-/

noncomputable section

open Filter Topology CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}} {I : Type} {l : Ultrafilter I}

namespace pt

theorem cocompact_of_not_convergent {v : I → ℂ} (h : ¬∃ b, Tendsto v l (𝓝 b)) :
    Tendsto v l (cocompact ℂ) := by
  change (l.map v : Filter ℂ) ≤ _
  refine hasBasis_cocompact.ge_iff.mpr fun K hK => Ultrafilter.compl_mem_iff_notMem.mpr fun he => ?_
  obtain ⟨b,_,hb⟩ := hK.ultrafilter_le_nhds (l.map v) (le_principal_iff.mpr he)
  exact h ⟨b,hb⟩

end pt

end AlgebraicGeometry.Scheme
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Analytic_PlotCat
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Analytic.instRegAdd _root_.OAI.NumberTheory.Transcendence.Analytic.instRegInv₀Complex _root_.OAI.NumberTheory.Transcendence.Analytic.instRegMul
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Analytic.Chart.coe_ofCLE _root_.OAI.NumberTheory.Transcendence.Analytic.Chart.coe_ofCLE_symm _root_.OAI.NumberTheory.Transcendence.Analytic.Chart.coe_subtype _root_.OAI.NumberTheory.Transcendence.Analytic.Chart.ofCLE_source _root_.OAI.NumberTheory.Transcendence.Analytic.Chart.ofCLE_target _root_.OAI.NumberTheory.Transcendence.Analytic.Chart.subtype_source _root_.OAI.NumberTheory.Transcendence.Analytic.Chart.subtype_target _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_ofHomeomorph _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_ofHomeomorph_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_ofLE _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_ofLE_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_refl _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_restr _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_restr_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_toOpenPartialHomeomorph _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_toOpenPartialHomeomorph_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_trans _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_trans_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.left_inv _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.map_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.map_target _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.ofHomeomorph_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.ofHomeomorph_target _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.ofLE_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.ofLE_target _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.prod_apply _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.prod_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.prod_symm_apply _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.prod_target _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.refl_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.refl_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.refl_target _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.restr_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.restr_target _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.right_inv _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.symm_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.symm_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.symm_target _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.trans_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.trans_target
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Categories of plot spaces

There are two categories here: smooth and holomorphic. The objects are
the same (bundled together with both plot structures).
-/

section

namespace OAI.NumberTheory.Transcendence.Analytic

open CategoryTheory

universe u

/-- Plot spaces with morphisms of regularity `k`. -/
structure PlotCat (k : Reg) where
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [plots : Plots carrier]

namespace PlotCat
variable {k l : Reg}

attribute [coe] carrier
instance instCoeSortType : CoeSort (PlotCat.{u} k) (Type u) := ⟨carrier⟩

attribute [instance] topology plots

@[implicit_reducible] def of (k : Reg) (X : Type u) [TopologicalSpace X] [Plots X] :
    PlotCat.{u} k :=
  ⟨X⟩

@[ext] structure Hom (X Y : PlotCat.{u} k) where
  toFun : X → Y
  regAt' : ∀ x, RegAt k toFun x

instance instCategory : Category (PlotCat k) where
  Hom := Hom
  id _ := ⟨id, fun _ => regAt_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun _ => (g.regAt' _).comp (f.regAt' _)⟩

variable {X Y Z : PlotCat.{u} k}

instance instFunLikeHomCarrier : FunLike (Hom X Y) X Y := ⟨Hom.toFun, fun _ _ => Hom.ext⟩

instance instFunLikeHomCarrier_1 : FunLike (X ⟶ Y) X Y := inferInstanceAs (FunLike (Hom X Y) X Y)

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

@[simp] theorem coe_id (X : PlotCat.{u} k) : (𝟙 X : X → X) = id := rfl

@[simp] theorem coe_comp (f : X ⟶ Y) (g : Y ⟶ Z) : ⇑(f ≫ g) = g ∘ f := rfl

theorem Hom.regAt (f : X ⟶ Y) (x : X) : RegAt k (fun y => f y) x := f.regAt' x

theorem Hom.continuous (f : X ⟶ Y) : Continuous (fun x => f x) :=
  continuous_iff_continuousAt.mpr fun _ => (f.regAt _).continuousAt

def Hom.toContinuousMap (f : X ⟶ Y) : C(X,Y) := ⟨_,f.continuous⟩

@[simp] theorem Hom.coe_toContinuousMap (f : X ⟶ Y) : ⇑f.toContinuousMap = f := rfl

section
variable {A B : Type u} [TopologicalSpace A] [Plots A] [TopologicalSpace B] [Plots B]
  (f : A → B) (hf : ∀ x, RegAt k f x)

def ofHom : of k A ⟶ of k B := ⟨f,hf⟩

@[simp] theorem coe_ofHom : ⇑(ofHom f hf) = f := rfl

end

/-- Underlying space. -/
@[implicit_reducible] def forgetTop (k : Reg) : PlotCat.{u} k ⥤ TopCat where
  obj X := .of X
  map f := TopCat.ofHom f.toContinuousMap
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem forgetTop_map (f : X ⟶ Y) : ⇑((forgetTop k).map f) = f := rfl

/-- Lower regularity. -/
@[implicit_reducible] def ofLE (le : l ≤ k) : PlotCat.{u} k ⥤ PlotCat.{u} l where
  obj X := of l X
  map f := ofHom f (fun x => (f.regAt x).mono le)
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem ofLE_map (le : l ≤ k) (f : X ⟶ Y) : ⇑((ofLE le).map f) = f := rfl

end PlotCat
end OAI.NumberTheory.Transcendence.Analytic
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Analytic_SCV
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holomorphic implies analytic in several variables

For a map from a finite-dimensional complex normed space into a complex Banach space,
analyticity at a point is equivalent to differentiability on a neighborhood (`analyticAt_iff`).
Also give criteria via separate differentiability (with continuity), and via a separating
family of linear probes on the target, e.g., point evaluations on a function space.

Idea: induct over the source coordinates, using one-variable Cauchy in the last coordinate;
the value in the interior depends jointly analytically on the coordinate and the boundary
data (in the uniform norm). Apply induction to show analytic dependence of that boundary data
on the preceding coordinates; use probes at each step so the Cauchy formula holds.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Metric Filter
open scoped Topology

variable {X Y E F : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]

section Boundary
/-! Cauchy reconstruction operator: linear in the boundary values and
analytic in the point. -/

variable {r : ℝ}

variable [CompleteSpace E] [CompleteSpace F]

lemma map_circleIntegral_aux (L : E →L[ℂ] F) {c : ℂ} {g : ℂ → E}
    (hg : CircleIntegrable g c r) :
    L (circleIntegral g c r) = circleIntegral (fun z ↦ L (g z)) c r := by
  simpa only [circleIntegral, map_smul] using (L.intervalIntegral_comp_comm hg.out).symm

end Boundary

lemma line_shift {f : X → E} (v : X) (x : X) (z : ℂ) :
    DifferentiableAt ℂ (fun t : ℂ ↦ f (x + t • v)) z ↔
      LineDifferentiableAt ℂ f (x + z • v) v := by
  rw [differentiableAt_iff_comp_const_add (b := z), neg_add_cancel]
  simp only [LineDifferentiableAt, add_smul, add_assoc]

lemma line_translate {f : X → E} {x d v : X} (h : LineDifferentiableAt ℂ f (x + d) v) :
    LineDifferentiableAt ℂ (fun q ↦ f (q + d)) x v := by
  simpa only [LineDifferentiableAt, add_right_comm x _ d] using h

lemma exists_box {x : X} {U : Set X} (hU : U ∈ 𝓝 x) (d : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ r : ℝ, 0 < r ∧
      ∀ q ∈ V, ∀ z ∈ closedBall (0 : ℂ) r, q + z • d ∈ U := by
  have ht : Tendsto (fun p : X × ℂ ↦ p.1 + p.2 • d) (𝓝 (x, 0)) (𝓝 x) := by
    refine Continuous.tendsto' ?_ _ _ (by simp)
    fun_prop
  obtain ⟨V, W, hV, hx, hW, h0, hs⟩ := mem_nhds_prod_iff'.mp (ht hU)
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds h0)
  exact ⟨V, hV, hx, r, hr, fun q hq z hz ↦ @hs (q,z) ⟨hq, hrW hz⟩⟩

end OAI.NumberTheory.Transcendence.Analytic
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Analytic_Wirtinger
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Wirtinger operators

Complex-linear and antilinear projections on real linear maps.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

/- Opt-in instances to speed up some scalar tower searches. -/
namespace QuickTower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

scoped instance (priority := high) tower : IsScalarTower ℝ ℂ E := by infer_instance
scoped instance (priority := high) comm : SMulCommClass ℝ ℂ E := by infer_instance

end QuickTower

open scoped QuickTower

namespace Wirtinger

open Complex (I)
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]

@[expose] def IsPlus (T : E →L[ℝ] F) : Prop := ∀ x, T (I • x) = I • T x
@[expose] def IsMinus (T : E →L[ℝ] F) : Prop := ∀ x, T (I • x) = -(I • T x)

variable {T : E →L[ℝ] F} {S : F →L[ℝ] G}

theorem cast_smul (r : ℝ) (x : E) : (r : ℂ) • x = r • x :=
  IsScalarTower.algebraMap_smul ℂ r x

theorem IsPlus.map_smul (h : IsPlus T) (z : ℂ) (x : E) : T (z • x) = z • T x := by
  rw [← Complex.re_add_im z]
  simp only [add_smul, mul_smul, cast_smul, map_add, _root_.map_smul, h _]

@[expose] def IsPlus.linear (h : IsPlus T) : E →L[ℂ] F where
  __ := T
  map_smul' := h.map_smul

@[simp] theorem isPlus_restrictScalars (T : E →L[ℂ] F) : IsPlus (T.restrictScalars ℝ) :=
  fun _ => T.map_smul _ _

theorem IsMinus.comp (hS : IsMinus S) (hT : IsPlus T) : IsMinus (S.comp T) := by
  intro x; simp [hT x, hS _]

theorem IsPlus.comp_minus (hS : IsPlus S) (hT : IsMinus T) : IsMinus (S.comp T) := by
  intro x; simp [hT x, hS _]

theorem IsMinus.comp_minus (hS : IsMinus S) (hT : IsMinus T) : IsPlus (S.comp T) := by
  intro x; simp [hT x, hS _]

/-- Projection on the complex-linear part. -/
def plus : (E →L[ℝ] F) →ₗ[ℂ] (E →L[ℝ] F) where
  toFun T := (2:ℂ)⁻¹ • (T - I • T.comp (I • ContinuousLinearMap.id ℝ E))
  map_add' _ _ := by simp [smul_add, add_sub_add_comm]
  map_smul' c _ := by
    simp only [RingHom.id_apply, ContinuousLinearMap.smul_comp]
    rw [smul_comm I c, ← smul_sub, smul_comm]

/-- Projection on the antilinear part. -/
def minus : (E →L[ℝ] F) →ₗ[ℂ] (E →L[ℝ] F) := LinearMap.id - plus

variable (T)

@[simp] theorem plus_add_minus : plus T + minus T = T := by simp [minus]

theorem plus_apply (x : E) :
    plus T x = (2:ℂ)⁻¹ • (T x - I • T (I • x)) := by rfl

theorem minus_apply (x : E) :
    minus T x = (2:ℂ)⁻¹ • (T x + I • T (I • x)) := by
  change T x - plus T x = _
  rw [plus_apply]
  module

theorem isPlus_plus : IsPlus (plus T) := by
  intro x
  rw [plus_apply, plus_apply, smul_comm I (2:ℂ)⁻¹, smul_sub I]
  simp [smul_smul, add_comm]

@[simp] theorem plus_smul (z : ℂ) (x : E) : plus T (z • x) = z • plus T x :=
  (isPlus_plus _).map_smul ..

variable {T}

theorem IsPlus.minus_eq (h : IsPlus T) : minus T = 0 := by ext x; simp [minus_apply, h x, smul_smul]
theorem IsPlus.plus_eq (h : IsPlus T) : plus T = T := by simpa [h.minus_eq] using plus_add_minus T

theorem plus_eq_self : plus T = T ↔ IsPlus T :=
  ⟨fun h => h ▸ isPlus_plus T, IsPlus.plus_eq⟩

theorem minus_eq_zero : minus T = 0 ↔ IsPlus T :=
  ⟨fun h => plus_eq_self.mp (by simpa [h] using plus_add_minus T), IsPlus.minus_eq⟩

@[simp] theorem plus_plus (T : E →L[ℝ] F) : plus (plus T) = plus T :=
  (isPlus_plus _).plus_eq
@[simp] theorem plus_restrictScalars (T : E →L[ℂ] F) :
    plus (T.restrictScalars ℝ) = T.restrictScalars ℝ := (isPlus_restrictScalars _).plus_eq

@[simp] theorem minus_plus (T : E →L[ℝ] F) : minus (plus T) = 0 :=
  (isPlus_plus _).minus_eq
@[simp] theorem minus_restrictScalars (T : E →L[ℂ] F) :
    minus (T.restrictScalars ℝ) = 0 := (isPlus_restrictScalars _).minus_eq

variable {f : E → F} {x : E}

theorem isPlus_fderiv (h : DifferentiableAt ℂ f x) : IsPlus (fderiv ℝ f x) := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact isPlus_restrictScalars _

theorem differentiableAt_iff (h : DifferentiableAt ℝ f x) :
    DifferentiableAt ℂ f x ↔ minus (fderiv ℝ f x) = 0 := by
  rw [minus_eq_zero]
  refine ⟨isPlus_fderiv, fun hf => ?_⟩
  exact (differentiableAt_iff_restrictScalars ℝ h).mpr ⟨hf.linear,rfl⟩

end Wirtinger
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Analytic_Conjugate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Complex conjugation and antiholomorphic maps

The space `Conjugate X` has the same underlying topological space, with
holomorphic plots conjugated.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

open Wirtinger
open scoped QuickTower

/-! ## Antiholomorphic maps on models -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]

/-- Every point near x has a conjugate-linear derivative. -/
@[expose] def ModelAntiAt (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ IsMinus (fderiv ℝ f y)

namespace ModelAntiAt

variable {f : E → F} {g : F → G} {x : E}

theorem differentiableAt (h : ModelAntiAt f x) : DifferentiableAt ℝ f x :=
  (Eventually.self_of_nhds h).1

theorem continuousAt (h : ModelAntiAt f x) : ContinuousAt f x := h.differentiableAt.continuousAt

theorem comp_analytic [CompleteSpace F] (hg : ModelAntiAt g (f x)) (hf : AnalyticAt ℂ f x) :
    ModelAntiAt (g ∘ f) x := by
  filter_upwards [hf.eventually_analyticAt, hf.continuousAt.tendsto.eventually hg] with y hf hg
  have hd := hf.differentiableAt.restrictScalars ℝ
  refine ⟨hg.1.comp y hd, ?_⟩
  rw [fderiv_comp y hg.1 hd]
  exact hg.2.comp (isPlus_fderiv hf.differentiableAt)

theorem analytic_comp [CompleteSpace G] (hf : ModelAntiAt f x) (hg : AnalyticAt ℂ g (f x)) :
    ModelAntiAt (g ∘ f) x := by
  filter_upwards [hf, hf.continuousAt.tendsto.eventually hg.eventually_analyticAt] with y hf hg
  have hd := hg.differentiableAt.restrictScalars ℝ
  refine ⟨hd.comp y hf.1, ?_⟩
  rw [fderiv_comp y hd hf.1]
  exact (isPlus_fderiv hg.differentiableAt).comp_minus hf.2

theorem of_isMinus {T : E →L[ℝ] F} (h : IsMinus T) : ModelAntiAt T x :=
  .of_forall fun _ => ⟨T.differentiableAt, by rwa [T.fderiv]⟩

end ModelAntiAt

theorem modelAntiAt_star [StarAddMonoid E] [StarModule ℝ E] [StarModule ℂ E] [ContinuousStar E]
    {x : E} : ModelAntiAt star x := by
  apply ModelAntiAt.of_isMinus (T := (starL' ℝ).toContinuousLinearMap)
  intro v
  change star _ = -(_ • star v)
  simp [star_smul]

end

variable {k : Reg} {m n : ℕ}

/-! ## Conjugate plots -/

/-- Same underlying topological space, conjugated plots. -/
@[expose] def Conjugate (X : Type*) := X

namespace Conjugate

variable {X : Type*}

/-- The canonical antiholomorphic map to the conjugate space. -/
@[expose] def up : X → Conjugate X := id

/-- The canonical antiholomorphic map from the conjugate space. -/
@[expose] def down : Conjugate X → X := id

@[simp] theorem down_up (x : X) : down (up x) = x := rfl
@[simp] theorem up_down (x : Conjugate X) : up (down x) = x := rfl

variable [TopologicalSpace X]

instance instTopologicalSpace : TopologicalSpace (Conjugate X) := ‹TopologicalSpace X›

@[expose] def homeomorph : X ≃ₜ Conjugate X :=
  { Homeomorph.refl X with toFun := up, invFun := down }

@[simp] theorem coe_homeomorph : ⇑(homeomorph (X := X)) = up := rfl
@[simp] theorem coe_homeomorph_symm : ⇑(homeomorph (X := X)).symm = down := rfl

@[fun_prop] theorem continuous_up : Continuous (up (X := X)) := homeomorph.continuous
@[fun_prop] theorem continuous_down : Continuous (down (X := X)) := homeomorph.symm.continuous

end Conjugate

variable {X : Type*} [TopologicalSpace X] [Plots X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y]
  {Z : Type*} [TopologicalSpace Z] [Plots Z]

/-- Antiholomorphic near a point. Compare `HolAt`; the only difference is a
conjugation in the plot test. See also `antiAt_iff_up`. -/
@[expose] def AntiAt (f : X → Y) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
    ∀ ⦃k : Reg⦄ ⦃n : ℕ⦄ ⦃p : Cn n → X⦄ ⦃t : Cn n⦄,
      p t = y → PlotAt k p t → PlotAt k (f ∘ p ∘ star) (star t)

@[expose] def AntiOn (f : X → Y) (s : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ s → AntiAt f x

variable {f f' : X → Y} {g : Y → Z} {x : X}

theorem AntiAt.continuousAt (h : AntiAt f x) : ContinuousAt f x := (Eventually.self_of_nhds h).1

theorem AntiAt.eventually (h : AntiAt f x) : ∀ᶠ y in 𝓝 x, AntiAt f y :=
  eventually_eventually_nhds.mpr h

theorem AntiAt.comp_plot {p : Cn n → X} {t : Cn n} (h : AntiAt f (p t)) (hp : PlotAt k p t) :
    PlotAt k (f ∘ p ∘ star) (star t) :=
  (Eventually.self_of_nhds h).2 rfl hp

theorem AntiAt.smoothAt (h : AntiAt f x) : SmoothAt f x := by
  filter_upwards [h.eventually] with y h
  refine ⟨h.continuousAt, ?_⟩
  rintro k hk n p t rfl hp
  obtain rfl := Reg.le_smooth.mp hk
  have hs : ModelRegAt .smooth star t := SmoothNear.of_contDiff (starL' ℝ).contDiff
  simpa [Function.comp_def] using (h.comp_plot hp).precomp hs

theorem AntiAt.comp (hg : AntiAt g (f x)) (hf : AntiAt f x) : HolAt (g ∘ f) x := by
  filter_upwards [hf.eventually, hf.continuousAt.tendsto.eventually hg] with y hf hg
  refine ⟨hg.1.comp hf.continuousAt, ?_⟩
  rintro _ _ _ _ _ rfl hp
  simpa [Function.comp_def] using hg.2 (by simp) (hf.comp_plot hp)

theorem AntiAt.comp_hol (hg : AntiAt g (f x)) (hf : HolAt f x) : AntiAt (g ∘ f) x := by
  filter_upwards [hf.eventually, hf.continuousAt.tendsto.eventually hg] with y hf hg
  refine ⟨hg.1.comp hf.continuousAt, ?_⟩
  rintro _ _ p _ rfl hp
  exact hg.2 (p := f ∘ p) rfl (hf.comp_plot_of_le (Reg.le_hol _) hp)

theorem RegAt.comp_anti (hg : HolAt g (f x)) (hf : AntiAt f x) : AntiAt (g ∘ f) x := by
  filter_upwards [hf.eventually, hf.continuousAt.tendsto.eventually hg] with y hf hg
  refine ⟨hg.1.comp hf.continuousAt, ?_⟩
  rintro _ _ _ _ rfl hp
  exact hg.2 (Reg.le_hol _) (by simp) (hf.comp_plot hp)

open Conjugate

variable {s t : Set X} {u : Set Y}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]

theorem ModelAntiAt.congr {f g : E → F} {x} (h : ModelAntiAt f x) (he : f =ᶠ[𝓝 x] g) :
    ModelAntiAt g x := by
  filter_upwards [h, eventually_eventually_nhds.mpr he] with y h he
  change f =ᶠ[𝓝 y] g at he
  exact ⟨h.1.congr_of_eventuallyEq he.symm, by rw [← he.fderiv_eq]; exact h.2⟩

end

open scoped ComplexConjugate

end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Blowup_Atlas
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building a terminal object from charts

Consider a property of test maps `Y → X` that is local on the source,
e.g. making a particular ideal Cartier. We want a terminal object among
tests. Sometimes it's easier to construct terminal objects on an atlas,
i.e., on each of a family of open conditions on tests.

We'll glue using Mathlib's colimit for locally directed systems of opens,
indexed by finite conjunctions of the conditions.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TerminalAtlas
universe u

variable {X Y Z W : Scheme.{u}}

variable {ι : Type u}

section gluing
variable [Preorder ι]

lemma isLocallyDirected (F : ι ⥤ Scheme.{u})
    [∀ {i j} (e : i ⟶ j), IsOpenImmersion (F.map e)]
    (h : ∀ {i j k} (ei : i ⟶ k) (ej : j ⟶ k) (x : F.obj i) (y : F.obj j),
      F.map ei x = F.map ej y →
      ∃ (l : ι) (a : l ⟶ i) (_ : l ⟶ j), x ∈ Set.range (F.map a)) :
    (F ⋙ Scheme.forget).IsLocallyDirected where
  cond := by
    intro i j k ei ej (x : F.obj i) (y : F.obj j) (he : F.map ei x = F.map ej y)
    obtain ⟨l,a,b,z,hz⟩ := h ei ej x y he
    refine ⟨l,a,b,z,hz,(F.map ej).isOpenEmbedding.injective ?_⟩
    change F.map ej (F.map b z) = _
    rw [← Scheme.Hom.comp_apply, ← F.map_comp, Subsingleton.elim (b ≫ ej) (a ≫ ei),
      F.map_comp, Scheme.Hom.comp_apply, hz, he]

end gluing

end OAI.NumberTheory.Transcendence.TerminalAtlas
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Blowup_Ring
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ring of a blowup chart

An API for the affine blowup algebra `R[I/a]`, characterized by
`IsBlowupRing I a φ`. We use fractions rather than graded algebras.
-/

section

open scoped nonZeroDivisors

namespace AlgebraicGeometry

variable {R B S : Type*} [CommRing R] [CommRing B] [CommRing S]

structure IsBlowupRing (I : Ideal R) (a : R) (φ : R →+* B) : Prop where
  mem : a ∈ I
  regular : φ a ∈ B⁰
  dvd (b : R) (hb : b ∈ I) : φ a ∣ φ b
  kernel {b : R} (h : φ b = 0) : ∃ n : ℕ, a ^ n * b = 0
  generated (T : Subring B)
    (h : ∀ b ∈ I, ∀ x : B, φ a * x = φ b → x ∈ T) : T = ⊤

namespace IsBlowupRing

variable {I : Ideal R} {a : R} {φ : R →+* B}

section graphs

variable (φ) (ψ : R →+* S) (a)

def graph : Subring (B × S) where
  carrier := {x | ∃ (n : ℕ) (b : R), φ a ^ n * x.1 = φ b ∧ ψ a ^ n * x.2 = ψ b}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨0,1,by simp⟩
  add_mem' := by
    rintro x y ⟨m,b,hx,hx'⟩ ⟨n,c,hy,hy'⟩
    refine ⟨m+n, a^n*b + a^m*c, ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, ← hx, ← hy, Prod.fst_add, mul_add, pow_add]
      rw [mul_assoc _ _ x.1, mul_left_comm _ _ x.1, mul_assoc]
    · simp only [map_add, map_mul, map_pow, ← hx', ← hy', Prod.snd_add, mul_add, pow_add]
      rw [mul_assoc _ _ x.2, mul_left_comm _ _ x.2, mul_assoc]
  mul_mem' := by
    rintro x y ⟨m,b,hx,hx'⟩ ⟨n,c,hy,hy'⟩
    refine ⟨m+n, b*c, ?_, ?_⟩
    · rw [map_mul, ← hx, ← hy, Prod.fst_mul, pow_add, mul_mul_mul_comm]
    · rw [map_mul, ← hx', ← hy', Prod.snd_mul, pow_add, mul_mul_mul_comm]
  neg_mem' := by
    rintro x ⟨m,b,hx,hx'⟩
    exact ⟨m,-b,by simp [hx,hx']⟩

end graphs

lemma exists_map (h : IsBlowupRing I a φ) (ψ : R →+* S) (hψ : ψ a ∈ S⁰)
    (hd : ∀ b ∈ I, ψ a ∣ ψ b) :
    ∃ f : B →+* S, f.comp φ = ψ := by
  let T := graph a φ ψ
  let g := (RingHom.fst B S).comp T.subtype
  let k := (RingHom.snd B S).comp T.subtype
  have surj : Function.Surjective g := by
    rw [← RingHom.range_eq_top]
    refine h.generated _ fun b hb x e ↦ ?_
    obtain ⟨y,ey⟩ := hd b hb
    exact ⟨⟨(x,y),1,b,by rw [pow_one]; exact e,
      by rw [pow_one]; exact ey.symm⟩,rfl⟩
  have inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x,y⟩,n,b,hx,hy⟩ (e : x = 0)
    change φ a ^ n * x = φ b at hx
    change ψ a ^ n * y = ψ b at hy
    apply Subtype.ext
    refine Prod.ext e ?_
    change y = 0
    obtain ⟨m,hm⟩ := h.kernel (by rw [← hx, e, mul_zero])
    refine mem_nonZeroDivisors_iff_left.mp (pow_mem hψ (m+n)) y ?_
    rw [pow_add, mul_assoc, hy, ← map_pow, ← map_mul, hm, map_zero]
  let e := RingEquiv.ofBijective g ⟨inj,surj⟩
  refine ⟨k.comp e.symm.toRingHom, RingHom.ext fun b ↦ ?_⟩
  let t : T := ⟨(φ b, ψ b),0,b,by simp⟩
  change k (e.symm (e t)) = k t
  rw [RingEquiv.symm_apply_apply]

lemma unique (h : IsBlowupRing I a φ) {ψ : R →+* S} (hψ : ψ a ∈ S⁰)
    {f g : B →+* S} (hf : f.comp φ = ψ) (hg : g.comp φ = ψ) : f = g := by
  have hfg : f.eqLocus g = ⊤ := by
    refine h.generated _ fun b _ x hx ↦ ?_
    change f x = g x
    apply (mul_cancel_left_mem_nonZeroDivisors hψ).mp
    have hf' b : f (φ b) = ψ b := DFunLike.congr_fun hf _
    have hg' b : g (φ b) = ψ b := DFunLike.congr_fun hg _
    calc
      _ = ψ b := by rw [← hf', ← map_mul, hx, hf']
      _ = _ := by rw [← hg' a, ← map_mul, hx, hg']
  exact RingHom.ext fun _ ↦ hfg.ge trivial

section construct

variable (I a) (ψ : R →+* S)

/-- The subring generated by fractions `b/a`. Intended when `a` maps to a unit
and `a ∈ I`. -/
def subring : Subring S :=
  Subring.closure {x | ∃ b ∈ I, ψ a * x = ψ b}

variable {I a}

def toSubring (ha : a ∈ I) : R →+* subring I a ψ :=
  ψ.codRestrict _ fun r ↦ Subring.subset_closure
    ⟨a*r,I.mul_mem_right r ha,(map_mul ψ a r).symm⟩

lemma isBlowupRing_toSubring (ha : a ∈ I) (hu : IsUnit (ψ a))
    (hk : ∀ b, ψ b = 0 → ∃ n : ℕ, a ^ n * b = 0) :
    IsBlowupRing I a (toSubring ψ ha) where
  mem := ha
  regular := mem_nonZeroDivisors_iff_left.mpr fun _ e ↦ Subtype.ext <|
    hu.mul_right_inj.mp ((congrArg Subtype.val e).trans (mul_zero _).symm)
  dvd b hb := by
    obtain ⟨x,hx⟩ := (hu.dvd : ψ a ∣ ψ b)
    exact ⟨⟨x,Subring.subset_closure ⟨b,hb,hx.symm⟩⟩, Subtype.ext hx⟩
  kernel h := hk _ (congrArg Subtype.val h)
  generated T h := by
    have hle : subring I a ψ ≤ T.map (subring I a ψ).subtype := by
      refine Subring.closure_le.mpr ?_
      rintro x hx
      have hx' : x ∈ subring I a ψ := Subring.subset_closure hx
      obtain ⟨b,hb,e⟩ := hx
      exact ⟨⟨x,hx'⟩, h b hb _ (Subtype.ext e), rfl⟩
    refine top_le_iff.mp fun x _ ↦ ?_
    obtain ⟨y,hy,e⟩ := hle x.2
    exact (show y = x from Subtype.ext e) ▸ hy

end construct

universe u

lemma existence {R : Type u} [CommRing R] (I : Ideal R) (a : R) (ha : a ∈ I) :
    ∃ (B : Type u) (_ : CommRing B) (φ : R →+* B), IsBlowupRing I a φ := by
  refine ⟨_,_,_,isBlowupRing_toSubring (algebraMap R (Localization.Away a)) ha
    (IsLocalization.Away.algebraMap_isUnit a) fun b hb ↦ ?_⟩
  obtain ⟨⟨_,n,rfl⟩,e⟩ := (IsLocalization.map_eq_zero_iff (.powers a) _ _).mp hb
  exact ⟨n,e⟩

lemma map_ideal (h : IsBlowupRing I a φ) : I.map φ = Ideal.span {φ a} := by
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr fun b hb ↦ Ideal.mem_span_singleton.mpr (h.dvd b hb)
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ h.mem))

end IsBlowupRing

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Ideal_Line
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective Cartier ideals to line bundles -/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

open OAI.NumberTheory.Transcendence

variable {X : Scheme.{0}} {I : X.IdealSheafData}

section

variable {A : Type*} [CommRing A] {a b : A}

lemma span_le_mul_iff (ha : a ∈ A⁰) :
    Ideal.span {a} ≤ Ideal.span {a * b} ↔ IsUnit b := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change a ∈ Ideal.span {a * b} ↔ _
  rw [Ideal.mem_span_singleton, isUnit_iff_exists_inv]
  exact exists_congr fun c ↦ by
    rw [mul_assoc]
    conv_rhs => rw [← mul_cancel_left_mem_nonZeroDivisors ha, mul_one]
    exact eq_comm

lemma exists_unit_of_span_eq (ha : a ∈ A⁰) (h : Ideal.span {a} = Ideal.span {b}) :
    ∃ u, IsUnit u ∧ u * a = b := by
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp
    (h.ge (Ideal.subset_span (Set.mem_singleton b)))
  exact ⟨c, (span_le_mul_iff ha).mp h.le, mul_comm ..⟩

end

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projective space as a scheme: definitions

Foundations used e.g. in reductions to smooth projective varieties for paper 1.

* `PSpace`: projective space over ℤ, with structural map proper
* `IsProjective`, `IsQuasiProjective`: strong versions, with global embedding

Consequences such as `IsProjective.isProper` are explicit theorems, not global
instances, to limit typeclass search impact. The scheme definitions are in
universe 0 like the geometric statements elsewhere in this project.
-/

section

open CategoryTheory Limits
noncomputable section

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X S : Scheme.{0}}

section
variable (ι : Type) [Finite ι]
variable (R : Type) [CommRing R]
local notation "𝒜" => MvPolynomial.homogeneousSubmodule ι R

theorem proper_aux :
    IsProper (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))) := by
  let : IsScalarTower R (𝒜 0) (MvPolynomial ι R) :=
    IsScalarTower.of_algebraMap_eq' (R := R) (S := 𝒜 0) (A := MvPolynomial ι R) (by ext; rfl)
  let : Algebra.FiniteType (𝒜 0) (MvPolynomial ι R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))) := by
    apply IsClosedImmersion.spec_of_surjective
    change Function.Surjective (algebraMap R (𝒜 0))
    rintro ⟨p, hp⟩
    rw [MvPolynomial.homogeneousSubmodule_zero] at hp
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp hp
    exact ⟨n, Subtype.ext hn⟩
  infer_instance

end

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Ideal_Colon
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ideal quotients -/

section
noncomputable section

open CategoryTheory
open scoped nonZeroDivisors

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Colon with denominator an ideal. -/
def quotBy (I J : Ideal R) : Ideal R := I.colon J

variable {I J K : Ideal R}

lemma mem_quotBy {a : R} : a ∈ I.quotBy J ↔ ∀ b ∈ J, a * b ∈ I :=
  Submodule.mem_colon

lemma mem_quotBy_span_singleton {a b : R} :
    a ∈ I.quotBy (span {b}) ↔ a * b ∈ I :=
  mem_colon_span_singleton

lemma le_quotBy_iff : K ≤ I.quotBy J ↔ K * J ≤ I :=
  ⟨fun h ↦ mul_le.mpr fun _ ha _ hb ↦ mem_quotBy.mp (h ha) _ hb,
   fun h _ ha ↦ mem_quotBy.mpr fun _ hb ↦ h (mul_mem_mul ha hb)⟩

lemma le_quotBy : I ≤ I.quotBy J :=
  le_quotBy_iff.mpr mul_le_left

variable (I J K)

lemma quotBy_sup : I.quotBy (J ⊔ K) = I.quotBy J ⊓ I.quotBy K :=
  eq_of_forall_le_iff fun _ ↦ by rw [le_quotBy_iff, mul_sup, sup_le_iff,
    le_inf_iff, le_quotBy_iff, le_quotBy_iff]

lemma bot_quotBy_span_eq_bot (x : R) :
    (⊥ : Ideal R).quotBy (span {x}) = ⊥ ↔ x ∈ R⁰ := by
  rw [← le_bot_iff, mem_nonZeroDivisors_iff_right]
  exact ⟨fun h _ e ↦ h (mem_quotBy_span_singleton.mpr e),
    fun h _ e ↦ h _ (mem_quotBy_span_singleton.mp e)⟩

lemma _root_.IsLocalization.map_quotBy (M : Submonoid R) (A : Type*) [CommRing A]
    [Algebra R A] [IsLocalization M A] (I : Ideal R) {J : Ideal R} (hJ : J.FG) :
    (I.quotBy J).map (algebraMap R A) =
      (I.map (algebraMap R A)).quotBy (J.map (algebraMap R A)) := by
  induction J, hJ using Submodule.fg_induction with
  | singleton x =>
    change (I.quotBy (span {x})).map _ = (I.map _).quotBy ((span {x}).map _)
    rw [Ideal.map_span, Set.image_singleton]
    apply (Function.LeftInverse.injective (IsLocalization.map_under M A))
    ext y
    rw [mem_under, mem_under, mem_quotBy_span_singleton, ← map_mul,
      IsLocalization.algebraMap_mem_map_algebraMap_iff M,
      IsLocalization.algebraMap_mem_map_algebraMap_iff M]
    simp only [mem_quotBy_span_singleton, mul_assoc]
  | sup J₁ J₂ _ _ ih₁ ih₂ =>
    rw [Ideal.map_sup, quotBy_sup, quotBy_sup, IsLocalization.map_inf M, ih₁, ih₂]

end Ideal

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} {x : X}

/-- Ideal quotient (in quasi-coherent ideals); agrees stalkwise when the denominator is FG. -/
def quotBy (I J : X.IdealSheafData) : X.IdealSheafData :=
  ⨆ K : {K // K * J ≤ I}, K.val

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Blowup_Proper
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Projective embeddings of blowups

If sections of some line bundle generate a center, the corresponding
map of the blowup into relative projective space is a closed immersion.
We argue by identifying the scheme-theoretic image: the incidence equations
descend to the image, implying that the center pulls back to a locally
principal ideal; a schematic density argument using the annihilator of this
ideal then shows it's Cartier.

Consequently blowups with finite-type center are proper. -/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

variable {T U : Scheme.{0}}

namespace AlgebraicGeometry

open Scheme IdealSheafData

variable {ι : Type}

lemma ker_toImage {X Y : Scheme.{0}} (f : X ⟶ Y) : f.toImage.ker = ⊥ := by
  have ke : f.imageι.ker = f.ker := f.ker.ker_subschemeι
  let i := f.toImage.imageι
  have le : (i ≫ f.imageι).ker ≤ f.imageι.ker := by
    rw [ke]
    have e : f.toImage.toImage ≫ i ≫ f.imageι = f := by simp [i]
    exact (map_bot _).ge.trans (((map_gc _).monotone_u bot_le).trans
      ((Hom.ker_comp _ _).ge.trans (congrArg Hom.ker e).le))
  let a := IsClosedImmersion.lift _ _ le
  have e : a ≫ i = 𝟙 _ := by
    rw [← cancel_mono f.imageι, Category.assoc, Category.id_comp]
    exact IsClosedImmersion.lift_fac ..
  apply le_bot_iff.mp
  have ei : i.ker = f.toImage.ker := f.toImage.ker.ker_subschemeι
  rw [← ei, ← map_bot i]
  exact ((map_gc _).monotone_u bot_le).trans
    ((Hom.ker_comp a i).ge.trans (by rw [e, ← map_bot, IdealSheafData.map_id]))

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concrete cochain complexes

This is a lightweight interface to ℤ-graded cochain complexes of abelian groups.
See the Mathlib bridge for compatibility with `CochainComplex` in Mathlib.
We represent them concretely to permit
* mixed-universe maps (e.g., between Godement resolutions resized to
  different universes),
* explicit cycle manipulations with low defeq overhead through many
  iterated complexes, cones, pushforwards and changes of scalars.

`d` is indexed by *both* degrees, and an equality rather than a support
condition; this convention is used throughout `OAI.NumberTheory.Transcendence.Cx`.

`X ⟶ₖ Y` is a cochain map; `X ⟶ Y` is available too (definitionally
the same) if universes align. Compositions are `g.comp f` (`f ≫ g`
also for aligned universes). `ext` for maps gives element-wise goals.

`X.Cycle`, `X.Bdry` are cocycle and coboundary predicates.
`X.H i` is the cohomology group (opaque API). Use `X.cl x` for the
class of a cocycle `x` (function totalized to permit rewriting).
For a cochain map `f` use `f.H i` for the induced map on cohomology;
`f.Qiso` says it's a quasi-isomorphism.
Given `a : X.H i` use `obtain ⟨x, hx, rfl⟩ := X.cl_surj a`.
`apply Cx.H_ext; intro x hx; simp [hx]` tests equality of two maps
from cohomology on such classes and simplifies (provide known
cocycles `hx` as simp arguments).
-/

section

open CategoryTheory

universe u v w u'

namespace OAI.NumberTheory.Transcendence

/-- A cochain complex of abelian groups. -/
structure Cx where
  /-- Terms. -/
  E : ℤ → AddCommGrpCat.{u}
  /-- Differential. -/
  d {i j} (h : i + 1 = j) : E i →+ E j
  /-- d² = 0. -/
  d_d {i j k} (h : i + 1 = j) (g : j + 1 = k) (x : E i) : d g (d h x) = 0

attribute [simp] Cx.d_d

/-- A cochain map, possibly between universes. -/
structure Cx.Hom (X : Cx.{u}) (Y : Cx.{v}) where
  /-- Component maps. -/
  f (i : ℤ) : X.E i →+ Y.E i
  /-- Commutation with d. -/
  comm {i j} (h : i + 1 = j) (x : X.E i) : Y.d h (f i x) = f j (X.d h x)

scoped infixr:10 " ⟶ₖ " => Cx.Hom

attribute [simp] Cx.Hom.comm

namespace Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}

namespace Hom

lemma f_injective : Function.Injective (f : (X ⟶ₖ Y) → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext]
lemma ext {f g : X ⟶ₖ Y} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  f_injective (funext fun i => AddMonoidHom.ext (h i))

@[implicit_reducible] def id (X : Cx) : X ⟶ₖ X where
  f _ := AddMonoidHom.id _
  comm _ _ := rfl

def comp (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) : X ⟶ₖ Z where
  f i := (g.f i).comp (f.f i)
  comm _ _ := by simp

@[simp] lemma id_f (i : ℤ) : (id X).f i = AddMonoidHom.id _ := rfl

@[simp] lemma comp_f (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) (i : ℤ) :
    (g.comp f).f i = (g.f i).comp (f.f i) := rfl

@[simp] lemma id_comp (f : X ⟶ₖ Y) : (id Y).comp f = f := rfl
@[simp] lemma comp_id (f : X ⟶ₖ Y) : f.comp (id X) = f := rfl
lemma comp_assoc (h : Z ⟶ₖ W) (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

instance instZero : Zero (X ⟶ₖ Y) := ⟨⟨0, by simp⟩⟩
instance instAdd : Add (X ⟶ₖ Y) := ⟨fun f g => ⟨f.f + g.f, by simp⟩⟩
instance instNeg : Neg (X ⟶ₖ Y) := ⟨fun f => ⟨-f.f, by simp⟩⟩
instance instSub : Sub (X ⟶ₖ Y) := ⟨fun f g => ⟨f.f - g.f, by simp⟩⟩
instance instSMulNat : SMul ℕ (X ⟶ₖ Y) := ⟨fun n f => ⟨n • f.f, by simp⟩⟩
instance instSMulInt : SMul ℤ (X ⟶ₖ Y) := ⟨fun n f => ⟨n • f.f, by simp⟩⟩

instance instAddCommGroup : AddCommGroup (X ⟶ₖ Y) :=
  Function.Injective.addCommGroup f f_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_f (i : ℤ) : (0 : X ⟶ₖ Y).f i = 0 := rfl
@[simp] lemma add_f (f g : X ⟶ₖ Y) (i : ℤ) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f (f : X ⟶ₖ Y) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f (f g : X ⟶ₖ Y) (i : ℤ) : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma nsmul_f (f : X ⟶ₖ Y) (i : ℤ) (n : ℕ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma zsmul_f (f : X ⟶ₖ Y) (i : ℤ) (n : ℤ) : (n • f).f i = n • f.f i := rfl

@[simp] lemma comp_zero (g : Y ⟶ₖ Z) : g.comp (0 : X ⟶ₖ Y) = 0 := by ext; simp
@[simp] lemma zero_comp (f : X ⟶ₖ Y) : (0 : Y ⟶ₖ Z).comp f = 0 := by ext; simp
lemma add_comp (g h : Y ⟶ₖ Z) (f : X ⟶ₖ Y) :
    (g + h).comp f = g.comp f + h.comp f := by ext; simp
lemma comp_add (g : Y ⟶ₖ Z) (f h : X ⟶ₖ Y) :
    g.comp (f + h) = g.comp f + g.comp h := by ext; simp

end Hom

instance instCategory : Category.{u} Cx.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance instPreadditive : Preadditive Cx where
  homGroup _ _ := Hom.instAddCommGroup
  add_comp _ _ _ f g h := h.comp_add f g
  comp_add _ _ _ f g h := g.add_comp h f

@[simp] lemma id_f (i : ℤ) : Hom.f (𝟙 X) i = AddMonoidHom.id _ := rfl

@[simp] lemma comp_f {Y Z : Cx.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).f i = (g.f i).comp (f.f i) := rfl

lemma comp_eq {Y Z : Cx.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ g = g.comp f := rfl

section
variable {Y : Cx.{u}}

@[ext]
lemma cat_ext {f g : X ⟶ Y} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  Hom.ext h

-- Syntactic variants of simp lemmas; allow `X ⟶ₖ Y` or `X ⟶ Y`.
@[simp] lemma zero_f (i : ℤ) : (0 : X ⟶ Y).f i = 0 := rfl
@[simp] lemma add_f (f g : X ⟶ Y) (i : ℤ) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f (f : X ⟶ Y) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f (f g : X ⟶ Y) (i : ℤ) : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma nsmul_f (f : X ⟶ Y) (i : ℤ) (n : ℕ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma zsmul_f (f : X ⟶ Y) (i : ℤ) (n : ℤ) : (n • f).f i = n • f.f i := rfl

end

variable {i j k : ℤ}

/-- Cocycles in `X.E i`. -/
def Cycle (X : Cx) (x : X.E i) : Prop := X.d rfl x = 0
/-- Coboundaries in `X.E i`. -/
def Bdry (X : Cx) (x : X.E i) : Prop :=
  ∃ y, X.d (sub_add_cancel i 1) y = x

lemma cycle_iff (h : i + 1 = j) (x : X.E i) : X.Cycle x ↔ X.d h x = 0 := by subst j; rfl

lemma bdry_iff (h : i + 1 = j) (x : X.E j) : X.Bdry x ↔ ∃ y, X.d h y = x := by
  obtain rfl : i = j - 1 := by omega
  rfl

lemma Cycle.d_zero {x : X.E i} (hx : X.Cycle x) (h : i + 1 = j) : X.d h x = 0 :=
  (cycle_iff h x).mp hx

lemma Bdry.cycle {x : X.E i} (hx : X.Bdry x) : X.Cycle x := by
  rcases hx with ⟨y, rfl⟩; exact d_d ..

@[simp] lemma bdry_d (h : i + 1 = j) (x : X.E i) : X.Bdry (X.d h x) :=
  (bdry_iff h _).mpr ⟨_, rfl⟩
@[simp] lemma cycle_d (h : i + 1 = j) (x : X.E i) : X.Cycle (X.d h x) :=
  d_d ..

def cycles (X : Cx) (i : ℤ) : AddSubgroup (X.E i) := (X.d rfl).ker
def boundaries (X : Cx) (i : ℤ) : AddSubgroup (X.E i) :=
  (X.d (sub_add_cancel i 1)).range

@[simp] lemma mem_cycles (x : X.E i) : x ∈ X.cycles i ↔ X.Cycle x := Iff.rfl
@[simp] lemma mem_boundaries (x : X.E i) : x ∈ X.boundaries i ↔ X.Bdry x := Iff.rfl

section
variable {x y : X.E i}

@[simp] lemma cycle_zero : X.Cycle (0 : X.E i) := (X.cycles i).zero_mem

lemma Cycle.add (hx : X.Cycle x) (hy : X.Cycle y) : X.Cycle (x + y) := (X.cycles i).add_mem hx hy
lemma Cycle.sub (hx : X.Cycle x) (hy : X.Cycle y) : X.Cycle (x - y) := (X.cycles i).sub_mem hx hy
lemma Cycle.neg (hx : X.Cycle x) : X.Cycle (-x) := (X.cycles i).neg_mem hx
lemma Cycle.zsmul (hx : X.Cycle x) (n : ℤ) : X.Cycle (n • x) := (X.cycles i).zsmul_mem hx n

@[simp] lemma bdry_zero : X.Bdry (0 : X.E i) := (X.boundaries i).zero_mem

lemma Bdry.zsmul (hx : X.Bdry x) (n : ℤ) : X.Bdry (n • x) := (X.boundaries i).zsmul_mem hx n

lemma Cycle.map (hx : X.Cycle x) (f : X ⟶ₖ Y) : Y.Cycle (f.f i x) := by
  unfold Cycle; rw [f.comm, hx.d_zero, map_zero]

lemma Bdry.map (hx : X.Bdry x) (f : X ⟶ₖ Y) : Y.Bdry (f.f i x) := by
  obtain ⟨z, rfl⟩ := hx
  rw [← f.comm]
  exact bdry_d ..

end

end Cx
end OAI.NumberTheory.Transcendence

end

section
noncomputable section

open CategoryTheory
universe u v w u'

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}
  {i j k : ℤ}

/-!
Implementation trick: keep H mostly opaque, for efficiency across many
layers of nested objects, but ensure `n •` with n : ℤ is definitionally
action by `n • id` (to avoid Module ℤ diamonds later).
The HCore names are internal.
-/
namespace HCore

def Ty (X : Cx) (i : ℤ) : Type _ :=
  X.cycles i ⧸ ((X.boundaries i).comap (X.cycles i).subtype)

@[implicit_reducible] def grp (X : Cx) (i : ℤ) : AddCommGroup (Ty X i) := by
  unfold Ty
  infer_instance

attribute [local instance] grp

def map (f : X ⟶ₖ Y) (i : ℤ) : Ty X i →+ Ty Y i :=
  QuotientAddGroup.map _ _
    (((f.f i).comp (X.cycles i).subtype).codRestrict (Y.cycles i)
      (fun x => Cycle.map x.2 f))
    (fun _ hx => Bdry.map hx f)

lemma compat (n : ℤ) (a : Ty X i) : map (n • Hom.id X) i a = n • a := by rfl

@[expose, implicit_reducible] def reset {A : Type*} [g : AddCommGroup A]
    (f : ℤ → A → A) (eq : ∀ n a, f n a = n • a) : AddCommGroup A :=
  { g with
    zsmul := f
    zsmul_zero' := by
      intro a
      change f 0 a = 0
      rw [eq]
      exact SubNegMonoid.zsmul_zero' a
    zsmul_succ' := by
      intro n a
      change f n.succ a = f n a + a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_succ' n a
    zsmul_neg' := by
      intro n a
      change f (Int.negSucc n) a = -f n.succ a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_neg' n a }

@[expose, implicit_reducible] def group (X : Cx) (i : ℤ) : AddCommGroup (Ty X i) :=
  reset (fun n a => map (n • Hom.id X) i a) compat

end HCore

/-- Cohomology group (concrete cycles modulo boundaries). -/
@[expose, implicit_reducible] def H (X : Cx) (i : ℤ) : AddCommGrpCat :=
  @AddCommGrpCat.of (HCore.Ty X i) (HCore.group X i)

def cyclesCl (X : Cx) (i : ℤ) : X.cycles i →+ X.H i :=
  QuotientAddGroup.mk' _

/-- Class in cohomology, for cocycles. Off cocycles we put 0 by convention
(this default lets us rewrite the argument of `cl` without dependent rewrites). -/
def cl (X : Cx) (x : X.E i) : X.H i := by
  classical exact if hx : X.Cycle x then X.cyclesCl i ⟨x, hx⟩ else 0

-- Smooth `simp` side conditions involving Cycle.
attribute [simp] Cycle.map Cycle.add Cycle.sub Cycle.neg Cycle.zsmul

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Point_Residue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Residue points

Notation close to `Point.Local`, adapted to field-valued points.
`X.ptRes x` is the canonical point with values in `X.residueField x`.
`a.evalRes` is the map on residue fields for a field-valued point.

Also the `Sp` bridges: `Sp.osEquiv`, `Sp.resEquiv` for stalks and
residue fields of affines, compatible with `.ptOs` and `.ptRes`.
And field-of-definition criteria, including for pullbacks.

As with maps on stalks, when specifying the point in a dependent
expression such as the domain of `evalRes`, try the primed version
to avoid depending on defeq at non-default transparency.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {K L : Type u} [Field K] [Field L]
variable {R A : Type u} [CommRing R] [CommRing A]

namespace Scheme

namespace Hom

variable (f : X ⟶ Y)

/-- Induced residue field map. -/
def mapRes (x : X) : Y.residueField (f x) →+* X.residueField x :=
  (f.residueFieldMap x).hom

/-- Induced residue field map at specified points. -/
def mapRes' (x : X) (y : Y) (h : f x = y) : Y.residueField y →+* X.residueField x :=
  h ▸ f.mapRes x

end Hom

end Scheme

open Scheme.pt

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Dimension
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dimension and transcendence degree for schemes

`Order.height x` is dimension of the closure, `Order.coheight x`
dimension of stalk; both in ℕ∞. `topologicalKrullDim X = Order.krullDim X`,
supremum of heights or coheights in `WithBot ℕ∞`.

For schemes locally of finite type over a field:

* height equals residual transcendence degree;
* height plus codimension in any larger irreducible subset
  equals height of that subset;
* finite dimension if quasi-compact.
-/

section

noncomputable section

open CategoryTheory

namespace RingHom

universe u

variable {R A : Type*} [CommRing R] [CommRing A]

def trdegENat (f : R →+* A) : ℕ∞ :=
  letI := f.toAlgebra
  (Algebra.trdeg R A).toENat

lemma trdegENat_algebraMap (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    (algebraMap R A).trdegENat = (Algebra.trdeg R A).toENat := by
  unfold trdegENat
  rw [toAlgebra_algebraMap]

lemma trdegENat_comp {B : Type*} [CommRing B] [Nontrivial R] [NoZeroDivisors B]
    (f : R →+* A) (g : A →+* B) (hf : Function.Injective f) (hg : Function.Injective g) :
    (g.comp f).trdegENat = f.trdegENat + g.trdegENat := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have h := congrArg Cardinal.toENat (lift_trdeg_add_eq R A B)
  simpa [trdegENat] using h.symm

variable {K L M : Type*} [Field K] [Field L] [Field M]

lemma trdegENat_comp_field (f : K →+* L) (g : L →+* M) :
    (g.comp f).trdegENat = f.trdegENat + g.trdegENat :=
  trdegENat_comp f g f.injective g.injective

lemma trdegENat_of_finite [Nontrivial R] {f : R →+* A} (h : f.Finite) : f.trdegENat = 0 := by
  let := f.toAlgebra
  have : Module.Finite R A := h
  simp [trdegENat, trdeg_eq_zero]

lemma trdegENat_of_surjective [Nontrivial R] {f : R →+* A} (h : Function.Surjective f) :
    f.trdegENat = 0 :=
  trdegENat_of_finite (Finite.of_surjective f h)

end RingHom

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A : Type u} [CommRing A] {k : Type u} [Field k]

namespace Scheme

lemma topologicalKrullDim_eq (X : Scheme.{u}) :
    topologicalKrullDim X = Order.krullDim X :=
  Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints

lemma height_le_dim (x : X) : (Order.height x : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  rw [topologicalKrullDim_eq]
  exact Order.height_le_krullDim x

lemma coheight_le_dim (x : X) : (Order.coheight x : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  rw [topologicalKrullDim_eq]
  exact Order.coheight_le_krullDim x

namespace Hom

lemma le_iff_of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] {x y : X} :
    f x ≤ f y ↔ x ≤ y :=
  f.isEmbedding.isInducing.specializes_iff

lemma lt_iff_of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] {x y : X} :
    f x < f y ↔ x < y := by
  simp only [lt_iff_le_not_ge, f.le_iff_of_isPreimmersion]

lemma strictMono_of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] : StrictMono f :=
  fun _ _ => f.lt_iff_of_isPreimmersion.mpr

lemma height_le_of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] (x : X) :
    Order.height x ≤ Order.height (f x) :=
  Order.height_le_height_apply_of_strictMono _ f.strictMono_of_isPreimmersion _

lemma height_of_isClosedImmersion (f : X ⟶ Y) [IsClosedImmersion f] (x : X) :
    Order.height (f x) = Order.height x := by
  refine (Order.height_eq_of_strictMono f f.strictMono_of_isPreimmersion ?_ x).symm
  intro a b h
  obtain ⟨c,rfl⟩ := (show f a ⤳ b from h.le).mem_closed f.isClosedEmbedding.isClosed_range
    (Set.mem_range_self a)
  exact ⟨c, f.lt_iff_of_isPreimmersion.mp h, rfl⟩

end Hom

end Scheme

lemma Scheme.dim_eq_height {x : X} (hx : ∀ y, y ≤ x) :
    topologicalKrullDim X = Order.height x := by
  refine le_antisymm ?_ (Scheme.height_le_dim x)
  rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height]
  exact iSup_le fun y => WithBot.coe_le_coe.mpr (Order.height_mono (hx y))

open Scheme.IdealSheafData TopologicalSpace

namespace Scheme.IdealSheafData

instance instIsReducedSubschemeVanishingIdeal_solutions (s : Closeds X) : IsReduced (vanishingIdeal s).subscheme := by
  rw [IsReduced.iff_of_openCover _ (vanishingIdeal s).subschemeCover.openCover]
  intro U
  apply (affine_isReduced_iff _).mpr
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)

end Scheme.IdealSheafData

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Ideal_Multiplicity
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiplicities for ideal sheaves

Colength in a stalk; finite precisely at a point outside support or generic
in support (locally noetherian case). Generic points in support of an
effective Cartier divisor have codimension one.
-/

section

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme

open IdealSheafData

universe u
variable {X Y : Scheme.{u}} {x : X}

namespace Hom

variable (i : Y ⟶ X) [IsClosedImmersion i]

lemma _root_.RingHom.length_quotient_ker {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) :
    Module.length R (R ⧸ RingHom.ker f) = Module.length S S := by
  let := f.toAlgebra
  have hs : Function.Surjective (algebraMap R S) := hf
  exact (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hs).toLinearEquiv.length_eq.trans
    (Module.length_eq_of_surjective hs)

end Hom

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Ideal_Decompose
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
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

lemma mem_support_prod {s : Finset ι} {x : X} :
    x ∈ (∏ i ∈ s, D i).support ↔ ∃ i ∈ s, x ∈ (D i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact not_false
  | insert i s hi ih => simp [hi, ← ih]; rfl

lemma le_iff_support [IsReduced J.subscheme] : I ≤ J ↔ J.support ≤ I.support := by
  refine ⟨fun h => support_antitone h, fun h => ?_⟩
  calc I ≤ J.subschemeι.ker := by
        rw [← comap_eq_bot_iff, ← support_eq_top_iff, support_comap]
        exact eq_top_iff.mpr fun x _ => h (J.range_subschemeι.le (Set.mem_range_self _))
       _ = J := ker_subschemeι _

lemma vanishingIdeal_support_of_reduced (J : X.IdealSheafData) [IsReduced J.subscheme] :
    vanishingIdeal J.support = J :=
  le_antisymm (le_iff_support.mpr (SetLike.coe_injective (coe_support_vanishingIdeal _)).ge)
    (le_support_iff_le_vanishingIdeal.mp le_rfl)

end AlgebraicGeometry.Scheme.IdealSheafData
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Scheme_FP
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Morphisms of finite presentation

Terminology as in Stacks: locally of finite presentation + quasi-compact + quasi-separated.
-/

section
noncomputable section
open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- Finite presentation (including quasi-separatedness). -/
@[mk_iff]
class IsFP (f : X ⟶ Y) : Prop extends
    QuasiCompact f, QuasiSeparated f, LocallyOfFinitePresentation f

attribute [instance 100] IsFP.toQuasiCompact IsFP.toQuasiSeparated IsFP.toLocallyOfFinitePresentation

namespace IsFP

lemma eq_inf : @IsFP =
    (@QuasiCompact ⊓ (@QuasiSeparated ⊓ @LocallyOfFinitePresentation)
     : MorphismProperty Scheme) := by
  ext X Y f
  exact isFP_iff f

set_option backward.isDefEq.respectTransparency.types false in
instance : MorphismProperty.IsStableUnderBaseChange @IsFP := by
  rw [eq_inf]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
instance : IsZariskiLocalAtTarget @IsFP := by
  rw [eq_inf]
  infer_instance

instance instIdScheme : IsFP (𝟙 X) where

instance instCompScheme (f : X ⟶ Y) (g : Y ⟶ Z) [IsFP f] [IsFP g] : IsFP (f ≫ g) where

instance instIsMultiplicativeScheme : MorphismProperty.IsMultiplicative @IsFP where
  id_mem _ := inferInstance
  comp_mem _ _ _ _ := inferInstance

instance instFstScheme (f : X ⟶ Z) (g : Y ⟶ Z) [IsFP g] : IsFP (pullback.fst f g) where

instance instSndScheme (f : X ⟶ Z) (g : Y ⟶ Z) [IsFP f] : IsFP (pullback.snd f g) where

lemma lfp_of_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyOfFinitePresentation (f ≫ g)] [LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f :=
  LocallyOfFinitePresentation.of_comp f g

end IsFP

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Limit_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse limits for spreading

A `Tower I` is a diagram of schemes indexed by a preorder, typically with top (apex).
For applications `I` has directed nonempty stages (all indices other than top),
and we take a good tower: qcqs, affine transition maps, apex limiting.
`stages I` is the filter on `I` for "eventually" (tails, *including* apex).
For example take `I = WithTop ℕ`, or one of its tails.

A morphism property `Spreads` if for a cartesian family of fp maps, holding at
the apex implies holding eventually.
-/

section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread

universe u

section Stages
variable (I : Type*) [Preorder I] [OrderTop I]

abbrev Stage := { i : I // i ≠ ⊤ }

/-- The non-apex indices are directed and nonempty. -/
class Stages : Prop where
  nonempty : Nonempty (Stage I)
  directed : IsDirectedOrder (Stage I)

attribute [instance] Stages.nonempty Stages.directed

/-- Filter of indices ≥ some stage (tails include apex). -/
def stages : Filter I := ⨅ i, ⨅ _ : i ≠ ⊤, 𝓟 (Set.Ici i)

variable {I} [Stages I]

lemma exists_stage (I : Type*) [Preorder I] [OrderTop I] [Stages I] :
    ∃ i : I, i ≠ ⊤ :=
  let i := Classical.ofNonempty (α := Stage I)
  ⟨i, i.property⟩

lemma exists_stage_ge_ge {i j : I} (hi : i ≠ ⊤) (hj : j ≠ ⊤) :
    ∃ k ≠ ⊤, i ≤ k ∧ j ≤ k :=
  let ⟨k, h⟩ := exists_ge_ge (α := Stage I) ⟨i, hi⟩ ⟨j, hj⟩; ⟨_, k.2, h⟩

lemma hasBasis_stages : (stages I).HasBasis (· ≠ ⊤) Set.Ici := by
  refine hasBasis_biInf_principal (S := {i : I | i ≠ ⊤}) ?_ (exists_stage I)
  intro i hi j hj
  obtain ⟨k, hk, hi', hj'⟩ := exists_stage_ge_ge hi hj
  exact ⟨k, hk, Set.Ici_subset_Ici.mpr hi', Set.Ici_subset_Ici.mpr hj'⟩

lemma eventually_stages {p : I → Prop} :
    (∀ᶠ i in stages I, p i) ↔ ∃ i ≠ ⊤, ∀ j, i ≤ j → p j :=
  hasBasis_stages.eventually_iff

lemma _root_.Filter.Eventually.exists_stage {p : I → Prop} (h : ∀ᶠ i in stages I, p i) :
    ∃ i ≠ ⊤, p i := by
  obtain ⟨i, hi, hj⟩ := eventually_stages.mp h
  exact ⟨i, hi, hj _ le_rfl⟩

end Stages

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_Forms
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instBot _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instInfSet _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instMin _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instSetLikeCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instTop
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_addSubgroup _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_bot _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_deg0 _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_iInf _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_inf _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_piece _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_sInf _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_top _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.sign_mem_iff _root_.OAI.NumberTheory.Transcendence.GA.Graded.proj_mem _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.IsStrict.desc_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.apply_inv _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_id _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.inv_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.liftAssoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_unit _root_.OAI.NumberTheory.Transcendence.Prelog.α_toAssoc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# De Rham complex

For `D : Diff P` this constructs the differential on the exterior algebra of
`D.Omega` extending `D.dx` and killing `D.dlog`.

* `D.cdga : CDGA`
* Total ring `D.Forms`; generators `D.of`, `D.Dx`, `D.Dlog`.
* Degree 0 and 1 generators `D.base`, `D.dx₁`, `D.dlog₁`.
* Functoriality: `Allows.map`.
* Universal property maps to other CDGAs: `IsMap.lift`, `hom_ext`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff
open GA

variable {A : Type*} [CommRing A] {P : Prelog A} (D : Diff P)

/-! ## Building the differential -/

abbrev rawGA := Exterior A D.Omega

def delta : A →+ D.rawGA.Piece 1 :=
  (Exterior.gen _ _).toLinearMap.toAddMonoidHom.comp D.dx

def tau (x : P.M) : D.rawGA.Piece 1 := Exterior.gen _ _ (D.dlog x)

lemma deriv0 : D.IsDeriv (Exterior.base A D.Omega).toRingHom D.delta D.tau :=
  D.isDeriv.map (Exterior.genSL _ _)

def jet : Jet A D.rawGA where
  base := (Exterior.base _ _).toRingHom
  δ := D.delta
  δ_mul := D.deriv0.mul

lemma deriv_push : D.IsDeriv D.jet.push
    (fun x => Jet.up _ (D.delta x)) (fun x => Jet.up _ (D.tau x)) where
  add _ _ := by rw [map_add, map_add]
  mul := D.jet.push_mul
  log_mul _ _ := by rw [D.deriv0.log_mul, map_add]
  α x := D.jet.push_log (D.deriv0.α x)
  const h := by rw [D.deriv0.const h, map_zero]
  logConst h := by rw [D.deriv0.logConst h, map_zero]
  chain h := by
    obtain ⟨g, e, t⟩ := D.dd h
    exact D.jet.push_chain (D.deriv0.chain h) g e (fun i => D.deriv0.chain (t i))

def theta : Hom D.rawGA D.rawGA.jet := Exterior.lift _ D.deriv_push.lift

lemma theta_of (x) :
    D.theta.f (algebraMap A _ x) = D.jet.push x :=
  Exterior.lift_algebraMap ..

lemma theta_dx (x) :
    D.theta.f (D.delta x) = Jet.up _ (D.delta x) :=
  (Exterior.lift_ι _ D.deriv_push.lift (D.dx x)).trans
    (congrArg Piece.val (D.deriv_push.lift_dx x))

lemma theta_tau (x) :
    D.theta.f (D.tau x) = Jet.up _ (D.tau x) :=
  (Exterior.lift_ι _ D.deriv_push.lift (D.dlog x)).trans
    (congrArg Piece.val (D.deriv_push.lift_dlog x))

@[elab_as_elim]
lemma raw_induction {p : D.rawGA → Prop} (w : D.rawGA)
    (of : ∀ x, p (algebraMap A _ x)) (Dx : ∀ x, p (D.delta x)) (Dlog : ∀ x, p (D.tau x))
    (mul : ∀ x y, p x → p y → p (x*y)) (add : ∀ x y, p x → p y → p (x+y)) : p w := by
  refine Exterior.induction w of ?_ mul add
  intro m
  refine omega_induction m Dx Dlog ?_ ?_
  · intro _ _ h k; rw [map_add]; exact add _ _ h k
  · intro _ _ h; rw [map_smul, Algebra.smul_def]; exact mul _ _ (of _) h

lemma jet_sec (w : D.rawGA) : Eps.re (D.theta.f w) = w := by
  induction w using D.raw_induction with
  | of x => rw [theta_of]; rfl
  | Dx x => rw [theta_dx]; rfl
  | Dlog x => rw [theta_tau]; rfl
  | mul _ _ h k => rw [map_mul, Eps.re_mul, h, k]
  | add _ _ h k => rw [map_add, Eps.re_add, h, k]

def wkD : D.rawGA →+ D.rawGA := D.theta.jetD

lemma wkD_isD : D.rawGA.IsD D.wkD :=
  D.theta.jetD_isD D.jet_sec

lemma wkD_of (x) : D.wkD (algebraMap A _ x) = D.delta x :=
  congrArg Eps.im (D.theta_of x)

lemma wkD_Dx (x) : D.wkD (D.delta x) = 0 :=
  congrArg Eps.im (D.theta_dx x)

lemma wkD_Dlog (x) : D.wkD (D.tau x) = 0 :=
  congrArg Eps.im (D.theta_tau x)

lemma wkD_sq (w : D.rawGA) : D.wkD (D.wkD w) = 0 := by
  induction w using D.raw_induction with
  | of x => rw [wkD_of, wkD_Dx]
  | Dx x => rw [wkD_Dx, map_zero]
  | Dlog x => rw [wkD_Dlog, map_zero]
  | mul _ _ h k => rw [D.wkD_isD.d_d_mul, h, k, zero_mul, mul_zero, add_zero]
  | add _ _ h k => rw [map_add, map_add, h, k, add_zero]

section

/-- De Rham algebra. -/
@[implicit_reducible] def cdga := D.wkD_isD.cdga D.wkD_sq

instance instAlgebraCarrierCdga : Algebra A D.cdga := inferInstanceAs (Algebra A D.rawGA)
instance instModulePieceCdga {i} : Module A (D.cdga.Piece i) := inferInstanceAs (Module A (D.rawGA.Piece i))
instance instAlgebraDeg0Cdga : Algebra A D.cdga.deg0 := inferInstanceAs (Algebra A D.rawGA.deg0)

abbrev Forms := D.cdga.carrier

def of : A →+* D.Forms := algebraMap A _

def ι : D.Omega →ₗ[A] D.Forms := Exterior.ι A

def Dx : A →+ D.Forms := D.ι.toAddMonoidHom.comp D.dx

def Dlog (x : P.M) : D.Forms := D.ι (D.dlog x)

def base : A ≃+* D.cdga.deg0 := Exterior.base _ _

def gen : D.Omega ≃ₗ[A] D.cdga.Piece 1 := Exterior.gen _ _

def dx₁ : A →+ D.cdga.Piece 1 := D.gen.toLinearMap.toAddMonoidHom.comp D.dx

def dlog₁ (x : P.M) : D.cdga.Piece 1 := D.gen (D.dlog x)

@[simp, norm_cast] lemma coe_smul {i} (x : A) (w : D.cdga.Piece i) :
    (x • w : D.cdga.Piece i).val = x • w.val := rfl

@[simp] lemma algebraMap_of : algebraMap A D.cdga = D.of := rfl

@[simp] lemma algebraMap_base : algebraMap A D.cdga.deg0 = D.base.toRingHom := rfl

@[simp] lemma coe_base (x) : (D.base x : D.cdga) = D.of x := rfl
@[simp] lemma coe_gen (w) : (D.gen w : D.cdga) = D.ι w := rfl
@[simp] lemma coe_dx₁ (x) : (D.dx₁ x : D.cdga) = D.Dx x := rfl
@[simp] lemma coe_dlog₁ (x) : (D.dlog₁ x : D.cdga) = D.Dlog x := rfl

@[simp] lemma gen_dx (x) : D.gen (D.dx x) = D.dx₁ x := rfl
@[simp] lemma gen_dlog (x) : D.gen (D.dlog x) = D.dlog₁ x := rfl
@[simp] lemma ι_dx (x) : D.ι (D.dx x) = D.Dx x := rfl
@[simp] lemma ι_dlog (x) : D.ι (D.dlog x) = D.Dlog x := rfl

lemma smul_def (x : A) (w : D.Forms) : x • w = D.of x * w := Algebra.smul_def x w

@[simp] lemma base_smul (x) (w : D.Forms) : D.base x • w = x • w := (D.smul_def x w).symm

@[simp] lemma base_smul_piece (x) {i} (w : D.cdga.Piece i) : D.base x • w = x • w :=
  Piece.ext (D.base_smul x w.val)

lemma ι_injective : Function.Injective D.ι := Exterior.ι_injective ..

lemma isDeriv₁ : D.IsDeriv D.base.toRingHom D.dx₁ D.dlog₁ :=
  D.isDeriv.map (Exterior.genSL _ _)

lemma Dlog_mul (x y) : D.Dlog (x * y) = D.Dlog x + D.Dlog y :=
  congrArg Piece.val (D.isDeriv₁.log_mul x y)

lemma Dx_α (x) : D.Dx (P.α x) = D.of (P.α x) * D.Dlog x :=
  congrArg Piece.val (D.isDeriv₁.α x)

@[elab_as_elim]
lemma forms_induction {p : D.Forms → Prop} (w : D.Forms)
    (of : ∀ x, p (D.of x)) (Dx : ∀ x, p (D.Dx x)) (Dlog : ∀ x, p (D.Dlog x))
    (mul : ∀ x y, p x → p y → p (x*y)) (add : ∀ x y, p x → p y → p (x+y)) : p w :=
  D.raw_induction w of Dx Dlog mul add

lemma ga_ext {T : GA} {φ ψ : Hom D.cdga T}
    (of : ∀ x, φ.f (D.of x) = ψ.f (D.of x))
    (Dx : ∀ x, φ.f (D.Dx x) = ψ.f (D.Dx x))
    (Dlog : ∀ x, φ.f (D.Dlog x) = ψ.f (D.Dlog x)) : φ = ψ :=
  Hom.ext fun w => D.forms_induction w of Dx Dlog
    (by intros; rw [map_mul, map_mul]; congr 1)
    (by intros; rw [map_add, map_add]; congr 1)

namespace IsDeriv

variable {D} {T : GA} {f : A →+* T.deg0} {δ : A → T.Piece 1} {τ : P.M → T.Piece 1}

/-- Extend to a graded algebra map. -/
def gaLift (h : D.IsDeriv f δ τ) : Hom D.cdga T := Exterior.lift f h.lift

@[simp] lemma gaLift_of (h : D.IsDeriv f δ τ) (x) :
    h.gaLift.f (D.of x) = f x :=
  Exterior.lift_algebraMap ..

@[simp] lemma gaLift_ι (h : D.IsDeriv f δ τ) (w) :
    h.gaLift.f (D.ι w) = h.lift w :=
  Exterior.lift_ι ..

@[simp] lemma gaLift_Dx (h : D.IsDeriv f δ τ) (x) :
    h.gaLift.f (D.Dx x) = δ x := by
  rw [← ι_dx, gaLift_ι, lift_dx]

@[simp] lemma gaLift_Dlog (h : D.IsDeriv f δ τ) (x) :
    h.gaLift.f (D.Dlog x) = τ x := by
  rw [← ι_dlog, gaLift_ι, lift_dlog]

end IsDeriv

@[simp] lemma d_of (x) : D.cdga.d (D.of x) = D.Dx x := D.wkD_of x
@[simp] lemma d_Dx (x) : D.cdga.d (D.Dx x) = 0 := D.wkD_Dx x
@[simp] lemma d_Dlog (x) : D.cdga.d (D.Dlog x) = 0 := D.wkD_Dlog x

@[simp] lemma of_mem (x) : D.of x ∈ D.cdga.deg 0 := (D.base x).property
@[simp] lemma ι_mem (w) : D.ι w ∈ D.cdga.deg 1 := (D.gen w).property
@[simp] lemma Dx_mem (x) : D.Dx x ∈ D.cdga.deg 1 := (D.dx₁ x).property
@[simp] lemma Dlog_mem (x) : D.Dlog x ∈ D.cdga.deg 1 := (D.dlog₁ x).property

@[simp] lemma sign_of (x) : D.cdga.sign (D.of x) = D.of x :=
  D.cdga.sign_deg_zero (D.of_mem x)
@[simp] lemma sign_Dx (x) : D.cdga.sign (D.Dx x) = -D.Dx x :=
  D.cdga.sign_deg_one (D.Dx_mem x)
@[simp] lemma sign_Dlog (x) : D.cdga.sign (D.Dlog x) = -D.Dlog x :=
  D.cdga.sign_deg_one (D.Dlog_mem x)

@[simp] lemma diff_base (x) : D.cdga.diff (show (0 : ℤ) + 1 = 1 from rfl) (D.base x) = D.dx₁ x :=
  Piece.ext (D.d_of x)

@[simp] lemma Dx_eq_zero (x) : D.Dx x = 0 ↔ D.dx x = 0 := map_eq_zero_iff _ D.ι_injective
@[simp] lemma Dlog_eq_zero (x) : D.Dlog x = 0 ↔ D.dlog x = 0 := map_eq_zero_iff _ D.ι_injective

lemma Dx_chain {n u x du} (h : D.chain n u x du) :
    D.Dx u = ∑ i, D.of (du i) * D.Dx (x i) := by
  rw [← ι_dx, D.dx_chain h, map_sum]
  simp only [map_smul, D.smul_def, ι_dx]

/-! ## Universal property -/

variable {T : CDGA}

lemma hom_ext {φ ψ : D.cdga.Hom T}
    (of : ∀ x, φ.f (D.of x) = ψ.f (D.of x))
    (log : ∀ x, φ.f (D.Dlog x) = ψ.f (D.Dlog x)) : φ = ψ :=
  CDGA.Hom.toGA_injective (D.ga_ext of (by
    intro x
    rw [← d_of, φ.map_d, ψ.map_d, of]) log)

lemma map_d_of_gaHom (φ : Hom D.cdga T)
    (of : ∀ x, φ.f (D.Dx x) = T.d (φ.f (D.of x)))
    (log : ∀ x, T.d (φ.f (D.Dlog x)) = 0)
    (w : D.Forms) : φ.f (D.cdga.d w) = T.d (φ.f w) := by
  induction w using D.forms_induction with
  | of x => rw [d_of, of]
  | Dx x => rw [d_Dx, of, CDGA.d_d, map_zero]
  | Dlog x => rw [d_Dlog, map_zero, log]
  | mul _ _ h k =>
    rw [CDGA.d_mul, map_add, map_mul, map_mul, φ.map_sign, h, k, map_mul, CDGA.d_mul]
  | add _ _ h k => rw [map_add, map_add, h, k, map_add, map_add]

/-- Data defining a CDGA morphism. -/
structure IsMap (T : CDGA) (f : A →+* T) (τ : P.M → T) : Prop where
  mem x : f x ∈ T.deg 0
  log_mem x : τ x ∈ T.deg 1
  closed x : T.d (τ x) = 0
  log_mul (x y) : τ (x*y) = τ x + τ y
  α x : T.d (f (P.α x)) = f (P.α x) * τ x
  const {x} : D.const x → T.d (f x) = 0
  logConst {x} : D.logConst x → τ x = 0
  chain {n u x du} : D.chain n u x du → T.d (f u) = ∑ i, f (du i) * T.d (f (x i))

namespace IsMap

variable {D} {f : A →+* T} {τ : P.M → T}

lemma isDeriv (h : D.IsMap T f τ) :
    D.IsDeriv (T.toDeg0 f h.mem) (fun x => (⟨_, T.d_mem (h.mem x)⟩ : T.Piece 1))
      (fun x => ⟨_, h.log_mem x⟩) where
  add x y := Piece.ext (show T.d (f (x+y)) = _ by rw [map_add, map_add]; rfl)
  mul x y := by
    apply Piece.ext
    show T.d (f (x*y)) = f x * T.d (f y) + f y * T.d (f x)
    rw [map_mul, T.d_mul, T.sign_deg_zero (h.mem _), add_comm, T.comm_deg_zero (h.mem y)]
  log_mul _ _ := Piece.ext (h.log_mul ..)
  α _ := Piece.ext (h.α _)
  const c := Piece.ext (h.const c)
  logConst c := Piece.ext (h.logConst c)
  chain c := by apply Piece.ext; rw [Piece.val_sum]; exact h.chain c

/-- CDGA map by universal property. -/
def lift (h : D.IsMap T f τ) : D.cdga.Hom T where
  toGA := h.isDeriv.gaLift
  map_d := D.map_d_of_gaHom _ (fun x => by
      rw [IsDeriv.gaLift_Dx, IsDeriv.gaLift_of]
      rfl)
    (fun x => by rw [IsDeriv.gaLift_Dlog]; exact h.closed x)

@[simp] lemma lift_of (h : D.IsMap T f τ) (x) : h.lift.f (D.of x) = f x :=
  h.isDeriv.gaLift_of x

@[simp] lemma lift_Dx (h : D.IsMap T f τ) (x) : h.lift.f (D.Dx x) = T.d (f x) :=
  h.isDeriv.gaLift_Dx x

@[simp] lemma lift_Dlog (h : D.IsMap T f τ) (x) : h.lift.f (D.Dlog x) = τ x :=
  h.isDeriv.gaLift_Dlog x

end IsMap

/-! ## Functoriality -/

variable {D} {B C : Type*} [CommRing B] [CommRing C]
variable {Q : Prelog B} {R : Prelog C} {E : Diff Q} {F : Diff R}
variable {f : A →+* B} {g : B →+* C} {φ : P.Hom Q f} {ψ : Q.Hom R g}

/-- Graded-algebra map given a semilinear map on 1-forms. -/
def gaMap (l : D.Omega →ₛₗ[f] E.Omega) : Hom D.cdga E.cdga := Exterior.map l

@[simp] lemma gaMap_of (l : D.Omega →ₛₗ[f] E.Omega) (x) :
    (gaMap l).f (D.of x) = E.of (f x) :=
  Exterior.map_algebraMap l x

@[simp] lemma gaMap_ι (l : D.Omega →ₛₗ[f] E.Omega) (w) :
    (gaMap l).f (D.ι w) = E.ι (l w) :=
  Exterior.map_ι l w

namespace Allows

def map (h : D.Allows E φ) : D.cdga.Hom E.cdga where
  toGA := gaMap h.omegaMap
  map_d := D.map_d_of_gaHom _
    (by intro; rw [gaMap_of, d_of, ← ι_dx, gaMap_ι, omegaMap_dx, ι_dx])
    (by intro; rw [← ι_dlog, gaMap_ι, omegaMap_dlog, ι_dlog, d_Dlog])

@[simp] lemma map_of (h : D.Allows E φ) (x) : h.map.f (D.of x) = E.of (f x) :=
  gaMap_of h.omegaMap x

@[simp] lemma map_ι (h : D.Allows E φ) (w) : h.map.f (D.ι w) = E.ι (h.omegaMap w) :=
  gaMap_ι h.omegaMap w

@[simp] lemma map_Dx (h : D.Allows E φ) (x) : h.map.f (D.Dx x) = E.Dx (f x) := by
  rw [← ι_dx, map_ι, omegaMap_dx, ι_dx]

@[simp] lemma map_Dlog (h : D.Allows E φ) (x) :
    h.map.f (D.Dlog x) = E.Dlog (φ.map x) := by
  rw [← ι_dlog, map_ι, omegaMap_dlog, ι_dlog]

@[simp] lemma map_base (h : D.Allows E φ) (x) :
    h.map.f0 (D.base x) = E.base (f x) :=
  Piece.ext (h.map_of x)

def pieceMap (h : D.Allows E φ) (i) : D.cdga.Piece i →ₛₗ[f] E.cdga.Piece i :=
  Exterior.component h.omegaMap i

@[simp] lemma coe_pieceMap (h : D.Allows E φ) (i) (w) :
    (h.pieceMap i w : E.cdga) = h.map.f w := rfl

@[simp] lemma pieceMap_base (h : D.Allows E φ) (x) :
    h.pieceMap 0 (D.base x) = E.base (f x) :=
  h.map_base x

@[simp] lemma pieceMap_gen (h : D.Allows E φ) (w) :
    h.pieceMap 1 (D.gen w) = E.gen (h.omegaMap w) :=
  Piece.ext (h.map_ι w)

@[simp] lemma pieceMap_dx₁ (h : D.Allows E φ) (x) :
    h.pieceMap 1 (D.dx₁ x) = E.dx₁ (f x) :=
  Piece.ext (h.map_Dx x)

@[simp] lemma pieceMap_dlog₁ (h : D.Allows E φ) (x) :
    h.pieceMap 1 (D.dlog₁ x) = E.dlog₁ (φ.map x) :=
  Piece.ext (h.map_Dlog x)

end Allows

end

end OAI.NumberTheory.Transcendence.Diff
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_Ordinary
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordinary and logarithmic parts of derivations

We split `D.IsDeriv` into the ordinary derivation condition (including
any chain rules in force), a compatible logarithmic part, and vanishing
on log constants. The compatible logarithmic parts for a given ordinary
derivation are maps into an auxiliary log structure. In particular they
extend uniquely across strict maps.

We also provide API simplifying the case of trivial prelog.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open Prelog Function

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable {P : Prelog A} {Q : Prelog B} {D : Diff P}
variable {f : A →+* B} {g : B →+* C}

/-- Keep only the ordinary (not logarithmic) data. -/
def ordinary (D : Diff P) : Diff (triv A) where
  const := D.const
  logConst _ := False
  chain := D.chain
  dd := D.dd

lemma ordinary_allows (D : Diff P) :
    D.ordinary.Allows D (trivHom P (RingHom.id A)) :=
  .of_raw (fun _ h => h) (fun _ => False.elim) (fun _ _ _ _ h => h)

@[simp] lemma triv_dlog (D : Diff (triv A)) (m) : D.dlog m = 0 := D.dlog_one

section

variable {N : Type*} [AddCommGroup N] [Module B N]

lemma triv_ext {D : Diff (triv A)} {u v : D.Omega →ₛₗ[f] N}
    (h : ∀ x, u (D.dx x) = v (D.dx x)) : u = v :=
  omega_ext h (by simp)

@[elab_as_elim]
lemma triv_induction {D : Diff (triv A)} {p : D.Omega → Prop} (w : D.Omega)
    (dx : ∀ x, p (D.dx x))
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : A) x, p x → p (a • x)) : p w :=
  omega_induction w dx (fun _ => by simpa using dx 0) add smul

structure IsOrd (D : Diff P) (f : A →+* B) (δ : A → N) : Prop where
  add (x y) : δ (x+y) = δ x + δ y
  mul (x y) : δ (x*y) = f x • δ y + f y • δ x
  const {x} : D.const x → δ x = 0
  chain {n u x du} : D.chain n u x du → δ u = ∑ i, f (du i) • δ (x i)

/-- Compatible log part; ignores additional relations. -/
structure LogPart (P : Prelog A) (f : A →+* B) (δ : A → N) (τ : P.M → N) : Prop where
  mul (x y) : τ (x*y) = τ x + τ y
  α (x) : δ (P.α x) = f (P.α x) • τ x

variable {δ : A → N} {τ : P.M → N}

lemma IsOrd.combine (h : D.IsOrd f δ) (l : LogPart P f δ τ)
    (e : ∀ x, D.logConst x → τ x = 0) : D.IsDeriv f δ τ :=
  ⟨h.add,h.mul,l.mul,l.α,h.const,e _,h.chain⟩

lemma IsDeriv.isOrd (h : D.IsDeriv f δ τ) : D.IsOrd f δ :=
  ⟨h.add,h.mul,h.const,h.chain⟩

lemma IsDeriv.logPart (h : D.IsDeriv f δ τ) : LogPart P f δ τ :=
  ⟨h.log_mul,h.α⟩

lemma IsOrd.one (h : D.IsOrd f δ) : δ 1 = 0 := by simpa using h.mul 1 1

lemma LogPart.triv (f : A →+* B) (h : δ 1 = 0) :
    LogPart (triv A) f δ (fun _ => 0) :=
  ⟨fun _ _ => (add_zero _).symm,fun _ => h.trans (smul_zero _).symm⟩

lemma LogPart.one (h : LogPart P f δ τ) : τ 1 = 0 := by simpa using h.mul 1 1

lemma IsOrd.triv {D : Diff (triv A)} (h : D.IsOrd f δ) :
    D.IsDeriv f δ (fun _ => 0) :=
  h.combine (.triv f h.one) (fun _ _ => rfl)

lemma ordinary_isOrd : D.ordinary.IsOrd f δ ↔ D.IsOrd f δ :=
  ⟨fun h => ⟨h.add,h.mul,h.const,h.chain⟩, fun h => ⟨h.add,h.mul,h.const,h.chain⟩⟩

lemma IsOrd.ordinary (h : D.IsOrd f δ) :
    D.ordinary.IsDeriv f δ (fun _ => 0) :=
  (ordinary_isOrd.mpr h).triv

namespace IsOrd

open Multiplicative

def graphSubmonoid (h : D.IsOrd f δ) : Submonoid (A × Multiplicative N) where
  carrier := {x | δ x.1 = f x.1 • toAdd x.2}
  one_mem' := by simpa using h.one
  mul_mem' := by
    rintro ⟨x,a⟩ ⟨y,b⟩ ha hb
    change δ x = _ at ha
    change δ y = _ at hb
    change δ (x*y) = f (x*y) • (toAdd a + toAdd b)
    rw [h.mul, ha, hb, smul_add, map_mul, ← mul_smul, ← mul_smul, mul_comm (f y), add_comm]

abbrev graph (h : D.IsOrd f δ) : Prelog A where
  M := h.graphSubmonoid
  α := (MonoidHom.fst ..).comp h.graphSubmonoid.subtype

lemma graph_isLog (h : D.IsOrd f δ) : h.graph.IsLog := by
  intro u
  let w := f (↑u⁻¹) • δ u
  have : δ u = f u • w := by simp [w, ← mul_smul, ← map_mul]
  refine ⟨⟨(u, ofAdd w),this⟩,rfl,?_⟩
  rintro ⟨⟨x,a⟩,ha⟩ e
  change x = u at e
  subst x
  change δ u = f u • toAdd a at ha
  have e : w = toAdd a := by simp [w, ha, ← mul_smul, ← map_mul]
  exact Subtype.ext (Prod.ext rfl (congrArg ofAdd e.symm))

end IsOrd

end

section

variable {N : Type*} [AddCommGroup N] [Module C N] {δ : B → N} {τ : Q.M → N}

namespace IsOrd

open Multiplicative

variable {E : Diff Q} {σ : P.M → N}

def graphHom (h : E.IsOrd g δ)
    (l : LogPart P (g.comp f) (fun x => δ (f x)) σ) :
    P.Hom h.graph f where
  map := {
    toFun := fun x => ⟨(f (P.α x), ofAdd (σ x)), l.α x⟩
    map_one' := Subtype.ext <| Prod.ext (by simp) (congrArg ofAdd l.one)
    map_mul' := fun _ _ => Subtype.ext <| Prod.ext (by simp) (congrArg ofAdd (l.mul _ _)) }
  comm _ := rfl

lemma graphPart (h : E.IsOrd g δ) (k : Q.Hom h.graph (RingHom.id B)) :
    LogPart Q g δ (fun x => toAdd (k.map x).val.2) where
  mul _ _ := by rw [map_mul]; rfl
  α x := by
    have e : (k.map x).val.1 = Q.α x := k.comm x
    rw [← e]
    exact (k.map x).property

lemma exists_logPart (h : E.IsOrd g δ) {φ : P.Hom Q f} (s : φ.IsStrict)
    (l : LogPart P (g.comp f) (fun x => δ (f x)) σ) :
    ∃ τ, LogPart Q g δ τ ∧ ∀ x, τ (φ.map x) = σ x := by
  refine ⟨_,h.graphPart (s.desc h.graph_isLog (RingHom.id B) (h.graphHom l)), ?_⟩
  intro x
  dsimp only
  rw [s.desc_apply]
  rfl

lemma logPart_ext (h : E.IsOrd g δ) {φ : P.Hom Q f} (s : φ.IsStrict)
    {τ₁ τ₂ : Q.M → N} (l₁ : LogPart Q g δ τ₁) (l₂ : LogPart Q g δ τ₂)
    (e : ∀ x, τ₁ (φ.map x) = τ₂ (φ.map x)) : τ₁ = τ₂ := by
  have k : h.graphHom (f := RingHom.id B) l₁ = h.graphHom (f := RingHom.id B) l₂ :=
    s.ext h.graph_isLog (fun x => Subtype.ext <| Prod.ext rfl <| congrArg ofAdd (e x))
  funext x
  exact congrArg (fun j : Q.Hom h.graph (RingHom.id B) => toAdd (Prelog.Hom.map j x).val.2) k

end IsOrd

lemma IsDeriv.log_ext {E : Diff Q} {δ' : B → N} {τ' : Q.M → N}
    (d : E.IsDeriv g δ τ) (d' : E.IsDeriv g δ' τ') {φ : P.Hom Q f}
    (s : φ.IsStrict) (e : ∀ x, δ x = δ' x) (l : ∀ x, τ (φ.map x) = τ' (φ.map x)) :
    τ = τ' := by
  cases funext e
  exact d.isOrd.logPart_ext s d.logPart d'.logPart l

lemma omega_ext_strict {E : Diff Q} {u v : E.Omega →ₛₗ[g] N}
    {φ : P.Hom Q f} (s : φ.IsStrict) (dx : ∀ x, u (E.dx x) = v (E.dx x))
    (l : ∀ x, u (E.dlog (φ.map x)) = v (E.dlog (φ.map x))) : u = v :=
  omega_ext dx (congrFun ((E.isDeriv.map u).log_ext (E.isDeriv.map v) s dx l))

end

end OAI.NumberTheory.Transcendence.Diff
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_Kaehler
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary and strict relative differentials

The ordinary part of `Diff.rel` identifies with Kähler differentials.
For strict prelog maps, all relative differentials are ordinary.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open KaehlerDifferential Function

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}

section
variable {f : A →+* B} {φ : P.Hom Q f}

/-- An ordinary relative derivation admits a log enhancement in the strict case. -/
lemma IsOrd.rel_lift {C : Type*} [CommRing C] {g : B →+* C}
    {N : Type*} [AddCommGroup N] [Module C N] {δ : B → N}
    (d : (rel φ).IsOrd g δ) (s : φ.IsStrict) :
    ∃ τ, (rel φ).IsDeriv g δ τ := by
  have l : LogPart P (g.comp f) (fun x => δ (f x)) (fun _ => 0) :=
    ⟨fun _ _ => (add_zero _).symm,fun x => (d.const ⟨_,rfl⟩).trans (smul_zero _).symm⟩
  obtain ⟨τ,h,h0⟩ := d.exists_logPart s l
  exact ⟨τ,d.combine h (by rintro _ ⟨x,rfl⟩; exact h0 x)⟩

/-- For a strict map, all relative differentials are ordinary. -/
lemma rel_ordinary_bijective (s : φ.IsStrict) :
    Bijective (rel φ).ordinary_allows.omegaMap := by
  obtain ⟨τ,d⟩ := (ordinary_isOrd.mp (rel φ).ordinary.isDeriv.isOrd).rel_lift s
  have e₁ : d.lift.comp (rel φ).ordinary_allows.omegaMap = .id :=
    triv_ext (by simp)
  have e₂ : (rel φ).ordinary_allows.omegaMap.comp d.lift = .id :=
    omega_ext_strict s (by simp) (by simp)
  have li : LeftInverse d.lift (rel φ).ordinary_allows.omegaMap :=
    DFunLike.congr_fun e₁
  have ri : RightInverse d.lift (rel φ).ordinary_allows.omegaMap :=
    DFunLike.congr_fun e₂
  exact ⟨li.injective,ri.surjective⟩

end

section

variable [Algebra A B]

/-- From Kähler to any differentials where the given base is constant. -/
lemma exists_ofKaehler {E : Diff Q} (h : ∀ x, E.dx (algebraMap A B x) = 0) :
    ∃ L : Ω[B⁄A] →ₗ[B] E.Omega, ∀ x, L (D A B x) = E.dx x := by
  let := Module.compHom E.Omega (algebraMap A B)
  have : IsScalarTower A B E.Omega := .of_algebraMap_smul fun _ _ => rfl
  let δ : Derivation A B E.Omega :=
    Derivation.mk' { E.dx with
      map_smul' := fun a x => show E.dx (a • x) = algebraMap A B a • E.dx x by
        rw [Algebra.smul_def, dx_mul, h, smul_zero, add_zero] }
      E.dx_mul
  exact ⟨δ.liftKaehlerDifferential,δ.liftKaehlerDifferential_comp_D⟩

variable (φ : P.Hom Q (algebraMap A B))

lemma relKaehler_isOrd : (rel φ).IsOrd (RingHom.id B) (D A B) where
  add := map_add _
  mul := (D A B).leibniz
  const := by rintro _ ⟨x,rfl⟩; simp
  chain := False.elim

lemma exists_ordEquiv :
    ∃ e : Ω[B⁄A] ≃ₗ[B] (rel φ).ordinary.Omega, ∀ x, e (D A B x) = (rel φ).ordinary.dx x := by
  obtain ⟨L,h⟩ := exists_ofKaehler (fun x => (rel φ).ordinary.dx_const ⟨x,rfl⟩)
  have d := (relKaehler_isOrd φ).ordinary
  refine ⟨.ofLinearMap L d.lift ?_ ?_,h⟩
  · exact triv_ext (by simp [h])
  · apply Derivation.liftKaehlerDifferential_unique
    ext x
    change d.lift (L (D A B x)) = _
    rw [h, d.lift_dx]; rfl

/-- Kähler differentials identify with ordinary relative differentials. -/
def ordEquiv : Ω[B⁄A] ≃ₗ[B] (rel φ).ordinary.Omega :=
  (exists_ordEquiv φ).choose

@[simp] lemma ordEquiv_D (x) : ordEquiv φ (D A B x) = (rel φ).ordinary.dx x :=
  (exists_ordEquiv φ).choose_spec _

@[simp] lemma ordEquiv_symm_dx (x) : (ordEquiv φ).symm ((rel φ).ordinary.dx x) = D A B x :=
  (ordEquiv φ).symm_apply_eq.mpr (ordEquiv_D φ x).symm

/-- Kähler differentials map to relative differentials. -/
def toRel : Ω[B⁄A] →ₗ[B] (rel φ).Omega :=
  (rel φ).ordinary_allows.omegaMap.comp (ordEquiv φ).toLinearMap

@[simp] lemma toRel_D (x) : toRel φ (D A B x) = (rel φ).dx x := by simp [toRel]

variable {φ} (s : φ.IsStrict)

lemma toRel_bijective (s : φ.IsStrict) : Bijective (toRel φ) :=
  (rel_ordinary_bijective s).comp (ordEquiv φ).bijective

/-- Kähler differentials identify with relative differentials in the strict case. -/
def relEquiv (s : φ.IsStrict) : Ω[B⁄A] ≃ₗ[B] (rel φ).Omega :=
  .ofBijective _ (toRel_bijective s)

@[simp] lemma relEquiv_D (x) : relEquiv s (D A B x) = (rel φ).dx x := toRel_D φ x

@[simp] lemma relEquiv_symm_dx (x) : (relEquiv s).symm ((rel φ).dx x) = D A B x :=
  (relEquiv s).symm_apply_eq.mpr (relEquiv_D s x).symm

end

end OAI.NumberTheory.Transcendence.Diff
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_Pole
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pole test for vector bundles

A section of a vector bundle on an integral scheme is determined by its
germ at the generic point. In the locally Noetherian normal case,
the only obstructions to extending are at discrete valuation rings
among the stalks. Also apply to differential forms.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Topology Filter

namespace AlgebraicGeometry.Scheme

universe u
variable (X : Scheme.{u}) {x y z : X}

lemma genericSpecializes [IrreducibleSpace X] (x : X) : genericPoint X ⤳ x :=
  (genericPoint_spec X).specializes trivial

end AlgebraicGeometry.Scheme

/-! ## Simple poles of logarithmic forms

At a DVR, regular forms give a sign-stable subring `S` of rational
forms containing functions and their differentials on the valuation
ring. It suffices to know these inclusions. We construct a larger
subring containing all dlogs, multiplying which by any small function
lands in `S`.
-/
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_BaseChange
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semilinear scalar extension

`OAI.NumberTheory.Transcendence.IsBC σ f`: the module map `f` (even just given as a function)
exhibits base change along the ring hom `σ`.

This is a thin wrapper around the usual `IsBaseChange` condition, to ease
work with *varying* ring maps (e.g., to target stalks, different embeddings
of a number field, etc.). There is no need for an `Algebra` instance, nor
an action of the smaller ring on the target. Compositions, extensionality,
lifts, etc., work without mentioning tensor products or restricted scalars.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TensorProduct

universe u v w

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]

/-- The function `f` exhibits base change along the ring hom `σ`.

We quantify over `Algebra` structures (of which of course there is exactly
one compatible with `σ`) simply to avoid imposing a particular
implementation of the structure. -/
structure IsBC (σ : R →+* S) (f : M → N) : Prop where
  exists_equiv : ∀ [Algebra R S], algebraMap R S = σ →
    ∃ e : S ⊗[R] M ≃ₗ[S] N, ∀ x, e (1 ⊗ₜ[R] x) = f x

namespace IsBC

variable {σ : R →+* S} {f : M → N}

section Algebra
variable [alg : Algebra R S]

theorem of_equiv (e : S ⊗[R] M ≃ₗ[S] N) (he : ∀ x, e (1 ⊗ₜ[R] x) = f x) :
    IsBC (algebraMap R S) f where
  exists_equiv := by
    intro alg' ha
    have : alg' = alg := Algebra.algebra_ext _ _ (DFunLike.congr_fun ha)
    subst alg'
    exact ⟨e, he⟩

/-- Canonical base-change equivalence. -/
def equiv (h : IsBC (algebraMap R S) f) : S ⊗[R] M ≃ₗ[S] N :=
  (h.exists_equiv rfl).choose

theorem equiv_apply (h : IsBC (algebraMap R S) f) (x : M) :
    h.equiv (1 ⊗ₜ[R] x) = f x :=
  (h.exists_equiv rfl).choose_spec x

@[simp] theorem equiv_tmul (h : IsBC (algebraMap R S) f) (s : S) (x : M) :
    h.equiv (s ⊗ₜ[R] x) = s • f x := by
  rw [← h.equiv_apply, ← _root_.map_smul, smul_tmul', smul_eq_mul, mul_one]

variable [Module R N] [IsScalarTower R S N]

theorem isBaseChange {f : M →ₗ[R] N} (h : IsBC (algebraMap R S) f) :
    IsBaseChange S f :=
  IsBaseChange.of_equiv _ h.equiv_apply

theorem _root_.IsBaseChange.isBC {f : M →ₗ[R] N} (h : IsBaseChange S f) :
    IsBC (algebraMap R S) f :=
  of_equiv h.equiv (fun x => (h.equiv_tmul _ _).trans (one_smul S (f x)))

end Algebra

protected theorem map_add (h : IsBC σ f) (x y : M) : f (x + y) = f x + f y := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, ← he y, tmul_add, map_add]

protected theorem map_smul (h : IsBC σ f) (r : R) (x : M) :
    f (r • x) = σ r • f x := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, tmul_smul, ← IsScalarTower.algebraMap_smul S r, map_smul]
  rfl

/-- `f` as a semilinear map. -/
def linearMap (h : IsBC σ f) : M →ₛₗ[σ] N where
  toFun := f
  map_add' := h.map_add
  map_smul' := h.map_smul

@[simp] theorem linearMap_apply (h : IsBC σ f) (x : M) : h.linearMap x = f x := rfl

/-- Induct on elements of the target, writing them as sums of s-multiples of f x. -/
@[elab_as_elim]
theorem induction (h : IsBC σ f) (motive : N → Prop)
    (smul : ∀ (s : S) x, motive (s • f x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (y : N) : motive y := by
  let := σ.toAlgebra
  have h' : IsBC (algebraMap R S) f := h
  obtain ⟨z, rfl⟩ := h'.equiv.surjective y
  induction z with
  | zero => rw [map_zero]; simpa using smul 0 (Classical.arbitrary _)
  | tmul s x => rw [equiv_tmul]; exact smul s x
  | add _ _ ih jh => rw [map_add]; exact add _ _ ih jh

theorem span_range (h : IsBC σ f) :
    Submodule.span S (Set.range f) = ⊤ := by
  refine top_unique (fun y hy => ?_)
  clear hy
  induction y using h.induction with
  | smul s x => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add _ _ hu hv => exact Submodule.add_mem _ hu hv

theorem ext {P : Type*} [AddCommMonoid P] [Module T P]
    {τ : S →+* T} (h : IsBC σ f) {u v : N →ₛₗ[τ] P}
    (hEq : ∀ x, u (f x) = v (f x)) : u = v := by
  ext y
  induction y using h.induction with
  | smul => rw [u.map_smulₛₗ, v.map_smulₛₗ, hEq]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh]

section Lift
variable {P : Type*} [AddCommMonoid P] [Module S P]

theorem exists_lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) :
    ∃ u : N →ₗ[S] P, ∀ x, u (f x) = g x := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  let := Module.compHom P σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  have : IsScalarTower R S P := IsScalarTower.of_compHom R S P
  let f' : M →ₗ[R] N := ⟨⟨f, h.map_add⟩, h.map_smul⟩
  let g' : M →ₗ[R] P := ⟨⟨g, map_add g⟩, g.map_smulₛₗ⟩
  have bc : IsBaseChange S f' := isBaseChange (f := f') h
  exact ⟨bc.lift g', bc.lift_eq g'⟩

/-- Universal property: extend a semilinear map to a linear one. -/
def lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) : N →ₗ[S] P :=
  (h.exists_lift g).choose

@[simp] theorem lift_apply (h : IsBC σ f) (g : M →ₛₗ[σ] P) (x : M) :
    h.lift g (f x) = g x :=
  (h.exists_lift g).choose_spec x

end Lift

section LiftSemi
variable {P : Type*} [AddCommMonoid P] [Module T P]

theorem exists_liftₛₗ (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) :
    ∃ u : N →ₛₗ[τ] P, ∀ x, u (f x) = g x := by
  let := Module.compHom P τ
  let g' : M →ₛₗ[σ] P := ⟨⟨g, map_add g⟩, g.map_smulₛₗ⟩
  obtain ⟨u, hu⟩ := h.exists_lift g'
  exact ⟨⟨⟨u, map_add u⟩, u.map_smulₛₗ⟩, hu⟩

/-- Universal property for semilinear lifts, allowing the codomain
to be a module over yet another ring. -/
def liftₛₗ (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) : N →ₛₗ[τ] P :=
  (h.exists_liftₛₗ τ g).choose

@[simp] theorem liftₛₗ_apply (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) (x : M) :
    h.liftₛₗ τ g (f x) = g x :=
  (h.exists_liftₛₗ τ g).choose_spec x

end LiftSemi

theorem tensor (R S M : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] :
    IsBC (algebraMap R S) (TensorProduct.mk R S M 1) :=
  (TensorProduct.isBaseChange R M S).isBC

end IsBC

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_Pull
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pullback modules

We show existence of `IsBC` maps using the coaction construction.
In fact there is a module sheaf structure on *any* family of
base-changed modules. We get in particular `φ.pullMod N`, with
`φ.unitMod N` the `IsBC` map.

This also gives the converse universal property result: a universal
map is `IsBC`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

universe u v w

namespace RingSh.Map

/-- A choice of base-changed module. -/
structure BCModel {R : Type*} {S : Type*} [CommRing R] [CommRing S]
    (σ : R →+* S) (M : Type*) [AddCommGroup M] [Module R M] where
  carrier : Type w
  [instAddCommGroup : AddCommGroup carrier]
  [instModule : Module S carrier]
  unitMap : M →ₛₗ[σ] carrier
  isBC : IsBC σ unitMap

attribute [instance] BCModel.instAddCommGroup BCModel.instModule

namespace BCModel

def tensor {R : Type*} {S : Type u} [CommRing R] [CommRing S]
    (σ : R →+* S) (M : Type v) [AddCommGroup M] [Module R M] :
    BCModel.{max u v} σ M :=
  letI := σ.toAlgebra
  have h : IsBC σ (TensorProduct.mk R S M 1) := IsBC.tensor R S M
  { carrier := TensorProduct R S M
    unitMap := h.linearMap
    isBC := h }

end BCModel

end RingSh.Map

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Point_Density
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Schematic density, closure

* Maps to schematic images are schematically dominant.
* Lifting and uniqueness against separated and closed maps.
* A criterion for closure to give a model.
-/

section

namespace AlgebraicGeometry

open CategoryTheory Limits

universe u

variable {X Y Z W S T : Scheme.{u}}

lemma Scheme.Hom.ker_imageι (f : X ⟶ Y) : f.imageι.ker = f.ker :=
  f.ker.ker_subschemeι

namespace IsSchemeTheoreticallyDominant

instance instToImage_solutions (f : X ⟶ Y) : IsSchemeTheoreticallyDominant f.toImage := by
  constructor
  rw [← f.toImage.ker_imageι, ← IsClosedImmersion.isIso_iff_ker_eq_bot]
  refine IsClosedImmersion.isIso_of_ker_eq _ f.imageι _ rfl ?_
  rw [Scheme.Hom.ker_comp, f.toImage.ker_imageι, ← Scheme.Hom.ker_comp,
    f.toImage_imageι, f.ker_imageι]

lemma ker_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsSchemeTheoreticallyDominant f] :
    (f ≫ g).ker = g.ker := by
  rw [Scheme.Hom.ker_comp, f.ker_eq_bot, Scheme.IdealSheafData.map_bot]

lemma isIso (f : X ⟶ Y) [IsSchemeTheoreticallyDominant f] [IsClosedImmersion f] :
    IsIso f := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr f.ker_eq_bot

lemma ker_le (f : X ⟶ Y) [IsSchemeTheoreticallyDominant f] (g : Y ⟶ Z)
    (h : X ⟶ W) (i : W ⟶ Z) (e : f ≫ g = h ≫ i) :
    i.ker ≤ g.ker := by
  rw [← ker_comp f g, e]
  exact h.le_ker_comp i

lemma exists_lift (f : X ⟶ Y) [IsSchemeTheoreticallyDominant f] (g : Y ⟶ Z)
    (h : X ⟶ W) (i : W ⟶ Z) [IsClosedImmersion i] (e : f ≫ g = h ≫ i) :
    ∃ j : Y ⟶ W, j ≫ i = g :=
  ⟨_, IsClosedImmersion.lift_fac _ _ (ker_le f g h i e)⟩

attribute [local simp] pullback.lift_fst pullback.lift_snd

/-- Uniqueness of extensions when the codomain is separated. -/
lemma ext {f g : X ⟶ Y} (s : Y ⟶ Z) [IsSeparated s] (e : f ≫ s = g ≫ s)
    (i : W ⟶ X) [IsSchemeTheoreticallyDominant i] (h : i ≫ f = i ≫ g) : f = g := by
  obtain ⟨l, hl⟩ := exists_lift i (pullback.lift f g e) (i ≫ f) (pullback.diagonal s)
    (by ext <;> simp [h])
  have hl₁ : l = f := by simpa using hl =≫ pullback.fst _ _
  have hl₂ : l = g := by simpa using hl =≫ pullback.snd _ _
  exact hl₁.symm.trans hl₂

/--
If X over S embeds closed into the base change of Y along a flat monomorphism
and is schematically dense in Y (via a quasi-compact map),
then Y is in fact a model of X.
-/
lemma isPullback_of_lift_closed (f : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ T) (u : S ⟶ T)
    [Flat u] [Mono u] [QuasiCompact f] [IsSchemeTheoreticallyDominant f]
    (e : f ≫ q = p ≫ u) (h : IsClosedImmersion (pullback.lift f p e)) :
    IsPullback f p q u := by
  have hd := of_isPullback (f := f) (g := pullback.fst q u)
    (pX := 𝟙 X) (pY := pullback.lift f p e) (.of_horiz_isIso_mono ⟨by simp⟩)
  have := isIso (pullback.lift f p e)
  exact .of_iso_pullback ⟨e⟩ (asIso (pullback.lift f p e)) (by simp) (by simp)

end IsSchemeTheoreticallyDominant

/-- If the composite embeds closed and an ambient target is separated,
we may already embed there. -/
lemma IsClosedImmersion.of_comp_sep
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : Y ⟶ S) (q : Z ⟶ S)
    [IsSeparated p] (e : g ≫ q = p) (h : IsClosedImmersion (f ≫ g)) :
    IsClosedImmersion f := by
  subst p
  have := IsSeparated.of_comp g q
  exact IsClosedImmersion.of_comp f g

/--
Let X over S embed closed into the base change of separated Y along a flat mono.
Its schematic closure in Y is a model of X (assuming X→Y quasi-compact).
-/
lemma Scheme.Hom.isPullback_toImage_of_lift_closed
    (f : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ T) (u : S ⟶ T)
    [Flat u] [Mono u] [QuasiCompact f] [IsSeparated q]
    (e : f ≫ q = p ≫ u) (h : IsClosedImmersion (pullback.lift f p e)) :
    IsPullback f.toImage p (f.imageι ≫ q) u := by
  refine IsSchemeTheoreticallyDominant.isPullback_of_lift_closed _ _ _ _ (by simp [e]) ?_
  let g : pullback (f.imageι ≫ q) u ⟶ pullback q u :=
    pullback.lift (pullback.fst _ _ ≫ f.imageι) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)
  refine IsClosedImmersion.of_comp_sep _ g (pullback.snd _ _) (pullback.snd _ _)
    (pullback.lift_snd ..) ?_
  refine Eq.mpr (congrArg IsClosedImmersion ?_) h
  ext <;> simp [g, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Point_LocalYoneda
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local-point tests

* In SFT over a locally Noetherian scheme, points valued in local rings
  fully faithfully embed into presheaves, if tested naturally against all
  maps (not just local homomorphisms). See `SFT.Hom.ofLocalPt`.

  Idea: spread the operation on a single stalk point to a neighborhood.
  After shrinking so the stalk is schematically dense in the neighborhood,
  agrees on all local points there by separatedness.

* Isomorphisms among qc or lfp maps, and certain other properties, can be tested on local points.
-/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u
variable {X Y Z S : Scheme.{u}}

/-! ## Separated target and dense maps -/


/-! ## Local Yoneda -/

set_option backward.isDefEq.respectTransparency false in
instance flat_fromSpecStalk (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have h := hU.isLocalization_stalk ⟨x, hx⟩
  have : Flat (Spec.map (X.presheaf.germ U x hx)) :=
    Flat.SpecMap_iff.mpr (@IsLocalization.flat _ _ _ _ (X.presheaf.germ U x hx).hom.toAlgebra _ h)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk]
  infer_instance

/-! ## Open immersion test -/

end AlgebraicGeometry

open AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_General
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing general coefficients

A filter corresponding to nonempty Zariski open conditions on affine space.
A general linear combination avoids vanishing if at least one coefficient
is nonvanishing there.
-/

section
noncomputable section

open CategoryTheory MvPolynomial Filter

namespace AlgebraicGeometry

variable {ι K : Type} [Field K]

/-- Filter on tuples of field elements given by nonempty open conditions
(as opens in affine space). Proper over an infinite field. -/
def generalCoefficients (ι K : Type) [Field K] : Filter (ι → K) where
  sets := {s | ∃ p : MvPolynomial ι K, p ≠ 0 ∧ ∀ c, eval c p ≠ 0 → c ∈ s}
  univ_sets := ⟨1, one_ne_zero, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨p, hp, h⟩ e => ⟨p, hp, fun c hc => e (h c hc)⟩
  inter_sets := fun ⟨p, hp, h⟩ ⟨q, hq, k⟩ =>
    ⟨p*q, mul_ne_zero hp hq, fun c hc => by
      rw [map_mul, mul_ne_zero_iff] at hc
      exact ⟨h c hc.1, k c hc.2⟩⟩

instance instNeBotForallGeneralCoefficientsOfInfinite [Infinite K] : (generalCoefficients ι K).NeBot := by
  constructor
  intro h
  obtain ⟨p, hp, he⟩ : ∀ᶠ _ in generalCoefficients ι K, False := by simp [h]
  exact hp (MvPolynomial.funext fun c => by rw [map_zero]; exact not_ne_iff.mp (he c))

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_Projective
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Properties of projective and quasi-projective morphisms

Composition via Segre; finite-type morphisms of affines are quasi-projective.
-/

section
noncomputable section

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasFiniteLimits C] {X Y Z W : C}

lemma IsPullback.of_prod_snd_with_id (f : X ⟶ Y) (Z : C) :
    IsPullback prod.snd (prod.map (𝟙 Z) f) f prod.snd := by
  refine IsPullback.of_bot ?_ (prod.map_snd ..).symm (IsPullback.of_hasBinaryProduct' Z Y).flip
  rw [prod.map_fst, Category.comp_id, terminal.comp_from]
  exact (IsPullback.of_hasBinaryProduct' Z X).flip

lemma MorphismProperty.prod_map_mem (P : MorphismProperty C) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] {f : X ⟶ Y} {g : Z ⟶ W} (hf : P f) (hg : P g) :
    P (prod.map f g) := by
  have : prod.map f g = prod.map f (𝟙 Z) ≫ prod.map (𝟙 Y) g := by ext <;> simp
  rw [this]
  exact P.comp_mem _ _
    (of_isPullback (IsPullback.of_prod_fst_with_id f Z) hf)
    (of_isPullback (IsPullback.of_prod_snd_with_id g Y) hg)

end CategoryTheory

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}} {ι : Type} (f : X ⟶ Y) (g : Y ⟶ S)

/-! ## Affine morphisms and affine space -/

theorem exists_isClosedImmersion_affineSpace [IsAffine X] [IsAffine Y]
    [LocallyOfFiniteType f] :
    ∃ (σ : Type) (_ : Finite σ) (g : X ⟶ 𝔸(σ; Y)),
      g ≫ 𝔸(σ; Y) ↘ Y = f ∧ IsClosedImmersion g := by
  let := f.appTop.hom.toAlgebra
  have : Algebra.FiniteType Γ(Y, ⊤) Γ(X, ⊤) :=
    HasRingHomProperty.appTop @LocallyOfFiniteType f inferInstance
  obtain ⟨s, hs⟩ := this.out
  let g := AffineSpace.homOfVector f (fun i : s => i.val)
  have hg : g ≫ 𝔸(↥s; Y) ↘ Y = f := AffineSpace.homOfVector_over ..
  refine ⟨s, inferInstance, g, hg, IsClosedImmersion.of_surjective_of_isAffine g ?_⟩
  let A : Subalgebra Γ(Y, ⊤) Γ(X, ⊤) :=
    { g.appTop.hom.range with
      algebraMap_mem' := fun a =>
        ⟨(𝔸(↥s; Y) ↘ Y).appTop a,
          show g.appTop _ = f.appTop a by
            rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hg]⟩ }
  have : ⊤ ≤ A := by
    rw [← hs, Algebra.adjoin_le_iff]
    exact fun a ha => ⟨AffineSpace.coord Y (⟨a, ha⟩ : s),
      AffineSpace.homOfVector_appTop_coord ..⟩
  exact fun _ => this trivial

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_Vector
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Points of projective space and homogeneous coordinates

For every ring:

* `InChart x i`, with the vector of affine coordinates `normVec i x`
  (totalized zero outside), and `ofChart` to go back
* `Rep x v` (vector represents point), `Unimod v` (unimodular), `ofVec`

Vectors represent points modulo units. Of course this only reaches points
with trivial `O(1)`, but that includes all points over local rings
(`exists_rep`). We allow infinitely many coordinates.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.PSpace

variable {ι : Type} {R S : Type} [CommRing R] [CommRing S]


variable {i j : ι}

/-! ## Local tests and transitions -/

/-! ## Unimodular vectors and representation -/

def Unimod (v : ι → R) : Prop := Ideal.span (Set.range v) = ⊤

/-! ## Existence -/

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_VeryAmple
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Very ampleness criterion using generators of affine section rings

Also: immersion if immersion locally around each point in the image.
Tensor products and powers of very ample line bundles.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry

theorem IsClosedImmersion.restrict_of_affine {X Y : Scheme} (f : X ⟶ Y)
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : U = f ⁻¹ᵁ V) (h : Function.Surjective (f.appLE V U e.le)) :
    IsClosedImmersion (f ∣_ V) := by
  subst U
  have : IsAffine V := hV
  have : IsAffine (f ⁻¹ᵁ V) := hU
  apply of_surjective_of_isAffine
  rw [morphismRestrict_appTop]
  rw [Scheme.Hom.appLE_eq_app] at h
  have h' : Function.Surjective (f.app (V.ι ''ᵁ ⊤)) := by rwa [Scheme.Opens.ι_image_top]
  suffices ∀ {A : CommRingCat} (g : _ ⟶ A), IsIso g →
      Function.Surjective (f.app (V.ι ''ᵁ ⊤) ≫ g) by
    exact this _ (inferInstanceAs (IsIso (X.presheaf.map (eqToHom _).op)))
  intro A g hg
  exact (ConcreteCategory.bijective_of_isIso g).2.comp h'

variable {X Y S : Scheme.{0}}

/-- A set of generators of the section algebra over the base. -/
def Scheme.Hom.SectionGenerators (f : X ⟶ S) (U : X.Opens) (B : Set Γ(X, U)) : Prop :=
  ∀ A : Subring Γ(X, U), (∀ a, f.appLE ⊤ U le_top a ∈ A) → B ⊆ A → ∀ b, b ∈ A

theorem Scheme.Hom.exists_sectionGenerators (f : X ⟶ S) [LocallyOfFiniteType f] [IsAffine S]
    {U : X.Opens} (hU : IsAffineOpen U) :
    ∃ B : Finset Γ(X, U), f.SectionGenerators U B := by
  let := (f.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType Γ(S, ⊤) Γ(X, U) := f.finiteType_appLE (isAffineOpen_top _) hU _
  obtain ⟨B, e⟩ := Algebra.FiniteType.out (R := Γ(S, ⊤)) (A := Γ(X, U))
  refine ⟨B, fun A hA hB b => ?_⟩
  let D : Subalgebra Γ(S, ⊤) Γ(X, U) := { A with algebraMap_mem' := hA }
  have : ⊤ ≤ D := by rw [← e]; exact Algebra.adjoin_le hB
  exact this Algebra.mem_top

theorem Scheme.Hom.mem_range_appLE_comp (p : X ⟶ Y) (q : Y ⟶ S) {f : X ⟶ S}
    {W : S.Opens} {V : Y.Opens} {U : X.Opens} (hv : V ≤ q ⁻¹ᵁ W) (hu : U ≤ p ⁻¹ᵁ V)
    (e : p ≫ q = f) (hw : U ≤ f ⁻¹ᵁ W) (a : Γ(S, W)) :
    f.appLE W U hw a ∈ (p.appLE V U hu).hom.range := by
  subst f
  exact ⟨q.appLE W V hv a, ConcreteCategory.congr_hom (p.appLE_comp_appLE q W V U hv hu) a⟩

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Closed
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closed immersions and smooth coordinates

A closed immersion between smooth schemes is locally cut out by coordinates;
the number of these is the relative codimension computed from `rdim`.
Any generating family of this size is again a coordinate system.

In particular `f.SmoothIdeal I` is equivalent to smoothness of the
associated closed subscheme together with smoothness of the ambient at all
points on the support.

Also, finite presentation for a closed immersion is equivalent to FG
for the ideal.
-/

section
noncomputable section

open CategoryTheory Topology
namespace AlgebraicGeometry.Scheme

universe u

variable {Z X S : Scheme.{u}} {f : X ⟶ S}

namespace Hom

open IdealSheafData

section FP

variable {i : Z ⟶ X} [IsClosedImmersion i]

lemma fp_iff_fg {R T : Type*} [CommRing R] [CommRing T] (p : R →+* T)
    (hp : Function.Surjective p) : p.FinitePresentation ↔ (RingHom.ker p).FG := by
  refine ⟨fun h => ?_, RingHom.FinitePresentation.of_surjective _ hp⟩
  algebraize [p]
  exact Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId R T) hp

lemma refine_affine {x : X} {P : X → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ ∀ y ∈ U.1, P y := by
  obtain ⟨t, ht, op, hx⟩ := mem_nhds_iff.mp h
  obtain ⟨U, hU, hx', hu⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨t,op⟩) hx
  exact ⟨⟨U,hU⟩, hx', fun _ hy => ht (hu hy)⟩

end FP
end Hom

variable {ι κ : Type*} {x : X}

namespace Hom
open IdealSheafData

variable {D : ι → X.IdealSheafData} {i : Z ⟶ X} [IsClosedImmersion i] {z : Z}

lemma mem_support_image : i z ∈ i.ker.support :=
  i.support_ker.ge (subset_closure ⟨z,rfl⟩)

end Hom
end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Regular
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular local rings: parameters, domains and quotients

`IsLocalRing.embeddingDim` is embedding dimension, the dimension of
`CotangentSpace`. `Ideal.cotangentImage` is the image of an ideal in
this vector space. Its dimension counts the independent linear
constraints on tangent vectors; for a quotient of a Noetherian local ring
it is exactly the drop in embedding dimension.

* A quotient of a regular local ring by equations independent in m/m²
  is regular of the predicted dimension.
* `IsRegularLocalRing.isDomain`.
* A regular quotient of a regular local ring is cut out by
  equations independent in m/m².
-/

section
noncomputable section

open IsLocalRing

section
variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable {ι : Type*}

/-- Embedding dimension, intended for Noetherian local rings. -/
def IsLocalRing.embeddingDim (R : Type*) [CommRing R] [IsLocalRing R] : ℕ :=
  Module.finrank (IsLocalRing.ResidueField R) (CotangentSpace R)

/-- Represent a local equation in the cotangent space. -/
abbrev IsLocalRing.jet (R : Type*) [CommRing R] [IsLocalRing R] :
    maximalIdeal R →ₗ[R] CotangentSpace R :=
  (maximalIdeal R).toCotangent

namespace Ideal

/-- Image of an ideal in m/m² (if I=⊤, use m). -/
def cotangentImage (I : Ideal R) : Submodule (IsLocalRing.ResidueField R) (CotangentSpace R) :=
  Submodule.span _ ((Submodule.comap (maximalIdeal R).subtype I).map (jet R) : Set (CotangentSpace R))

lemma restrictScalars_cotangentImage (I : Ideal R) :
    I.cotangentImage.restrictScalars R =
      (Submodule.comap (maximalIdeal R).subtype I).map (jet R) := by
  rw [cotangentImage, Submodule.restrictScalars_span, Submodule.span_eq]
  exact residue_surjective

abbrev cotangentRank (I : Ideal R) :=
  Module.finrank (IsLocalRing.ResidueField R) I.cotangentImage

lemma cotangentImage_span (s : Set (maximalIdeal R)) :
    (span ((maximalIdeal R).subtype '' s)).cotangentImage =
      Submodule.span _ (jet R '' s) := by
  apply Submodule.restrictScalars_injective R
  rw [restrictScalars_cotangentImage, span, ← Submodule.map_span,
    Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _),
    Submodule.restrictScalars_span, Submodule.map_span]
  exact residue_surjective

lemma cotangentImage_span_range (x : ι → maximalIdeal R) :
    (span (Set.range fun i => (x i).val)).cotangentImage =
      Submodule.span _ (Set.range fun i => jet R (x i)) := by
  simpa only [← Set.range_comp] using! cotangentImage_span (Set.range x)

lemma cotangentRank_span_singleton {x : R}
    (hx : x ∈ maximalIdeal R) (hx' : x ∉ maximalIdeal R ^ 2) :
    (span {x}).cotangentRank = 1 := by
  let v : maximalIdeal R := ⟨x,hx⟩
  have e := cotangentImage_span ({v})
  rw [Set.image_singleton, Set.image_singleton] at e
  rw [cotangentRank, show x = (maximalIdeal R).subtype v from rfl, e]
  exact finrank_span_singleton ((toCotangent_eq_zero _ v).not.mpr hx')

end Ideal

namespace IsLocalRing

lemma jet_length (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    Module.length R (CotangentSpace R) = embeddingDim R := by
  rw [Module.length_eq_of_surjective (R := ResidueField R) residue_surjective,
    Module.length_eq_finrank]
  rfl

lemma embeddingDim_eq [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) (hf : Function.Surjective f) :
    embeddingDim R = (RingHom.ker f).cotangentRank + embeddingDim S := by
  let := f.toAlgebra
  have halg : Function.Surjective (algebraMap R S) := hf
  have he : (maximalIdeal S).comap (algebraMap R S) = maximalIdeal R :=
    ((local_hom_TFAE _).out (1-1) (5-1)).mp (IsLocalHom.of_surjective _ halg)
  have hk : RingHom.ker (algebraMap R S) ≤ maximalIdeal R := by
    rw [← he]
    exact Ideal.comap_mono bot_le
  have he' := he.trans (sup_eq_right.mpr hk).symm
  let T := (RingHom.ker f).cotangentImage
  have hlen := Module.length_eq_add_of_exact (T.restrictScalars R).subtype _
    (Submodule.injective_subtype _) (Ideal.mapCotangent_surjective_of_comap_eq halg he') (by
      rw [LinearMap.exact_iff, Ideal.mapCotangent_ker_of_surjective halg he',
        Submodule.range_subtype, inf_eq_left.mpr hk]
      exact (Ideal.restrictScalars_cotangentImage _).symm)
  change _ = Module.length R T + Module.length R (CotangentSpace S) at hlen
  rw [jet_length, Module.length_eq_of_surjective (M := CotangentSpace S) halg, jet_length,
    Module.length_eq_of_surjective (R := ResidueField R) residue_surjective,
    Module.length_eq_finrank] at hlen
  exact_mod_cast hlen

lemma embeddingDim_quotient [IsNoetherianRing R] (I : Ideal R) [IsLocalRing (R ⧸ I)] :
    embeddingDim R = I.cotangentRank + embeddingDim (R ⧸ I) := by
  rw [embeddingDim_eq (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, Ideal.mk_ker]

lemma embeddingDim_quotient_singleton [IsNoetherianRing R]
    (x : R) (hx : x ∈ maximalIdeal R) (hx' : x ∉ maximalIdeal R ^ 2)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    embeddingDim R = 1 + embeddingDim (R ⧸ Ideal.span {x}) := by
  rw [embeddingDim_quotient (Ideal.span {x}), Ideal.cotangentRank_span_singleton hx hx']

lemma embeddingDim_eq_spanFinrank (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : embeddingDim R = (maximalIdeal R).spanFinrank :=
  (spanFinrank_maximalIdeal_eq_finrank_cotangentSpace _).symm

lemma height_le_embeddingDim (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    (maximalIdeal R).height ≤ embeddingDim R := by
  rw [embeddingDim_eq_spanFinrank]
  exact Ideal.height_le_spanFinrank _ Ideal.IsPrime.ne_top'

lemma regular_iff (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    IsRegularLocalRing R ↔ (maximalIdeal R).height = embeddingDim R := by
  rw [isRegularLocalRing_iff R, ← maximalIdeal_height_eq_ringKrullDim,
    embeddingDim_eq_spanFinrank, ← WithBot.coe_natCast, WithBot.coe_eq_coe]
  exact eq_comm

lemma height_le_height_add_spanFinrank [IsNoetherianRing R]
    (f : R →+* S) (hf : Function.Surjective f) :
    (maximalIdeal R).height ≤ (maximalIdeal S).height + (RingHom.ker f).spanFinrank := by
  rw [← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_natCast,
    maximalIdeal_height_eq_ringKrullDim (R := S),
    ← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)]
  exact height_le_ringKrullDim_quotient_add_spanFinrank
    (le_maximalIdeal (RingHom.ker_ne_top f))

lemma quotient_of_ne_top (I : Ideal R) (h : I ≠ ⊤) : IsLocalRing (R ⧸ I) := by
  have := Ideal.Quotient.nontrivial_iff.mpr h
  exact .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

end IsLocalRing

end

namespace IsRegularLocalRing

variable {ι : Type*} {R S : Type*} [CommRing R] [CommRing S]

variable [IsRegularLocalRing R]

lemma of_surjective [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f)
    (h : (RingHom.ker f).spanFinrank ≤ (RingHom.ker f).cotangentRank) :
    IsRegularLocalRing S := by
  have := isNoetherianRing_of_surjective R S f hf
  rw [regular_iff]
  refine le_antisymm (height_le_embeddingDim _) ?_
  have g := height_le_height_add_spanFinrank f hf
  rw [(regular_iff _).mp ‹_›, embeddingDim_eq f hf, Nat.cast_add, add_comm] at g
  exact (ENat.add_le_add_iff_right (by simp)).mp
    (g.trans (add_le_add le_rfl (Nat.cast_le.mpr h)))

lemma quotient (I : Ideal R) (hI : I ≠ ⊤) (h : I.spanFinrank ≤ I.cotangentRank) :
    IsRegularLocalRing (R ⧸ I) := by
  have := quotient_of_ne_top _ hI
  apply of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rwa [Ideal.mk_ker]

lemma quotient_singleton {x : R} (hx : x ∈ maximalIdeal R)
    (hx' : x ∉ maximalIdeal R ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) := by
  apply quotient _ (ne_top_of_le_ne_top Ideal.IsPrime.ne_top'
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
  rw [Ideal.cotangentRank_span_singleton hx hx', ← Set.ncard_singleton x]
  exact Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)

lemma quotient_span [Finite ι] (x : ι → maximalIdeal R)
    (h : LinearIndependent (ResidueField R) (fun i => jet R (x i))) :
    IsRegularLocalRing (R ⧸ Ideal.span (Set.range fun i => (x i).val)) := by
  let := Fintype.ofFinite ι
  apply quotient _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => (x i).property)))
  rw [Ideal.cotangentRank, Ideal.cotangentImage_span_range, finrank_span_eq_card h]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp)

end IsRegularLocalRing

namespace IsLocalRing

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

lemma embeddingDim_eq_zero_iff : embeddingDim R = 0 ↔ IsField R :=
  finrank_cotangentSpace_eq_zero_iff

lemma exists_jet_avoiding (hR : ¬ IsField R) (s : Set (Ideal R))
    (hs : s.Finite) (hp : ∀ p ∈ s, p.IsPrime)
    (hne : maximalIdeal R ∉ s) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R)^2 ∧ ∀ p ∈ s, x ∉ p := by
  let m := maximalIdeal R
  let q := m^2
  have hmq : ¬ m ≤ q := by
    intro h
    have : m = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m m.fg_of_isNoetherianRing
        (by simpa [q,sq] using h)
        (jacobson_eq_maximalIdeal _ bot_ne_top).ge
    exact hR (isField_iff_maximalIdeal_eq.mpr this)
  have h : ¬ (m : Set R) ⊆ ⋃ p ∈ insert q s, (p : Set R) := by
    rw [Ideal.subset_union_prime_finite (hs.insert _) (f := fun p => p) q q
      (fun i hi hi' _ => hp i (Or.resolve_left hi hi'))]
    rintro ⟨p, rfl|hp', hmp⟩
    · exact hmq hmp
    · exact hne ((maximalIdeal.isMaximal R).eq_of_le (hp _ hp').ne_top hmp ▸ hp')
  simpa [Set.subset_def,q,m] using h

end IsLocalRing

namespace IsRegularLocalRing

variable (R : Type*) [CommRing R] [IsRegularLocalRing R]

lemma exists_parameter (hR : ¬ IsField R) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R)^2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
  refine exists_jet_avoiding R hR _ (Ideal.finite_minimalPrimes_of_isNoetherianRing R ⊥)
    (fun p hp => hp.1.1) ?_
  rw [← Ideal.height_eq_zero_iff, (regular_iff R).mp ‹_›, Nat.cast_eq_zero,
    embeddingDim_eq_zero_iff]
  exact hR

/-- Regular local rings are domains. Not an instance, to avoid loops. -/
theorem isDomain : IsDomain R := by
  induction hn : embeddingDim R using Nat.strong_induction_on generalizing R with
  | h n IH =>
    by_cases hR : IsField R
    · exact hR.isDomain
    obtain ⟨x,hx,hx',hav⟩ := exists_parameter R hR
    let J := Ideal.span ({x} : Set R)
    have : IsRegularLocalRing (R ⧸ J) := quotient_singleton hx hx'
    have hlt : embeddingDim (R ⧸ J) < n := by
      rw [← hn, embeddingDim_quotient_singleton x hx hx']
      exact Nat.lt_add_of_pos_left Nat.one_pos
    have dom := IH _ hlt (R ⧸ J) rfl
    have : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp dom
    obtain ⟨p,hp,hpJ⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ J)
    have hp0 : p = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) p
        p.fg_of_isNoetherianRing _ (jacobson_eq_maximalIdeal _ bot_ne_top).ge
      intro a ha
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (hpJ ha)
      exact Ideal.mul_mem_mul hx ((hp.1.1.mem_or_mem ha).resolve_left (hav _ hp))
    have : NoZeroDivisors R :=
      ⟨fun {a b} e => (show (⊥ : Ideal R).IsPrime from hp0 ▸ hp.1.1).mem_or_mem e⟩
    exact NoZeroDivisors.to_isDomain _

lemma dim_eq : ringKrullDim R = embeddingDim R := by
  rw [← maximalIdeal_height_eq_ringKrullDim, (regular_iff R).mp ‹_›, WithBot.coe_natCast]

end IsRegularLocalRing
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_RegularSmooth
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Smoothness, dimension and regularity over fields

For essentially finite type local rings over a field: formally smooth
implies regular; converse if residual extension formally smooth, e.g.
over a perfect field. Also `rdim = d + t`, with d the Krull dimension
and t the residual transcendence degree.
-/

section
noncomputable section

open IsLocalRing

namespace RingHom

section Cotangent

variable {R A : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    {f : R →+* A} {ι : Type*}

lemma Tangent.exists_jetDual (v : f.Tangent (residue A)) :
    ∃ d : CotangentSpace A →ₗ[ResidueField A] ResidueField A,
      ∀ x : maximalIdeal A, d (jet A x) = v x := by
  let g : maximalIdeal A →ₗ[A] ResidueField A := {
    toFun := fun x => v x
    map_add' := fun _ _ => map_add v _ _
    map_smul' := fun r x => by
      change v (r * x.val) = _
      rw [v.leibniz, (residue_eq_zero_iff _).mpr x.property, zero_mul, add_zero]
      rfl }
  let d := Ideal.Cotangent.lift g (fun x y => by
    change v (x.val * y.val) = 0
    rw [v.leibniz, (residue_eq_zero_iff _).mpr x.property,
      (residue_eq_zero_iff _).mpr y.property, zero_mul, zero_mul, add_zero])
  refine ⟨⟨d.toAddHom, fun c z => ?_⟩, fun x => ?_⟩
  · obtain ⟨r,rfl⟩ := residue_surjective c
    change d (algebraMap _ _ r • z) = algebraMap _ _ r • d z
    rw [algebraMap_smul, algebraMap_smul, map_smul]
  · rfl

end Cotangent

end RingHom

namespace RingHom

lemma surjective_residueField_map {P A : Type*} [CommRing P] [CommRing A]
    [IsLocalRing P] [IsLocalRing A] (g : P →+* A) [IsLocalHom g] (hs : Function.Surjective g) :
    Function.Surjective (ResidueField.map g) := by
  intro z
  obtain ⟨x,rfl⟩ := residue_surjective z
  obtain ⟨y,rfl⟩ := hs x
  exact ⟨_, ResidueField.map_residue g y⟩

end RingHom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_PD
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projective dimension and regular local rings

* `Module.pdLE_of_regularLocal`: pd of a finite module ≤ dimension,
  by induction on dimension. Modding out by a regular parameter
  preserves pd of a syzygy.
* `IsRegularLocalRing.of_pdLE_residue` converse. If the residue field
  has finite pd and `R` is not a field, socle must vanish (else all
  finite pd modules are free: in a short presentation with free syzygy,
  syzygy inclusion stays injective after tensor with the residue field,
  as this field embeds into R). Pick a regular parameter x. Descend the
  hypothesis to R/x: the residue field splits off m/xm, with generator
  the class of x.
* `IsRegularLocalRing.isRegularRing` via pd.
* `IsRegularLocalRing.uniqueFactorizationMonoid`:
  invert a parameter, use localisation to obtain locally factorial;
  Pic vanishes via finite pd (the free resolutions over R imply
  projectives there stably free).
* Smooth corollaries, assembly of `SmoothPD`.
-/

section

universe u v

open CategoryTheory Function IsLocalRing

/-- Bound on projective dimension. -/
abbrev Module.PdLE (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module R M] (n : ℕ) : Prop :=
  HasProjectiveDimensionLE (ModuleCat.of R M) n

open scoped TensorProduct

open TensorProduct
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_Smooth
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Further lemmas on smoothness

* Generic smoothness in characteristic zero.
* Smoothness of morphisms with transitive symmetry.
* Preservation of reducedness.
-/

section

namespace OAI.NumberTheory.Transcendence

open Function

variable {R S : Type*} [CommRing R] [CommRing S]

section Reduced

open Polynomial TensorProduct

theorem natDegree_eq_zero_of_isIntegral [IsReduced R] {p : R[X]} (h : IsIntegral R p) :
    p.natDegree = 0 := by
  obtain ⟨q, hq, he⟩ := h
  have he' : q.comp p = 0 := he
  by_contra hp
  have h := coeff_comp_degree_mul_degree (p := q) hp
  rw [he', coeff_zero, hq.leadingCoeff, one_mul] at h
  have := IsNilpotent.eq_zero (x := p.leadingCoeff) ⟨_, h.symm⟩
  simp at this
  exact hp (by simp [this])

variable (R S) [Algebra R S]

/-- A smooth algebra over a reduced base is reduced.

If x is nilpotent, x⊗X is integral, hence belongs to the base-changed
integral closure. For a reduced ring every integral polynomial is constant.
So x=0 by taking the coefficient of X. -/
theorem isReduced_of_smooth [Algebra.Smooth R S] [IsReduced R] : IsReduced S where
  eq_zero x := by
    rintro ⟨n, hx⟩
    have h : IsIntegral S (x ⊗ₜ[R] (X : R[X])) :=
      ⟨X ^ n, monic_X_pow _, by simp [Algebra.TensorProduct.tmul_pow, hx]⟩
    obtain ⟨y, hy⟩ := (toIntegralClosure_bijective_of_smooth (R := R)).2 ⟨_, h⟩
    let f := (TensorProduct.rid R S).toLinearMap.comp ((lcoeff R 1).lTensor S)
    have hall (z : S ⊗[R] integralClosure R R[X]) :
        f (toIntegralClosure R S R[X] z) = 0 := by
      induction z using OAI.tensorInductionOn with
      | add _ _ h₁ h₂ => simp [h₁, h₂]
      | tmul a p =>
        have hp : (p : R[X]).coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by
          rw [natDegree_eq_zero_of_isIntegral p.prop]
          exact Nat.zero_lt_one)
        simp [toIntegralClosure, f, hp]
    specialize hall y
    rw [hy] at hall
    simpa [f] using hall

end Reduced

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Reduced
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smooth over reduced implies reduced -/

section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

lemma Smooth.isReduced (f : X ⟶ Y) [Smooth f] [IsReduced Y] : IsReduced X := by
  refine @isReduced_of_isReduced_stalk X fun x => ?_
  obtain ⟨U,hU,V,hV,hx,e,_⟩ := Smooth.exists_isStandardSmooth f x
  have h : _root_.IsReduced Γ(X,V) := by
    let := (f.appLE U V e).hom.toAlgebra
    have : Algebra.Smooth Γ(Y,U) Γ(X,V) :=
      RingHom.smooth_algebraMap.mp (Smooth.smooth_appLE f hU hV e)
    exact OAI.NumberTheory.Transcendence.isReduced_of_smooth Γ(Y,U) Γ(X,V)
  exact @isReduced_localizationPreserves _ _ _ _ _ (_) (hV.isLocalization_stalk ⟨x,hx⟩) h

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MumfordTate_Refine_Free
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Support of elements in a free abelian group and maps -/

section
noncomputable section

namespace FreeAbelianGroup
variable {X Y : Type*}

lemma sum_support (a : FreeAbelianGroup X) :
    ∑ x ∈ a.support, coeff x a • of x = a := by
  exact Finsupp.toFreeAbelianGroup_toFinsupp a

lemma coeff_ext {a b : FreeAbelianGroup X} (h : ∀ x, coeff x a = coeff x b) : a = b :=
  (equivFinsupp X).injective (Finsupp.ext h)

lemma coeff_of [DecidableEq X] (x x' : X) :
    coeff x (of x') = if x' = x then 1 else 0 := by
  simp [coeff, Finsupp.single_apply]

lemma coeff_map_of_injective {f : X → Y} (hf : Function.Injective f)
    (a : FreeAbelianGroup X) (x : X) :
    coeff (f x) (map f a) = coeff x a := by
  classical
  induction a using FreeAbelianGroup.induction_on <;> simp [*, coeff_of, map_of_apply, hf.eq_iff]

lemma map_injective {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro a b e
  refine coeff_ext (fun x ↦ ?_)
  rw [← coeff_map_of_injective hf, ← coeff_map_of_injective hf b, e]

lemma of_mem_support_map (f : X → Y) (a : FreeAbelianGroup X) (y : Y)
    (hy : y ∈ (map f a).support) : ∃ x ∈ a.support, f x = y := by
  classical
  by_contra! hn
  apply (mem_support_iff ..).mp hy
  rw [← sum_support a, map_sum, map_sum]
  exact Finset.sum_eq_zero (fun x hx ↦ by simp [map_of_apply, coeff_of, hn x hx])

lemma mem_range_map (f : X → Y) (b : FreeAbelianGroup Y) :
    (∃ a, map f a = b) ↔ ∀ y ∈ b.support, ∃ x, f x = y := by
  constructor
  · rintro ⟨a,rfl⟩ y hy
    obtain ⟨x,_,e⟩ := of_mem_support_map f a y hy
    exact ⟨x,e⟩
  · intro h
    choose g hg using h
    refine ⟨∑ y ∈ b.support.attach, coeff y.val b • of (g y.val y.prop), ?_⟩
    simp_rw [map_sum, map_zsmul, map_of_apply, hg]
    exact (b.support.sum_attach (fun y ↦ coeff y b • of y)).trans (sum_support b)

end FreeAbelianGroup
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_TensorPrice_Square
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: non-tree and assembly.

Why do wire metrics of these prices realize plane distances? Otherwise
they'd all be trees. Then separation would give an asymptotically cheap
purchase of a crossing by planar pairings; we contradict the six papers'
robust Euclidean price and mesh separator.

Square setup analogous to Tensor/Tropical/Crossing (there for different
prices, building *towards* robust Euclidean price).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open scoped Classical

open Filter Topology
open scoped Pointwise

namespace Square

abbrev S := Fin 4

end Square

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_Matrix_BlockUnitriangular
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upper block-unitriangular matrices

Shared API parallel to `Matrix.BlockTriangular`. Here a block function
`b : m → α` takes values in a preorder (e.g. a grading or a total order).
The **strict** region consists of `(i,j)` with `b i < b j`.

* `Matrix.BlockStrictTriangular`: supported in the strict region.
* `Matrix.BlockUnitriangular`: agrees with 1 off the strict region.
* `Matrix.blockDepth`: replace the block function with one landing
  in the naturals, bounded by the matrix size.
-/

section

namespace Matrix

variable {m n α β R S : Type*}

/-- Strictly upper triangular with respect to blocks. -/
def BlockStrictTriangular [Zero R] [Preorder α] (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = 0

/-- Upper unitriangular with respect to blocks. -/
def BlockUnitriangular [DecidableEq m] [Zero R] [One R] [Preorder α]
    (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = (1 : Matrix m m R) i j

section Depth
variable [Preorder α]

open scoped Classical in
/-- Number of indices in blocks strictly below the given one. -/
noncomputable def blockDepth [Fintype m] (b : m → α) (i : m) : ℕ :=
  Finset.card {j | b j < b i}

theorem blockDepth_lt_card [Fintype m] (b : m → α) (i : m) : blockDepth b i < Fintype.card m := by
  classical
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun h => ?_⟩
  exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ i))).2

theorem blockDepth_lt [Fintype m] {b : m → α} {i j : m} (h : b i < b j) :
    blockDepth b i < blockDepth b j := by
  classical
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun hc => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans h⟩
  · exact lt_irrefl _ (Finset.mem_filter.mp (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2

end Depth

section Strict
variable {b : m → α} {M N : Matrix m m R} {i j : m}

namespace BlockStrictTriangular

section
variable [Preorder α] [Zero R]

theorem lt (h : M.BlockStrictTriangular b) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h hb)

end

protected theorem neg [Preorder α] [NegZeroClass R] (h : M.BlockStrictTriangular b) :
    (-M).BlockStrictTriangular b :=
  fun _ _ hij => by rw [neg_apply, h hij, neg_zero]

protected theorem sum {ι : Type*} [Preorder α] [AddCommMonoid R] {s : Finset ι}
    {f : ι → Matrix m m R} (h : ∀ i ∈ s, (f i).BlockStrictTriangular b) :
    (∑ i ∈ s, f i).BlockStrictTriangular b := by
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k hk => h k hk hij

section
variable [Fintype m] [NonUnitalNonAssocSemiring R]

theorem mul_of_le [Preorder α] (h : M.BlockStrictTriangular b)
    (k : ∀ ⦃i j⦄, N i j ≠ 0 → b i ≤ b j) :
    (M * N).BlockStrictTriangular b := by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  exact hij ((h.lt (left_ne_zero_of_mul hne)).trans_le (k (right_ne_zero_of_mul hne)))

protected theorem mul [Preorder α] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M * N).BlockStrictTriangular b :=
  h.mul_of_le fun _ _ hn => (k.lt hn).le

end

variable [DecidableEq m] [Preorder α] [Fintype m] [Semiring R]

protected theorem pow (h : M.BlockStrictTriangular b) (k : ℕ) :
    (M ^ (k+1)).BlockStrictTriangular b := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ]; exact ih.mul h

/-- Degree drop for an ordered product. -/
theorem depth_add_length_le {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hne : l.prod i j ≠ 0) :
    blockDepth b i + l.length ≤ blockDepth b j := by
  induction l generalizing i with
  | nil =>
    simp [one_apply] at hne
    obtain ⟨rfl, _⟩ := hne
    simp
  | cons M l ih =>
    rw [List.prod_cons, mul_apply] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hi := blockDepth_lt ((h M List.mem_cons_self).lt (left_ne_zero_of_mul hk))
    have hj := ih (fun N hn => h _ (List.mem_cons_of_mem _ hn)) (right_ne_zero_of_mul hk)
    rw [List.length_cons]
    omega

theorem prod_eq_zero {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hlen : Fintype.card m ≤ l.length) : l.prod = 0 := by
  ext i j
  rw [zero_apply]
  by_contra hne
  exact (blockDepth_lt_card b j).not_ge
    (hlen.trans (le_add_self.trans (depth_add_length_le h hne)))

theorem pow_card_eq_zero (h : M.BlockStrictTriangular b) :
    M ^ Fintype.card m = 0 := by
  rw [← List.prod_replicate]
  exact prod_eq_zero (b := b) (by simpa using fun _ => h) (by simp)

end BlockStrictTriangular
end Strict

section Unit
variable [DecidableEq m] [Preorder α] {b : m → α} {M N : Matrix m m R} {i j : m}

theorem blockUnitriangular_one [Zero R] [One R] :
    BlockUnitriangular (1 : Matrix m m R) b := fun _ _ _ => rfl

theorem blockUnitriangular_iff [AddGroup R] [One R] :
    M.BlockUnitriangular b ↔ (M - 1).BlockStrictTriangular b := by
  simp only [BlockUnitriangular, BlockStrictTriangular, sub_apply, sub_eq_zero]

namespace BlockUnitriangular

theorem sub_one [AddGroup R] [One R] (h : M.BlockUnitriangular b) :
    (M - 1).BlockStrictTriangular b := blockUnitriangular_iff.mp h

section
variable [Zero R] [One R]

protected theorem diag (h : M.BlockUnitriangular b) (i : m) : M i i = 1 := by
  rw [h (lt_irrefl _), one_apply_eq]

theorem eq_zero (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : ¬ b i < b j) : M i j = 0 := by
  rw [h hij, one_apply_ne hne]

theorem lt (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h.eq_zero hne hb)

theorem le (h : M.BlockUnitriangular b) (hij : M i j ≠ 0) : b i ≤ b j := by
  rcases eq_or_ne i j with rfl|hne
  · exact le_rfl
  exact (h.lt hne hij).le

protected theorem map [Zero S] [One S] {F : Type*} [FunLike F R S]
    [ZeroHomClass F R S] [OneHomClass F R S]
    (h : M.BlockUnitriangular b) (f : F) : (M.map f).BlockUnitriangular b := by
  intro i j hij
  rw [map_apply, h hij, one_apply, one_apply]
  split <;> simp

end

theorem add [AddZeroClass R] [One R] (h : M.BlockUnitriangular b)
    (k : N.BlockStrictTriangular b) : (M + N).BlockUnitriangular b :=
  fun _ _ hij => by rw [add_apply, h hij, k hij, add_zero]

variable [Fintype m]

protected theorem mul [NonAssocSemiring R] (h : M.BlockUnitriangular b)
    (k : N.BlockUnitriangular b) : (M * N).BlockUnitriangular b := by
  intro i j hij
  rw [mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [h.diag, k hij, one_mul]
  intro l _ hne
  by_contra hn
  exact hij ((h.lt hne.symm (left_ne_zero_of_mul hn)).trans_le (k.le (right_ne_zero_of_mul hn)))

section
variable [Ring R]

theorem left_inverse_eq (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N = ∑ i ∈ Finset.range (Fintype.card m + 1), (1 - M) ^ i := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  have he := mul_neg_geom_sum (1 - M) (Fintype.card m + 1)
  rw [sub_sub_cancel, pow_succ, hw.pow_card_eq_zero, zero_mul, sub_zero] at he
  exact left_inv_eq_right_inv k he

theorem left_inverse (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N.BlockUnitriangular b := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  rw [h.left_inverse_eq k, Finset.sum_range_succ', pow_zero, add_comm]
  exact blockUnitriangular_one.add (.sum fun i _ => hw.pow i)

end

end BlockUnitriangular
end Unit

end Matrix
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_MvPolynomial_Coefficient
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient extraction in multi-index order -/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

-- `MvPolynomial.coeff` (exponent before the polynomial) is now in Mathlib.

theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q :=
  coeff_add m p q

@[simp] theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 :=
  coeff_zero m


@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a

theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m

theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m

theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m

end MvPolynomial
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_MvPolynomial_Hasse
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hasse derivatives of multivariate polynomials

General-purpose API for Taylor expansion in several variables over an
arbitrary commutative semiring. Includes the multi-index binomial coefficients
`Finsupp.choose`.

* `MvPolynomial.hasseSeries`: universal expansion `p ↦ p(X + Y)`.
* `MvPolynomial.hasse k`: the `Y^k` coefficient, as a linear map. Explicit
  formulas `hasse_monomial`, `coeff_hasse`, `hasse_mul`, `hasse_hasse`.
* `MvPolynomial.eval₂Hom_add_vars`: Taylor expansion at arbitrary values in
  a commutative semiring.
* `MvPolynomial.translate`: translation of variables by a constant vector;
  coefficients via Hasse derivatives.
-/

section
noncomputable section

variable {σ : Type*}

namespace Finsupp

/-- Induct on multi-indices one coordinate increment at a time. -/
@[elab_as_elim] theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm

/-- The product of the coordinatewise binomial coefficients.
In particular, zero unless `k ≤ n`. -/
def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose

variable (n k : σ →₀ ℕ)

@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]

end Finsupp

namespace MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)

/-- `hasseSeries p` is `p(X + Y)` as a polynomial in `Y` with coefficients
polynomials in `X`. -/
def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i

@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..

@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..

/-- The multivariate Hasse derivative indexed by `k`. -/
def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap

@[simp] theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl

@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff

section Translate

/-- Translate the variables by a constant vector. -/
def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i

variable (a b : σ → R)

@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..

@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..

@[simp] theorem translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp

end Translate

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

namespace MvPolynomial

variable {σ R : Type*}

/-- Weight of a monomial at a nonnegative polyradius. -/
def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n

section Radius

variable (r : σ → ℝ≥0)

lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity

@[simp]
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]

@[simp]
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]

lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

@[simp]
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)

end Radius

/-- Triangle inequality for any subadditive function. -/
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f

section Weighted

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)

namespace L1Aux

-- Construct additive seminorm first; multiplicativity bound by expanding both factors.
def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)

lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]

lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul_monomial, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)

end L1Aux

/-- Weighted ℓ¹ seminorm on polynomials. -/
def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r

lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl

lemma coeff_weight_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p := by
  by_cases h : coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (mem_support_iff.mpr h)

lemma coeff_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p := by
  simpa using coeff_weight_le_l1 v 1 d p

@[simp]
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..

@[simp]
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]

@[simp]
lemma l1_one : l1 v r 1 = v 1 := l1_C ..

@[simp]
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]

end Weighted

end MvPolynomial

namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm

open MvPolynomial

variable {σ R : Type*}

scoped instance instSeminormedCommRingMvPolynomial_solutions [SeminormedCommRing R] : SeminormedCommRing (MvPolynomial σ R) where
  __ := (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __ := (inferInstance : CommRing (MvPolynomial σ R))

end OAI.NumberTheory.Transcendence.MvPolynomialNorm

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace MvPolynomial

variable {σ R : Type*} [SeminormedCommRing R]

lemma norm_coeff_le (d : σ →₀ ℕ) (p : MvPolynomial σ R) : ‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_MvPolynomial_Support
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tracking monomials under polynomial substitution

`MvPolynomial.mem_support_bind₁_rel`: Any output monomial lifts to an input monomial to which
it is related, for any relation respecting addition and relating each variable to each
monomial in its image. `mem_support_bind₁_le` and `mem_support_bind₁_eq` specialize to weights.
-/

section

namespace MvPolynomial

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Add one variable at a time. -/
@[elab_as_elim]
theorem _root_.Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h

end MvPolynomial
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_MvPolynomial_Sum
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting variables into two blocks

API for `MvPolynomial.sumAlgEquiv`: coefficient and degree formulas;
compatibility with change of coefficients, substitution and ℓ¹-(semi)norms.
-/

section
noncomputable section

open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ τ : Type*}

namespace Finsupp

@[elab_as_elim]
lemma induction_sumElim {γ : Type*} [Zero γ] {motive : (σ ⊕ τ →₀ γ) → Prop}
    (d : σ ⊕ τ →₀ γ) (sumElim : ∀ a b, motive (sumElim a b)) : motive d := by
  rw [← comapDomain_sumElim_comapDomain d]
  exact sumElim ..

@[simp]
lemma degree_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (a.sumElim b).degree = a.degree + b.degree :=
  sum_sumElim a b (fun _ n => n)

end Finsupp

namespace MvPolynomial

variable {R S : Type*}

section

variable [CommSemiring R] [CommSemiring S]
  (a : σ →₀ ℕ) (b : τ →₀ ℕ)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))

lemma coeff_coeff_sumAlgEquiv :
    coeff b (coeff a (sumAlgEquiv R σ τ p)) = coeff (a.sumElim b) p := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) Finsupp.sumFinsuppAddEquivProdFinsupp p (a, b)

lemma coeff_coeff_commAlgEquiv :
    coeff a (coeff b (commAlgEquiv R σ τ q)) = coeff b (coeff a q) := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) AddEquiv.prodComm
    ((AddMonoidAlgebra.curryAlgEquiv R).symm q) (b, a)

lemma eval₂Hom_sumAlgEquiv (f : R →+* S) (x : σ → S) (y : τ → S) :
    eval₂Hom (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂Hom f (Sum.elim x y) p := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => rw [map_add, map_add, map_add, h, g]
  | mul_X _ i h =>
    rw [map_mul, map_mul, map_mul, h]
    cases i <;> simp

lemma mem_support_coeff_sumAlgEquiv :
    b ∈ (coeff a (sumAlgEquiv R σ τ p)).support ↔ a.sumElim b ∈ p.support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff b (coeff a (sumAlgEquiv R σ τ p)) ≠ 0 ↔ coeff (a.sumElim b) p ≠ 0
  rw [coeff_coeff_sumAlgEquiv]

lemma commAlgEquiv_sumAlgEquiv :
    commAlgEquiv R σ τ (sumAlgEquiv R σ τ p) =
      sumAlgEquiv R τ σ (rename Sum.swap p) := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => simp only [map_add, h, g]
  | mul_X _ i h => cases i <;> simp [h]

end

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_Rank
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared matrix rank lemmas

* Detection of rank by minors
* Invariance by field extension
* Sylvester's rank inequality

`det_submatrix_ne_zero_iff` adapts and generalizes code from
OAI/Computability/VPVNP/RankMinors.lean (OpenAI; Apache-2.0; see LICENSE).
`finrank_map_add_finrank_inf_ker` adapts code from
OAI/Computability/RationalHitting/LaurentReduction.lean (same license).
-/

section

namespace Matrix

variable {K L : Type*} [Field K] [Field L]
variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype q]

open Set in
/-- At the rank of the matrix, the nonzero minors are precisely the pairs of
independent row and column selections. -/
theorem det_submatrix_ne_zero_iff [DecidableEq q] (M : Matrix m n K)
    (hq : M.rank = Fintype.card q) (rows : q → m) (cols : q → n) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    -- The selected rows span the whole row space before restriction to the columns.
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    -- Restricting both equal spaces to the selected columns preserves equality.
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card q := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero

lemma exists_independent_rows (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ m, LinearIndependent K (M.row ∘ f) := by
  classical
  obtain ⟨ι, s, hs, hs', hi⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective s hs
  replace h : Fintype.card q ≤ Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs',
      ← M.rank_eq_finrank_span_row]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e.trans ⟨s, hs⟩, hi.comp _ e.injective⟩

lemma exists_independent_cols (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ n, LinearIndependent K (M.col ∘ f) :=
  M.transpose.exists_independent_rows (by simpa using h)

lemma exists_submatrix_det_ne_zero [DecidableEq q] (M : Matrix m n K)
    (h : Fintype.card q ≤ M.rank) :
    ∃ (f : q ↪ m) (g : q ↪ n), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := M.exists_independent_rows h
  let N := M.submatrix f id
  have hN : N.rank = Fintype.card q := N.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  obtain ⟨g, hg⟩ := N.exists_independent_cols hN.ge
  exact ⟨f, g, (N.det_submatrix_ne_zero_iff hN id g).mpr ⟨hf, hg⟩⟩

omit [Fintype m] in
lemma le_rank_of_submatrix_det_ne_zero [DecidableEq q] {M : Matrix m n K}
    {f : q → m} {g : q → n} (h : (M.submatrix f g).det ≠ 0) :
    Fintype.card q ≤ M.rank := by
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
  exact M.rank_submatrix_le _ _

/-- Detection of rank by (all) minors. -/
theorem le_rank_iff_minor (M : Matrix m n K) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (f : Fin r → m) (g : Fin r → n), (M.submatrix f g).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f, g, h⟩ := M.exists_submatrix_det_ne_zero
      (show Fintype.card (Fin r) ≤ M.rank by simpa using h)
    exact ⟨_, _, h⟩
  · rintro ⟨f, g, h⟩
    simpa only [Fintype.card_fin] using le_rank_of_submatrix_det_ne_zero h

end Matrix
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_GrammarSocket
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soup calculus for the tensor-network diagonal

We work with multisets ("soups") of local records with sockets. A soup
balances if the multiset of sockets is invariant under swap; this is
an additive constraint. A soup can be replayed by arranging its records
on a port graph respecting matches. In our applications, local certificates
imply injective sockets in every such arrangement.

This file gives:

* a presentation calculus via `Multiset.tab`, for working with multisets
  as families up to unique or nonunique reindexing;
* the equivalence of balancing and realizability;
* local environments as sockets.
-/

section

noncomputable section

namespace Multiset

variable {I J X Y : Type*}

/-- Tabulate a family as a multiset. Uses `Finite` rather than `Fintype`. -/
def tab [Finite I] (f : I → X) : Multiset X :=
  let _ := Fintype.ofFinite I
  Finset.univ.val.map f

theorem tab_def [Fintype I] (f : I → X) : tab f = Finset.univ.val.map f := by
  rw [tab]
  congr!

theorem tab_eq_sum [Fintype I] (f : I → X) : tab f = ∑ i, ({f i} : Multiset X) := by
  rw [tab_def, Finset.sum_eq_multiset_sum]
  symm
  convert sum_map_singleton (Finset.univ.val.map f) using 1
  all_goals try with_reducible_and_instances rfl
  rw [map_map]; rfl

@[to_additive]
theorem prod_tab [Fintype I] [CommMonoid X] (f : I → X) : (tab f).prod = ∏ i, f i := by
  rw [tab_def]; rfl

variable [Finite I] [Finite J]

@[simp]
theorem map_tab (f : I → X) (g : X → Y) : (tab f).map g = tab (fun i => g (f i)) :=
  map_map ..

@[simp]
theorem mem_tab {f : I → X} {x : X} : x ∈ tab f ↔ ∃ i, f i = x := by
  simp [tab]

@[simp]
theorem card_tab (f : I → X) : card (tab f) = Nat.card I := by
  let := Fintype.ofFinite I
  simp [tab_def, Nat.card_eq_fintype_card]

theorem nodup_tab {f : I → X} : Nodup (tab f) ↔ Function.Injective f := by
  let := Fintype.ofFinite I
  simp [tab_def, nodup_map_iff_inj_on Finset.univ.nodup, Function.Injective]

theorem count_tab [DecidableEq X] (f : I → X) (x : X) :
    count x (tab f) = Nat.card {i // f i = x} := by
  let := Fintype.ofFinite I
  simp [tab_def, count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm (a := x)]
  rfl

theorem tab_reindex (e : I ≃ J) (g : J → X) : tab (fun i => g (e i)) = tab g := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, tab_eq_sum]
  exact e.sum_comp (fun j => {g j})

theorem tab_eq_iff {f : I → X} {g : J → X} :
    tab f = tab g ↔ ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  constructor
  · intro h
    classical
    have hall (x : X) : Nat.card {i // f i = x} = Nat.card {j // g j = x} := by
      rw [← count_tab, ← count_tab, h]
    let E (x : X) := Classical.choice (Finite.card_eq.mp (hall x))
    exact ⟨Equiv.ofFiberEquiv E, fun i => (Equiv.ofFiberEquiv_map E i).symm⟩
  · rintro ⟨e, h⟩
    rw [funext h, tab_reindex]

universe u

theorem exists_tab {Z : Type u} (m : Multiset Z) :
    ∃ (I : Type u) (_ : Fintype I) (f : I → Z), tab f = m := by
  classical
  refine ⟨m, inferInstance, (fun a => ↑a), ?_⟩
  rw [tab_def]
  exact m.map_univ_coe

/-- Re-align a lifted multiset to a chosen presentation. -/
theorem exists_tab_of_map_eq {p : Y → X} {m : Multiset Y} {f : I → X}
    (h : m.map p = tab f) :
    ∃ g : I → Y, tab g = m ∧ ∀ i, p (g i) = f i := by
  obtain ⟨J, _, g, rfl⟩ := exists_tab m
  rw [map_tab] at h
  obtain ⟨e,he⟩ := tab_eq_iff.mp h.symm
  exact ⟨(g <| e ·), tab_reindex .., fun i => (he i).symm⟩

theorem tab_ext {f : I → X} (hf : Function.Injective f) {p : Y → X}
    {g k : I → Y} (hg : ∀ i, p (g i) = f i) (hk : ∀ i, p (k i) = f i)
    (h : tab g = tab k) : g = k := by
  obtain ⟨e,he⟩ := tab_eq_iff.mp h
  funext i
  have : e i = i := hf <| by rw [← hk, ← he, hg]
  rw [he, this]

theorem tab_sigma {K : I → Type*} [∀ i, Finite (K i)] (f : Sigma K → X) :
    tab f = (tab fun i => tab fun j => f ⟨i,j⟩).sum := by
  let := Fintype.ofFinite I
  let (i : I) := Fintype.ofFinite (K i)
  rw [tab_eq_sum, sum_tab, Fintype.sum_sigma]
  simp_rw [tab_eq_sum]

theorem tab_prod (f : I × J → X) :
    tab f = (tab fun i => tab fun j => f (i,j)).sum := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, sum_tab, Fintype.sum_prod_type]
  simp_rw [tab_eq_sum]

theorem filter_tab (p : X → Prop) [DecidablePred p] (f : I → X) :
    (tab f).filter p = tab (fun i : {i // p (f i)} => f i) := by
  let := Fintype.ofFinite I
  rw [tab_def, tab_def, filter_map]
  exact (Finset.univ_val_map_subtype_restrict f (p ∘ f)).symm

/-- A balanced tabulation can be paired involutively. -/
theorem tab_involutive {s : X → X} (hs : Function.Involutive s) {f : I → X}
    (h : tab f = tab (s ∘ f)) :
    ∃ g : I → I, Function.Involutive g ∧ ∀ i, f (g i) = s (f i) := by
  classical
  have hc (x : X) : Nat.card {i // f i = x} = Nat.card {i // f i = s x} := by
    rw [← count_tab f (s x), h, count_tab]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => hs.injective.eq_iff.symm))
  -- rank copies of each key
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun x => Finite.equivFin {i // f i = x})
  have fst (i : I) : (e i).1 = f i := rfl
  let flip (p : (x : X) × Fin (Nat.card {i // f i = x})) :
      (x : X) × Fin (Nat.card {i // f i = x}) := ⟨s p.1, Fin.cast (hc _) p.2⟩
  have flip2 : Function.Involutive flip := by
    intro p
    apply Sigma.ext (hs p.1)
    exact (Fin.heq_ext_iff (congrArg (fun x => Nat.card {i // f i = x}) (hs p.1))).mpr rfl
  refine ⟨(e.symm <| flip <| e ·), ?_, fun i => ?_⟩
  · simp [Function.Involutive, flip2 _]
  · rw [← fst, Equiv.apply_symm_apply]
    rfl

end Multiset
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_Soup
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two description formats for scalar expressions in the diagonal

* `Host`: contraction with a uniform tensor at each processor of
  a hypercube, thick cable on each edge, with a weighted sum over "pins".
* `Soup`: weighted enumeration of multisets of rows subject to
  additive global constraints, called "charges". (For instance,
  balancing message sends/receives.)

Both compute a scalar given the same external `Input`. This file
defines the formats and their semantics; complexity constraints on
formats are given separately.
-/

section
noncomputable section

namespace Multiset

/-! Convenience lemmas: at most `(Nat.card α+1)^n` multisets of
cardinality ≤ n. -/

variable {α : Type*}

def encoderOfCardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    {m // P m} ↪ (Fin n → Option α) where
  toFun m i := m.val.toList[i.val]?
  inj' := by
    rintro ⟨m,hm⟩ ⟨m',hm'⟩ he
    apply Subtype.ext
    change m = m'
    suffices hl : m.toList = m'.toList by
      rw [← m.coe_toList, ← m'.coe_toList, hl]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun he ⟨i, hi⟩
    · have := h m hm
      have := h m' hm'
      rw [List.getElem?_eq_none (by rw [length_toList]; omega),
          List.getElem?_eq_none (by rw [length_toList]; omega)]

end Multiset
end
end
end

section
-- module Solutions.OAIQ843VT.WeakLimit
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

variable {I Y : Type*} {X : I → Type*}
variable [TopologicalSpace Y] [∀ i, TopologicalSpace (X i)]

section

/-- Expectation, with a notion of allowed samples (e.g. membership in support). -/
structure Stage (Z : Type*) [TopologicalSpace Z] where
  mean : C(Z, ℝ) →ₗ[ℝ] ℝ
  const (c : ℝ) : mean (ContinuousMap.const _ c) = c
  good : Set Z
  upper (f) : ∃ z ∈ good, mean f ≤ f z

/-- The varying observables converge along every family of samples. -/
def PointwiseLimit (U : Ultrafilter I) (L : (∀ i, X i) → Y)
    (f : C(Y, ℝ)) (g : ∀ i, C(X i, ℝ)) : Prop :=
  ∀ x, Tendsto (fun i => g i (x i)) U (𝓝 (f (L x)))

/-- The desired transfer of all observable moments. -/
def HasWeakLimit (A : ∀ i, Stage (X i)) (U : Ultrafilter I)
    (L : (∀ i, X i) → Y) [MeasurableSpace Y] (μ : Measure Y) : Prop :=
  ∀ (f : C(Y, ℝ)) (g : ∀ i, C(X i, ℝ)), PointwiseLimit U L f g →
    Tendsto (fun i => (A i).mean (g i)) U (𝓝 (∫ y, f y ∂μ))

end

end OAI.MeasureTheory.WeakLimit
end
end


