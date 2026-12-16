-- Prove2me | Definitions.hex_72.hex_f2.Def_OAIQ845VU028
-- name    : OAIQ845VU028
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T07:39:50.254634+00:00
-- url     : https://prove2.me/theorems/72f23386-a5d6-5bd8-aab9-19ebb3ee5b66
-- title:
--   Definitions bundle OAIQ845VU028 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 141 declarations of OpenAI's Lean: 77 definitions, 8 inductive types or structures, 6 instances and 50 theorems. The definitions and types are `AlgebraicGeometry.Scheme.dApp`, `AlgebraicGeometry.Scheme.modUnitIso`, `AlgebraicGeometry.Scheme.onApp`, `AlgebraicGeometry.Scheme.relativeDx`, `AlgebraicGeometry.Scheme.toRel`, `OAI.NumberTheory.Transcendence.Geom.Models.eval`, `OAI.NumberTheory.Transcendence.ModSh.Alt.toSecAlt`, `OAI.NumberTheory.Transcendence.ModSh.Equiv.toIso`, `OAI.NumberTheory.Transcendence.ModSh.Hom.asArrow`, `OAI.NumberTheory.Transcendence.ModSh.Map.schemePullArrow`, `OAI.NumberTheory.Transcendence.ModSh.Map.schemePushArrow`, `OAI.NumberTheory.Transcendence.ModSh.Multi.toSecMulti`, `OAI.NumberTheory.Transcendence.ModSh.Pairing.toSecPairing`, `OAI.NumberTheory.Transcendence.ModSh.SecAlt`, `OAI.NumberTheory.Transcendence.ModSh.SecMulti`, `OAI.NumberTheory.Transcendence.ModSh.SecPairing`, `OAI.NumberTheory.Transcendence.ModSh.exteriorUniversal`, `OAI.NumberTheory.Transcendence.ModSh.tensorUniversal`, `OAI.NumberTheory.Transcendence.QC.Bridge.onIso`, `OAI.NumberTheory.Transcendence.RingSh.Map.modAdjunction`, `OAI.NumberTheory.Transcendence.RingSh.Map.pullPushHom`, `OAI.NumberTheory.Transcendence.RingSh.Realization.Compatible.pullArrow`, `OAI.NumberTheory.Transcendence.RingSh.Realization.Compatible.pullIso`, `OAI.NumberTheory.Transcendence.RingSh.Realization.Compatible.pullIsoApp`, `OAI.NumberTheory.Transcendence.RingSh.Realization.Compatible.pushArrow`, `OAI.NumberTheory.Transcendence.RingSh.Realization.Compatible.pushIso`, `OAI.NumberTheory.Transcendence.RingSh.Realization.Compatible.pushIsoApp`, `OAI.NumberTheory.Transcendence.RingSh.Realization.asRingSheaf`, `OAI.NumberTheory.Transcendence.RingSh.Realization.modSheafify`, `OAI.NumberTheory.Transcendence.RingSh.Realization.modSheafifyAdj`, `OAI.NumberTheory.Transcendence.RingSh.Realization.onSetFunctor`, `OAI.NumberTheory.Transcendence.RingSh.Realization.overCompare`, `OAI.NumberTheory.Transcendence.RingSh.Realization.overEquivalence`, `OAI.NumberTheory.Transcendence.RingSh.Realization.overIso`, `OAI.NumberTheory.Transcendence.RingSh.Realization.overRestrict`, `OAI.NumberTheory.Transcendence.RingSh.Realization.overUnitIso`, `OAI.NumberTheory.Transcendence.RingSh.Realization.presheafModFunctor`, `OAI.NumberTheory.Transcendence.RingSh.Realization.presheafTMul`, `OAI.NumberTheory.Transcendence.RingSh.Realization.presheafTensor`, `OAI.NumberTheory.Transcendence.RingSh.Realization.restrict` and 45 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Geo_Topos_AbSingle`, `Transcendence_Geo_Topos_AbStep`, `Transcendence_LogFam_DifferentialSheaf`, `Transcendence_ModSh_Comparison`, `Transcendence_ModSh_TensorOperations`, `Transcendence_QC_Comparison`, `Transcendence_RingSh_DirectImage`, `Transcendence_RingSh_Restriction`, `Transcendence_RingSh_SchemeModules`, `Transcendence_Sheets_Stalks`, `Transcendence_ToposInterop_AbelianSheaves`, `Transcendence_ToposInterop_ChartMaps`, `Vojta_Comparison_Archimedean`, `Vojta_Comparison_LineBundle`, `Vojta_Comparison_LocalOrder`, `Vojta_Geometry_Comparison_LineBundles`, `Vojta_Geometry_Comparison_TensorProduct`, `Vojta_Geometry_Comparison_VolumeCriterion`, `Vojta_Geometry_LineBundle_InvertibleSheaves`, `Vojta_Geometry_Logarithmic_BundleCriterion`, `Vojta_Geometry_Logarithmic_BundleProperties`.
--
--   **Imports.** It imports the published bundle `Def_VojtaUnbounded`; the bundle `OAIQ845VU027` of this split.
--
--   **Imported by** (directly, in this split): the proof of `OAI.NumberTheory.Vojta.Unbounded.truncatedHeight_of_relativeJacobian_s845`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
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
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Laurent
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
import Mathlib.AlgebraicGeometry.Modules.Sheaf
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
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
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
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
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
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.TorsionFree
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
import Mathlib.RingTheory.KrullDimension.Basic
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
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.OrderOfVanishing.Basic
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
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_fd.hex_64.Def_VojtaUnbounded
import Definitions.hex_75.hex_a1.Def_OAIQ845VU027

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Topos_AbSingle
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An abelian sheaf in a single degree

`A.single n` has stalk complexes `Cx.single n _` (subgroups).
This file also records scalar-compatibility lemmas for
`AbSh.Hom` and `AbSh.Arrow`.

* For arrows (varying site) and homs (same site),
  `.single` on morphisms, `.descSingle` and `.liftSingle`.
* `AbSh.single.val` and `mk` component maps,
  `toConst`/`fromConst` and `toPull`/`fromPull`
  (identity on stalks).
* `.constSingle` and `.descConstSingle` variants when mapping
  from constant single coefficients (e.g. periods).
* `AbSh.ShortExact`, `ShortExact.single`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site} {R : Site}
variable {K L M : Type*} [Ring K] [Ring L] [Ring M]
variable {σ : K →+* L} {τ : L →+* M} {n : ℤ}

namespace AbSh

instance instScalarSingleOfScalar (n : ℤ) (A : AbSh S) [A.Scalar K] : (A.single n).Scalar K where
  scalar p := inferInstanceAs ((Cx.single n (A.stalk p)).Scalar K)
  map _ r _ _ hs := A.sheets.map_scalar r hs

/-! ## Functoriality -/

/-! ## Maps from or into a single -/

/-! ## Constants and pullback -/

/-! ## Bounds and exactness -/

end AbSh

open Function

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Topos_AbStep
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Abelian columns

`A.SectionsOn U` for `U : Sh S`; `A.step n` iterated sky; `A.Cell U n`
sections of step n; coboundary `A.δ`. We inherit step constructions
from complexes using the everywhere-`A`, d=0 complex `A.flatCx`.

Low discontinuous readout: `read0`, `read1`, `read2`, natural
isomorphisms under which the coboundaries become `δ0`, `δ1`.
(Deeper definitional equalities on iterated skies may be
extremely expensive; we derive the index-2 formula from
a recursive evaluation one outer sky layer at a time.)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L] {σ : K →+* L}
variable {U : Sh S} {V : Sh T} {W : Sh R} {U' : Sh S} {U'' : Sh S}
variable {A : AbSh S} {B : AbSh T} {C : AbSh R} {A' : AbSh S} {A'' : AbSh S}

/-! ## Term lemmas -/

variable (i : ℤ)

namespace AbSh

/-! ## Iterated skies and cofaces -/

instance instScalarFlatCxOfScalar [A.Scalar K] : A.flatCx.Scalar K where
  scalar p := {
    inst _ := inferInstanceAs (Module K (A.stalk p))
    d_smul _ r _ := (show r • (0 : A.stalk p) = 0 from smul_zero _).symm
  }
  map _ _ := A.sheets.map_scalar _

instance instScalarStep [A.Scalar K] (n : ℕ) : (A.step n).Scalar K :=
  inferInstanceAs (((A.flatCx.step n).term 0).Scalar K)

instance instScalarSky [A.Scalar K] : A.sky.Scalar K :=
  inferInstanceAs ((A.step 0).Scalar K)

end AbSh

/-! ## The abelian cochain terms and differentials -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_ToposInterop_AbelianSheaves
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Equivalence with Mathlib sheaves of abelian groups

As for sets in Interop. `Site.abFunctor h` is induced by taking sections
on charts; fully faithful additive, equivalence in the stable universe range.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

universe u v

variable {S : Site.{u}}

namespace ToposInterop

variable {C : Type u} [Category.{0} C]

scoped instance hasSheafifyAb (J : GrothendieckTopology C) :
    HasSheafify J AddCommGrpCat.{max u v} :=
  hasSheafifyEssentiallySmallSite.{_,_,_,_,max u v} J _

end ToposInterop

open scoped ToposInterop

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_ModSh_Comparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite

universe u v w

variable {S : Site.{u}} {J : GrothendieckTopology S.Obj}

/-! ## Lifting binary operations -/

namespace RingSh

namespace Realization

variable {R : RingSh S} {R' : Sheaf J RingCat}
variable (e : Realization R R')

open scoped ToposInterop

variable {R : RingSh.{u, v} S} {R' : Sheaf J RingCat.{max u v}}
variable (e : Realization R R')

def unitIso : e.modFunctor.obj R.self ≅ SheafOfModules.unit R' :=
  (isoMk (fun U => (e.app U).toAddEquiv)
    (fun _ _ i x => e.naturality i x) (fun U r x => map_mul (e.app U) r x)).symm

end Realization

/-! ## Ring sheaves -/

open Limits

open scoped Realization

end RingSh

/-! ## Isomorphisms -/

open scoped RingSh.Realization

namespace ModSh

variable {R : RingSh S} {M N : ModSh.{_, _, v} R}

abbrev Hom.asArrow (f : M.Hom N) : M ⟶ N := f

def Equiv.toIso (e : M.Equiv N) : M ≅ N where
  hom := e.toHom
  inv := e.symm.toHom
  hom_inv_id := Hom.ext (funext fun p => LinearMap.ext ((e p).symm_apply_apply))
  inv_hom_id := Hom.ext (funext fun p => LinearMap.ext ((e p).apply_symm_apply))

lemma isIso_iff_bijective (f : M.Hom N) :
    IsIso f.asArrow ↔ ∀ p, Function.Bijective (f p) := by
  constructor
  · intro _ p
    let g := Hom.stalk (inv f.asArrow) p
    have left : Function.LeftInverse g (f p) := fun x =>
      congrArg (fun h => Hom.stalk h p x) (IsIso.hom_inv_id f.asArrow)
    have right : Function.RightInverse g (f p) := fun x =>
      congrArg (fun h => Hom.stalk h p x) (IsIso.inv_hom_id f.asArrow)
    exact ⟨left.injective, right.surjective⟩
  · intro h
    exact (Equiv.ofBijective f h).toIso.isIso_hom

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_ToposInterop_ChartMaps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chart maps

If a geometric map is presented by a functor on charts, this
functor is continuous. Identify the induced direct image (by
evaluation on charts) and inverse image (mate).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace ToposInterop

variable {C₁ C₂ D₁ D₂ : Type*}
variable [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
variable {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁}
variable {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂}
variable (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂)
variable {F : C₁ ⥤ C₂} {G : D₁ ⥤ D₂}
variable (e : R₁ ⋙ F ≅ G ⋙ R₂)

def leftAdjointMap : F ⋙ L₂ ⟶ L₁ ⋙ G :=
  (mateEquiv a b).symm e.hom

lemma leftAdjointMap_adj {X : C₁} {Y : D₁} (f : L₁.obj X ⟶ Y) :
    (b.homEquiv (F.obj X) (G.obj Y)) ((leftAdjointMap a b e).app X ≫ G.map f) =
      F.map ((a.homEquiv X Y) f) ≫ e.hom.app Y := by
  rw [b.homEquiv_unit, a.homEquiv_unit, F.map_comp, R₂.map_comp,
    Category.assoc, show F.map (R₁.map f) ≫ e.hom.app Y =
      e.hom.app _ ≫ R₂.map (G.map f) from e.hom.naturality f,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (fun t => t ≫ R₂.map (G.map f)) (unit_mateEquiv_symm a b e.hom X).symm

variable [F.Full] [F.Faithful] [G.IsEquivalence]

instance instIsIsoFunctorLeftAdjointMap : IsIso (leftAdjointMap a b e) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have H (Y : D₁) : Function.Bijective
      (fun f : G.obj (L₁.obj X) ⟶ G.obj Y => (leftAdjointMap a b e).app X ≫ f) := by
    have hf : Function.Bijective (F.map : (X ⟶ R₁.obj Y) → _) :=
      ⟨F.map_injective,F.map_surjective⟩
    have hg : Function.Bijective (G.map : (L₁.obj X ⟶ Y) → _) :=
      ⟨G.map_injective,G.map_surjective⟩
    rw [← hg.of_comp_iff, ← (b.homEquiv (F.obj X) (G.obj Y)).bijective.of_comp_iff']
    simp only [Function.comp_def, leftAdjointMap_adj]
    exact (e.app Y).homToEquiv.bijective.comp (hf.comp (a.homEquiv X Y).bijective)
  rw [isIso_iff_coyoneda_map_bijective]
  intro Y
  let i := G.objObjPreimageIso Y
  rw [← i.homToEquiv.bijective.of_comp_iff]
  change Function.Bijective (fun f => (leftAdjointMap a b e).app X ≫ f ≫ i.hom)
  simp only [← Category.assoc]
  exact i.homToEquiv.bijective.comp (H _)

def leftAdjointComparison : F ⋙ L₂ ≅ L₁ ⋙ G :=
  asIso (leftAdjointMap a b e)

end ToposInterop

namespace Geom

open scoped ToposInterop
open Opposite

universe u v w

variable {S : Site.{u}} {T : Site.{v}}

namespace Models

variable {f : Geom S T} {F : T.Obj ⥤ S.Obj}
variable (m : Models f F)
variable {A : S.pt → Type*} {a : Sheets A}

def eval (U : T.Obj) (s : (f.pushSheets a).Sec U) : a.Sec (F.obj U) :=
  (f.fromPushSec s).comp (m.sec U)

lemma bijective_eval (U : T.Obj) : Function.Bijective (m.eval (a := a) U) := by
  constructor
  · intro s t e
    rw [← f.pushSec_fromPushSec s, ← f.pushSec_fromPushSec t]
    congr 1
    ext p x
    obtain ⟨x,rfl⟩ := (m.bijective U p).surjective x
    exact congrArg (fun v : a.Sec (F.obj U) => v p x) e
  · intro s
    let e p := Equiv.ofBijective _ (m.bijective U p)
    let t : (f.over U).Hom (S.chart (F.obj U)) :=
      ⟨fun p => (e p).symm,
       fun _ _ h => (m.sec U).map.reflect (fun p => (m.bijective U p).injective)
         (h.congr fun p _ => ((e p).apply_symm_apply _).symm)⟩
    refine ⟨f.pushSec (s.comp t), ?_⟩
    ext p x
    exact congrArg (s p) ((e p).symm_apply_apply x)

end Models
end Geom
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_RingSh_DirectImage
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing ringed geometric morphisms and direct/inverse images

For `f : Geom X Y` with `φ : RingSh.Map f S R` (a morphism of ringed
(pointed) topoi) we have an adjunction between modules.
The `RingSh.Map` datum is equivalently the usual morphism into the
direct image ring.

If `f` is presented by a functor on chart categories (`Geom.Models`),
we have a corresponding morphism of Mathlib sheaves of rings
(`RingSh.Realization.Compatible`, `mapHom`; bijective correspondence
in a stable universe range). We identify pushforward and pullback of
modules with Mathlib's, compatibly with adjunction (`pushIso`, `pullIso`).
In particular:

* For a `ModSh.Map`, we have `pushArrow` the corresponding Mathlib
  module morphism to the pushforward; it is defined by the formula
  on sections one expects from the given stalk maps.
  This correspondence is bijective.
* We also have `pullArrow`, the adjoint Mathlib morphism.
* `IsPush` iff `pushArrow` an iso; `IsBC` iff `pullArrow` an iso.

The comparison results have natural stable universe constraints; when
working across several site/coefficients universes, the precise levels
may need to be given explicitly. `pullIso` etc take a right-adjointness
instance as required by the statement (Mathlib's pullback construction);
this is available by `Compatible.isRightAdjoint`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite
open scoped RingSh.Realization

universe x y z a b v w

variable {X : Site.{x}} {Y : Site.{y}} {f : Geom X Y}
variable {R : RingSh.{x, a} X} {S : RingSh.{y, b} Y}

namespace RingSh.Map

variable (φ : RingSh.Map f S R)

def pullPushHom (N : ModSh S) (M : ModSh R) :
    (φ.pullMod N).Hom M ≃ N.Hom (φ.pushMod M) :=
  ((φ.isBC_unitMod N).homEquiv M).trans ((φ.isPush_counitMod M).homEquiv N).symm

variable {N N' : ModSh S} {M M' : ModSh R}

lemma counitMod_pullPushHom (u : (φ.pullMod N).Hom M) (p : X.pt) (z : N (f p)) :
    φ.counitMod M p (φ.pullPushHom N M u (f p) z) = u p (φ.unitMod N p z) :=
  ((φ.unitMod N).postcomp u).counitMod_transpose p z

lemma pullPushHom_symm_unitMod (u : N.Hom (φ.pushMod M)) (p : X.pt) (z : N (f p)) :
    (φ.pullPushHom N M).symm u p (φ.unitMod N p z) = φ.counitMod M p (u (f p) z) :=
  ((φ.counitMod M).precomp u).fromPull_unitMod p z

lemma pullPushHom_comp_right (u : (φ.pullMod N).Hom M) (v : M.Hom M') :
    φ.pullPushHom N M' (v.comp u) = (φ.pushHom v).comp (φ.pullPushHom N M u) :=
  (φ.isPush_counitMod M').ext_hom (by simp [counitMod_pullPushHom, counitMod_pushHom])

lemma pullPushHom_symm_comp (u : N'.Hom N) (v : N.Hom (φ.pushMod M)) :
    (φ.pullPushHom N' M).symm (v.comp u) = ((φ.pullPushHom N M).symm v).comp (φ.pullHom u) :=
  (φ.isBC_unitMod N').ext_hom (by simp [pullPushHom_symm_unitMod, pullHom_unitMod])

/-- The adjunction for a morphism of ringed (pointed) toposes. -/
def modAdjunction :
    (φ.pullFunctor : ModSh.{y, b, max x y a v} S ⥤ _) ⊣ φ.pushFunctor :=
  Adjunction.mkOfHomEquiv {
    homEquiv := φ.pullPushHom
    homEquiv_naturality_left_symm := φ.pullPushHom_symm_comp
    homEquiv_naturality_right := φ.pullPushHom_comp_right }

lemma modAdjunction_homEquiv (N : ModSh.{y, b, max x y a v} S) (M : ModSh R) :
    (modAdjunction.{x, y, a, b, v} φ).homEquiv N M = φ.pullPushHom N M :=
  by rw [modAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

lemma pullPushHom_fromPull (u : ModSh.Map φ N M) :
    φ.pullPushHom N M u.fromPull = u.transpose :=
  (φ.isPush_counitMod M).ext_hom
    (by simp [counitMod_pullPushHom, u.fromPull_unitMod, u.counitMod_transpose])

end RingSh.Map

variable {J : GrothendieckTopology X.Obj} {K : GrothendieckTopology Y.Obj}
variable {R' : Sheaf J RingCat.{z}} {S' : Sheaf K RingCat.{z}}
variable {F : Y.Obj ⥤ X.Obj} [F.IsContinuous K J]

namespace RingSh.Realization

variable (e : Realization R R') (d : Realization S S') (m : f.Models F)
variable (φ : RingSh.Map f S R)

variable (φ' : S' ⟶ (F.sheafPushforwardContinuous RingCat K J).obj R')

/-! ## Pushforward and pullback of modules -/

variable {e d m φ φ'}

namespace Compatible

variable (h : Compatible e d m φ φ')
variable {N : ModSh.{y, b, max x y w} S} {M : ModSh.{x, a, max x y w} R}

def pushArrow (u : ModSh.Map φ N M) :
    d.modFunctor.obj N ⟶ (SheafOfModules.pushforward φ').obj (e.modFunctor.obj M) :=
  homMk (fun U => (u.sec (m.sec U)).toAddMonoidHom)
    (by
      intro U V i s
      change N.Sec U at s
      change u.sec _ (s.res i) = (u.sec _ s).res (F.map i)
      ext
      simp only [Sheets.Hom.res_app, ModSh.Map.sec_apply, m.natural])
    (by
      intro U r s
      change N.Sec U at s
      change u.sec (m.sec U) (d.app U r • s) =
        e.app _ (φ'.hom.app (op U) r) • u.sec (m.sec U) s
      rw [LinearMap.map_smulₛₗ, h U r])

def pushIsoApp (M : ModSh.{x, a, max x y w} R) :
    d.modFunctor.obj (φ.pushMod M) ≅
      (SheafOfModules.pushforward φ').obj (e.modFunctor.obj M) :=
  let v := pushArrow.{x, y, z, a, b, w} h (φ.counitMod M)
  have : IsIso v := (isIso_iff_bijective v).mpr (fun U => m.bijective_eval (a := M.sheets) U)
  asIso v

/-- Pushforward comparison. -/
def pushIso :
    (φ.pushFunctor : ModSh.{x, a, max x y w} R ⥤ _) ⋙ d.modFunctor ≅
      e.modFunctor ⋙ SheafOfModules.pushforward φ' :=
  NatIso.ofComponents (pushIsoApp.{x, y, z, a, b, w} h) (by
    intro M M' v
    ext U s
    exact Sheets.Hom.ext <| funext fun p => funext fun i =>
      φ.counitMod_pushHom v p ((show (φ.pushMod M).Sec U.unop from s)
        (f p) (m.sec _ p i)))

lemma pushArrow_eq (u : ModSh.Map φ N M) :
    pushArrow.{x, y, z, a, b, w} h u =
      d.modFunctor.map u.transpose ≫ (pushIsoApp.{x, y, z, a, b, w} h M).hom := by
  ext U s
  exact Sheets.Hom.ext <| funext fun p => funext fun i =>
    (u.counitMod_transpose p ((show N.Sec U.unop from s) (f p) (m.sec _ p i))).symm

variable [(SheafOfModules.pushforward.{max x y a w} φ').IsRightAdjoint]
variable {N : ModSh.{y, b, max x y a w} S} {M : ModSh.{x, a, max x y a w} R}

/-- Pullback comparison (the mate of pushforward comparison). -/
def pullIso :
    (d.modFunctor : ModSh.{y, b, max x y a w} S ⥤ _) ⋙ SheafOfModules.pullback φ' ≅
      φ.pullFunctor ⋙ e.modFunctor :=
  have : (e.modFunctor : ModSh.{x, a, max x y a w} R ⥤ _).IsEquivalence :=
    (modEquivalence.{x, max y a w} e).isEquivalence_functor
  ToposInterop.leftAdjointComparison (Map.modAdjunction.{x, y, a, b, w} φ)
    (SheafOfModules.pullbackPushforwardAdjunction φ')
    (pushIso.{x, y, z, a, b, max a w} h)

def pullArrow (u : ModSh.Map φ N M) :
    (SheafOfModules.pullback φ').obj (d.modFunctor.obj N) ⟶ e.modFunctor.obj M :=
  ((SheafOfModules.pullbackPushforwardAdjunction φ').homEquiv _ _).symm
    (pushArrow.{x, y, z, a, b, max a w} h u)

def pullIsoApp (N : ModSh.{y, b, max x y a w} S) :
    (SheafOfModules.pullback φ').obj (d.modFunctor.obj N) ≅ e.modFunctor.obj (φ.pullMod N) :=
  (pullIso.{x, y, z, a, b, w} h).app N

lemma pullArrow_eq (u : ModSh.Map φ N M) :
    pullArrow.{x, y, z, a, b, w} h u =
      (pullIsoApp.{x, y, z, a, b, w} h N).hom ≫ e.modFunctor.map u.fromPull := by
  apply ((SheafOfModules.pullbackPushforwardAdjunction φ').homEquiv _ _).injective
  rw [pullArrow, _root_.Equiv.apply_symm_apply]
  have eq := ToposInterop.leftAdjointMap_adj (Map.modAdjunction.{x, y, a, b, w} φ)
    (SheafOfModules.pullbackPushforwardAdjunction φ')
    (pushIso.{x, y, z, a, b, max a w} h)
    (X := N) (Y := M) u.fromPull
  have eh : ((Map.modAdjunction.{x, y, a, b, w} φ).homEquiv N M) u.fromPull = u.transpose := by
    rw [Map.modAdjunction_homEquiv.{x, y, a, b, w}]
    exact φ.pullPushHom_fromPull u
  rw [eh] at eq
  rw [pushArrow_eq.{x, y, z, a, b, max a w}]
  exact eq.symm

lemma isIso_pullArrow (u : ModSh.Map φ N M) :
    IsIso (pullArrow.{x, y, z, a, b, w} h u) ↔ u.IsBC := by
  rw [pullArrow_eq.{x, y, z, a, b, w}, isIso_comp_left_iff, isIso_iff_of_reflects_iso,
      u.isBC_iff_bijective_fromPull]
  exact ModSh.isIso_iff_bijective _

end Compatible

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Sheets_Stalks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Limits TopologicalSpace Opposite
open scoped ToposInterop RingSh.Realization

variable {X : TopCat.{0}}

namespace AbSh

variable (A : AbSh.{0, 0} (TopSite X))

variable {A} {B : AbSh.{0, 0} (TopSite X)}

lemma topStalk_map (f : A.Hom B) (x : X) (s : A.topPresheaf.stalk x) :
    B.topStalk x ((TopCat.Presheaf.stalkFunctor _ x).map
      (f.onPresheaf) s) = f.app x (A.topStalk x s) :=
  A.topRealization.stalk_map B.topRealization (f.onPresheaf)
    x (f.app x) (fun _ _ _ => rfl) s

end AbSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_RingSh_SchemeModules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

variable {X Y Z : Scheme.{0}}
local instance instIsRightAdjointSheafOfModulesOpensCarrierCarrierCommRingCatRingCatSheafPushforwardToRingCatSheafHom_solutions (f : X ⟶ Y) : (SheafOfModules.pushforward.{0} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint


namespace AlgebraicGeometry.Scheme

variable (X)

def modUnitIso :
    X.modFunctor.obj X.𝒪.self ≅ .unit X.ringCatSheaf :=
  X.ringRealization.unitIso

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable (X) (M : ModSh.{0, 0, 0} X.𝒪)

variable {M} {N : ModSh.{0, 0, 0} X.𝒪}

lemma modStalk_map (f : M.Hom N) (x : X) s :
    X.modStalk N x ((TopCat.Presheaf.stalkFunctor _ x).map
      (X.modFunctor.map f).mapPresheaf s) = f x (X.modStalk M x s) :=
  AbSh.topStalk_map f.toAbSh x s

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.ModSh.Map

open Scheme.Modules

variable {f : X ⟶ Y} {g : Y ⟶ Z}
  {M M' : ModSh.{0, 0, 0} X.𝒪} {N N' : ModSh.{0, 0, 0} Y.𝒪} {P : ModSh.{0, 0, 0} Z.𝒪}
  (u : Map f.map𝒪 N M) (v : Map g.map𝒪 P N)

def schemePushArrow :
    Y.modFunctor.obj N ⟶ (pushforward f).obj (X.modFunctor.obj M) :=
  f.map𝒪_compatible.pushArrow u

def schemePullArrow :
    (pullback f).obj (Y.modFunctor.obj N) ⟶ X.modFunctor.obj M :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm u.schemePushArrow

lemma homEquiv_schemePullArrow :
    (pullbackPushforwardAdjunction f).homEquiv _ _ u.schemePullArrow = u.schemePushArrow :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply _

lemma isIso_schemePullArrow : IsIso u.schemePullArrow ↔ u.IsBC :=
  f.map𝒪_compatible.isIso_pullArrow u

end OAI.NumberTheory.Transcendence.ModSh.Map
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_LogFam_DifferentialSheaf
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Identification of our Kähler differential sheaf

After the established equivalence `Scheme.modEquivalence`, a Mathlib
presheaf derivation universal for maps to sheaves. (Not asserting
universality for presheaves.) Thus actual relative Kähler differentials.
-/

section
noncomputable section

namespace AlgebraicGeometry.Scheme

open OAI.NumberTheory.Transcendence CategoryTheory
open scoped RingSh.Realization

variable {X S : Scheme.{0}} (f : X ⟶ S)

variable {f} {M N : ModSh.{0,0,0} X.𝒪} {P : PrelogSh X.𝒪} {Q : PrelogSh S.𝒪}
  {φ : Q.Map P f.map𝒪}

abbrev dApp (δ : ODer φ N) (U : X.Opens) (a : Γ(X,U)) : N.Sec U :=
  δ.dx.comp (X.secEquiv U a)

def toRel (δ : ODer φ N) : RelDerivation f (X.modFunctor.obj N) where
  d {U} := AddMonoidHom.mk' (dApp δ U.unop) (by
    intro a b
    unfold dApp
    refine (congrArg δ.dx.comp (map_add (X.secEquiv U.unop) a b)).trans ?_
    exact Sheets.Hom.ext (funext fun p => funext fun _ => (δ.spec p).add _ _))
  d_mul {U} a b := by
    change dApp δ U.unop (a*b) =
      (X.secEquiv U.unop a) • (dApp δ U.unop b) + (X.secEquiv U.unop b) • (dApp δ U.unop a)
    unfold dApp
    refine (congrArg δ.dx.comp (map_mul (X.secEquiv U.unop) a b)).trans ?_
    exact Sheets.Hom.ext (funext fun p => funext fun _ => (δ.spec p).mul _ _)
  d_map i x := congrArg δ.dx.comp (X.secEquiv_res i.unop x)
  d_app {V} a := by
    change δ.dx.comp (X.secEquiv (f ⁻¹ᵁ V.unop) (f.app V.unop a)) = 0
    rw [f.secEquiv_app]
    exact Sheets.Hom.ext (funext fun p => funext fun _ => (δ.spec p).const ⟨_,rfl⟩)

open Opposite

def onApp (d : RelDerivation f (X.modFunctor.obj N)) (U : X.Opens) :
    Γ(X,U) →+ N.Sec U :=
  d.d (X := op U)

@[no_expose] def relativeDx (φ : Q.Map P f.map𝒪) :
    RelDerivation f (X.modFunctor.obj (DiffSh.rel φ).omega) :=
  toRel (DiffSh.rel φ).derivation.ordinary

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_ModSh_TensorOperations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_scalar _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Identification of algebraic operations

On modules on a concrete site:

* Bilinear operations, multilinear operations (finite arity)
  and alternating operations are equivalently such operations
  on sections on charts.
* The tensor product represents bilinear operations on sections;
  the exterior power represents alternating operations on sections.
  So these are the ordinary tensor product and exterior power of
  module sheaves (`ModSh.tensorUniversal`, `ModSh.exteriorUniversal`).
* The tensor product is canonically the sheafification of Mathlib's
  tensor product of presheaves (`RingSh.Realization.tensorComparison`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

universe u v

variable {X : Site.{u}}

namespace ModSh

variable {R : RingSh X}

/-- Bilinear operations on sections. -/
@[ext]
structure SecPairing (M : ModSh R) (N : ModSh R) (P : ModSh R) where
  app (U : X.Obj) : M.Sec U →ₗ[R.Sec U] N.Sec U →ₗ[R.Sec U] P.Sec U
  naturality {U V : X.Obj} (i : V ⟶ U) s t :
    app V (s.res i) (t.res i) = (app U s t).res i

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}

def Pairing.toSecPairing (f : M.Pairing N P) : M.SecPairing N P :=
  ⟨f.sec, fun _ _ _ => rfl⟩

lemma Pairing.bijective_toSecPairing :
    Function.Bijective (toSecPairing : M.Pairing N P → _) := by
  constructor
  · intro f g h
    ext p x y
    obtain ⟨U, i, s, t, rfl, rfl⟩ := M.sheets.exists_sec₂ N.sheets x y
    exact congrArg (fun a => a.app U s t p i) h
  · intro f
    obtain ⟨g, hg, eq⟩ := Sheets.exists_op (fun U s t => f.app U s t) (fun _ _ => f.naturality)
    refine ⟨⟨fun p => LinearMap.mk₂ (R p) (g p) ?_ ?_ ?_ ?_, hg⟩, ?_⟩
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := M.sheets.exists_sec₃ M.sheets N.sheets x y z
      change g p ((s + t) p i) _ = _
      rw [eq, eq, eq, map_add]
      rfl
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ M.sheets N.sheets x y z
      change g p ((s • t) p i) _ = _
      rw [eq, eq, map_smul]
      rfl
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := M.sheets.exists_sec₃ N.sheets N.sheets x y z
      change g p _ ((t + u) p i) = _
      rw [eq, eq, eq, map_add]
      rfl
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ M.sheets N.sheets x y z
      change g p _ ((s • u) p i) = _
      rw [eq, eq, map_smul]
      rfl
    · ext; exact eq ..

variable (M N P)

/-- Tensor product represents bilinear operations on sections. -/
def tensorUniversal : (M.tensor N).Hom P ≃ M.SecPairing N P :=
  _root_.Equiv.trans ⟨Hom.curry, Pairing.lift, Hom.lift_curry, Pairing.curry_lift⟩
    (_root_.Equiv.ofBijective _ Pairing.bijective_toSecPairing)

variable {M N P}

variable {ι : Type*}

/-- Multilinear operations on sections. -/
@[ext]
structure SecMulti (M : ι → ModSh R) (N : ModSh R) where
  app (U : X.Obj) : MultilinearMap (R.Sec U) (fun i => (M i).Sec U) (N.Sec U)
  naturality {U V : X.Obj} (i : V ⟶ U) (s : ∀ j, (M j).Sec U) :
    app V (fun j => (s j).res i) = (app U s).res i

/-- Alternating operations on sections. -/
@[ext]
structure SecAlt (M : ModSh R) (N : ModSh R) (ι : Type*) where
  app (U : X.Obj) : M.Sec U [⋀^ι]→ₗ[R.Sec U] N.Sec U
  naturality {U V : X.Obj} (i : V ⟶ U) (s : ι → M.Sec U) :
    app V (fun j => (s j).res i) = (app U s).res i

variable [Finite ι]

def Alt.toSecAlt (f : Alt M N ι) : SecAlt M N ι :=
  ⟨f.sec, fun _ _ => rfl⟩

section

variable {M : ι → ModSh R}

def Multi.toSecMulti (f : Multi M N) : SecMulti M N :=
  ⟨f.sec, fun _ _ => rfl⟩

lemma exists_sec_pi {p : X.pt} (x : ∀ j, M j p) :
    ∃ (U : X.Obj) (i : X.ptOver U p) (s : ∀ j, (M j).Sec U), (fun j => s j p i) = x := by
  obtain ⟨U, i, s, rfl⟩ := (pi M).sheets.exists_sec x
  exact ⟨U, i, piSec M U s, rfl⟩

omit [Finite ι] in
lemma eval_update [DecidableEq ι] {U : X.Obj} (p : X.pt) (i : X.ptOver U p)
    (s : ∀ j, (M j).Sec U) (j : ι) (t : (M j).Sec U) :
    Function.update (fun k => s k p i) j (t p i) =
      (fun k => Function.update s j t k p i) :=
  (funext (Function.apply_update (fun j (s : (M j).Sec U) => s p i) s j t)).symm

lemma Multi.bijective_toSecMulti :
    Function.Bijective (toSecMulti : Multi M N → _) := by
  constructor
  · intro f g h
    ext p x
    obtain ⟨U, i, s, rfl⟩ := exists_sec_pi x
    exact congrArg (fun a => a.app U s p i) h
  · intro f
    let g (p : X.pt) : (∀ j, M j p) → N p := Sheets.secLift (a := (pi M).sheets)
      (fun U i s => f.app U (piSec M U s) p i)
      (fun U V a i s => congrArg (fun t : N.Sec V => t p i) (f.naturality a (piSec M U s)))
    have e (U : X.Obj) (s : (pi M).Sec U) p i :
        g p (s p i) = f.app U (piSec M U s) p i := Sheets.secLift_app _ _ i s
    have e' (U : X.Obj) (s : ∀ j, (M j).Sec U) p i :
        g p (fun j => s j p i) = f.app U s p i :=
      e U ((piSec M U).symm s) p i
    have hg : (pi M).sheets.Map N.sheets g :=
      fun U s hs =>
        let t := (pi M).sheets.mkSec s hs
        (f.app U (piSec M U t)).good.congr fun p i => (e U t p i).symm
    let g' (p : X.pt) : MultilinearMap (R p) (fun j => M j p) (N p) := {
      toFun := g p
      map_update_add' x j y z := by
        obtain ⟨U, i, s, t, v, rfl, rfl, rfl⟩ := (pi M).sheets.exists_sec₃
          (M j).sheets (M j).sheets x y z
        have he : s p i = fun k => piSec M U s k p i := rfl
        change g p (Function.update _ j ((t+v) p i)) = _
        rw [he, eval_update, eval_update, eval_update, e', e', e', MultilinearMap.map_update_add]
        rfl
      map_update_smul' x j y z := by
        obtain ⟨U, i, s, t, v, rfl, rfl, rfl⟩ := (pi M).sheets.exists_sec₃ R.sheets (M j).sheets x y z
        have he : s p i = fun k => piSec M U s k p i := rfl
        change g p (Function.update _ j ((t • v) p i)) = _
        rw [he, eval_update, eval_update, e', e', MultilinearMap.map_update_smul]
        rfl }
    exact ⟨⟨g', hg⟩, by ext; exact e' ..⟩

end

lemma Alt.bijective_toSecAlt :
    Function.Bijective (toSecAlt : Alt M N ι → _) := by
  classical
  constructor
  · intro f g h
    ext p x
    obtain ⟨U, i, s, rfl⟩ := exists_sec_pi (M := fun _ => M) x
    exact congrArg (fun a => a.app U s p i) h
  · intro f
    obtain ⟨g, hg⟩ := (Multi.bijective_toSecMulti (M := fun _ : ι => M) (N := N)).surjective
      ⟨fun U => (f.app U).toMultilinearMap, f.naturality⟩
    have e (U : X.Obj) (s : ι → M.Sec U) p i :
        g p (fun j => s j p i) = f.app U s p i :=
      congrArg (fun a => a.app U s p i) hg
    let g' (p : X.pt) : M p [⋀^ι]→ₗ[R p] N p := {
      toMultilinearMap := g p
      map_eq_zero_of_eq' x j k h ne := by
        obtain ⟨U, i, s, rfl⟩ := exists_sec_pi (M := fun _ => M) x
        let t := Function.update s j (s k)
        have ht : (fun a => t a p i) = (fun a => s a p i) := by
          funext a
          dsimp only [t]
          by_cases a = j
          · subst a; rw [Function.update_self]; exact h.symm
          · rw [Function.update_of_ne ‹_›]
        change g p _ = _
        rw [← ht, e, AlternatingMap.map_eq_zero_of_eq _ t (by simp [t, ne.symm]) ne]
        rfl }
    exact ⟨⟨g', g.good⟩, by ext; exact e ..⟩

variable (M N)

/-- Exterior power represents alternating operations on sections. -/
def exteriorUniversal (n : ℕ) : (M.exterior n).Hom N ≃ SecAlt M N (Fin n) :=
  _root_.Equiv.trans ⟨(M.wedgeSh n).postcomp, Alt.lift, Alt.lift_postcomp, Alt.postcomp_lift⟩
    (_root_.Equiv.ofBijective _ Alt.bijective_toSecAlt)

end ModSh

namespace RingSh.Realization

open Opposite MonoidalCategory

/-! ## Tensor comparison -/

section MathlibTensor

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
variable (M N : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat))

def presheafTMul (U : Cᵒᵖ) :
    M.obj U →ₗ[(R ⋙ forget₂ _ RingCat).obj U]
    N.obj U →ₗ[(R ⋙ forget₂ _ RingCat).obj U] (M ⊗ N).obj U :=
  TensorProduct.mk _ _ _

lemma presheafTMul_naturality {U V : Cᵒᵖ} (i : U ⟶ V) (m : M.obj U) (n : N.obj U) :
    (M ⊗ N).restrictₛₗ i (presheafTMul M N U m n) =
      presheafTMul M N V (M.restrictₛₗ i m) (N.restrictₛₗ i n) :=
  PresheafOfModules.Monoidal.tensorObj_map_tmul i m n

variable {M N} {M' N' P : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)}

lemma presheafTMul_ext {f g : M ⊗ N ⟶ P}
    (h : ∀ U m n, f.app U (presheafTMul M N U m n) = g.app U (presheafTMul M N U m n)) :
    f = g :=
  PresheafOfModules.hom_ext fun U => ModuleCat.MonoidalCategory.tensor_ext (h U)

lemma exists_tensor_app
    (φ : ∀ U, M.obj U →ₗ[(R ⋙ forget₂ _ RingCat).obj U]
      N.obj U →ₗ[(R ⋙ forget₂ _ RingCat).obj U] P.obj U)
    (h : ∀ ⦃U V⦄ (i : U ⟶ V) m n,
      φ V (M.restrictₛₗ i m) (N.restrictₛₗ i n) = P.restrictₛₗ i (φ U m n)) :
    ∃ f : M ⊗ N ⟶ P, ∀ U m n, f.app U (presheafTMul M N U m n) = φ U m n := by
  let g (U) : (M ⊗ N).obj U ⟶ P.obj U := ModuleCat.ofHom (TensorProduct.lift (φ U))
  have e U m n : g U (presheafTMul M N U m n) = φ U m n := TensorProduct.lift.tmul m n
  refine ⟨{ app := g, naturality := ?_ }, e⟩
  intro U V i
  refine ModuleCat.MonoidalCategory.tensor_ext (fun m n => ?_)
  change g V ((M ⊗ N).restrictₛₗ i (presheafTMul M N U m n)) =
    P.restrictₛₗ i (g U (presheafTMul M N U m n))
  rw [presheafTMul_naturality, e, e, h]

end MathlibTensor

variable {J : GrothendieckTopology X.Obj}
variable {R : RingSh.{u, v} X} {R' : Sheaf J CommRingCat.{max u v}}

abbrev asRingSheaf (R' : Sheaf J CommRingCat.{max u v}) : Sheaf J RingCat :=
  (sheafCompose _ (forget₂ _ RingCat)).obj R'

variable (e : Realization R (asRingSheaf R')) (M N : ModSh.{u, v, max u v} R)

abbrev presheafModFunctor :
    ModSh.{u, v, max u v} R ⥤ PresheafOfModules (R'.obj ⋙ forget₂ _ RingCat) :=
  e.modFunctor ⋙ SheafOfModules.forget _

abbrev presheafTensor := e.presheafModFunctor.obj M ⊗ e.presheafModFunctor.obj N

def secTMul (U : X.Obj) :
    M.Sec U → N.Sec U → (e.presheafTensor M N).obj (op U) :=
  fun s t => presheafTMul _ _ (op U) s t

variable {M N} {P : ModSh.{u, v, max u v} R}

def secPairing (f : e.presheafTensor M N ⟶ e.presheafModFunctor.obj P) :
    M.SecPairing N P where
  app U := by
    let g := LinearMap.compr₂
      (presheafTMul (e.presheafModFunctor.obj M) (e.presheafModFunctor.obj N) (op U))
      (f.app (op U)).hom
    exact LinearMap.mk₂ _ (fun x y => g x y)
      (fun x y z => g.map_add₂ x y z)
      (fun r x y => by
        obtain ⟨r, rfl⟩ := (e.app U).surjective r
        exact g.map_smul₂ r x y)
      (fun x y z => (g x).map_add y z)
      (fun r x y => by
        obtain ⟨r, rfl⟩ := (e.app U).surjective r
        exact (g x).map_smul r y)
  naturality {U V} i s t := by
    have eq := PresheafOfModules.naturality_apply f i.op (e.secTMul M N U s t)
    exact (congrArg (f.app (op V))
      (presheafTMul_naturality (e.presheafModFunctor.obj M) (e.presheafModFunctor.obj N) i.op s t).symm).trans eq

lemma bijective_secPairing :
    Function.Bijective (e.secPairing (M := M) (N := N) (P := P)) := by
  constructor
  · intro f g h
    exact presheafTMul_ext fun U m n => congrArg (fun a => a.app U.unop m n) h
  · intro g
    obtain ⟨f, h⟩ := exists_tensor_app
      (M := e.presheafModFunctor.obj M)
      (N := e.presheafModFunctor.obj N)
      (P := e.presheafModFunctor.obj P)
      (fun U => LinearMap.mk₂ _ (fun m n => g.app U.unop m n)
        (fun x y z => (g.app U.unop).map_add₂ x y z)
        (fun r x y => (g.app U.unop).map_smul₂ (e.app _ r) x y)
        (fun x y z => (g.app U.unop x).map_add y z)
        (fun r x y => (g.app U.unop x).map_smul (e.app _ r) y))
      (fun _ _ i m n => g.naturality i.unop m n)
    exact ⟨f, ModSh.SecPairing.ext (funext fun U =>
      LinearMap.ext fun s => LinearMap.ext fun t => h (op U) s t)⟩

variable (M N)

def tensorArrow : e.presheafTensor M N ⟶ e.presheafModFunctor.obj (M.tensor N) :=
  (e.bijective_secPairing.surjective (M.tmul N).toSecPairing).choose

lemma tensorArrow_tmul (U : X.Obj) (s : M.Sec U) (t : N.Sec U) :
    (e.tensorArrow M N).app (op U) (e.secTMul M N U s t) =
      ((M.tmul N).sec U s t : (M.tensor N).Sec U) :=
  congrArg (fun a => a.app U s t)
    (e.bijective_secPairing.surjective (M.tmul N).toSecPairing).choose_spec

lemma bijective_comp_tensorArrow :
    Function.Bijective (fun f : (M.tensor N).Hom P =>
      e.tensorArrow M N ≫ e.presheafModFunctor.map f) := by
  have h (f : (M.tensor N).Hom P) :
      e.secPairing (e.tensorArrow M N ≫ e.presheafModFunctor.map f) =
      M.tensorUniversal N P f := by
    refine ModSh.SecPairing.ext (funext fun U =>
      LinearMap.ext fun s => LinearMap.ext fun t => ?_)
    exact congrArg (f.sec U) (e.tensorArrow_tmul M N U s t)
  rw [← Function.Bijective.of_comp_iff' e.bijective_secPairing]
  change Function.Bijective (fun f : (M.tensor N).Hom P =>
    e.secPairing (e.tensorArrow M N ≫ e.presheafModFunctor.map f))
  simp_rw [h]
  exact (M.tensorUniversal N P).bijective

variable {M N} {M' N' : ModSh.{u, v, max u v} R}

variable (M N)

lemma isIso_adj_equivalence {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : E ⥤ D) [F.IsEquivalence] {L : C ⥤ D} {G : D ⥤ C} (a : L ⊣ G)
    {c : C} {m : E} (f : c ⟶ G.obj (F.obj m))
    (h : ∀ n, Function.Bijective (fun g : m ⟶ n => f ≫ G.map (F.map g))) :
    IsIso ((a.homEquiv _ _).symm f) := by
  let x := (a.homEquiv _ _).symm f
  have he (n : E) : Function.Bijective (fun g : F.obj m ⟶ F.obj n => x ≫ g) := by
    apply (Function.Bijective.of_comp_iff _ (show Function.Bijective
      (F.map : (m ⟶ n) → _) from ⟨F.map_injective, F.map_surjective⟩)).mp
    apply ((a.homEquiv c (F.obj n)).bijective.of_comp_iff' _).mp
    simpa only [Function.comp_def, x, a.homEquiv_naturality_right,
      _root_.Equiv.apply_symm_apply] using h n
  obtain ⟨n, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage F (L.obj c)
  obtain ⟨g, hg⟩ := (he n).surjective j.inv
  dsimp only at hg
  change IsIso x
  have hx : x ≫ g ≫ j.hom = 𝟙 _ := by rw [← Category.assoc, hg];simp
  exact ⟨g ≫ j.hom, hx, (he m).injective (by simp [← Category.assoc, hg])⟩

section

open scoped ToposInterop

def modSheafify (R' : Sheaf J CommRingCat.{max u v}) :
    PresheafOfModules.{max u v} (R'.obj ⋙ forget₂ _ RingCat) ⥤
      SheafOfModules (asRingSheaf R') :=
  PresheafOfModules.sheafification (R₀ := (asRingSheaf R').obj) (𝟙 (asRingSheaf R').obj)

def sheafifyAdj (S : Sheaf J RingCat.{max u v}) :
    PresheafOfModules.sheafification.{max u v} (𝟙 S.obj) ⊣ SheafOfModules.forget S :=
  PresheafOfModules.sheafificationAdjunction.{max u v} (𝟙 S.obj)

def modSheafifyAdj (R' : Sheaf J CommRingCat.{max u v}) :
    modSheafify R' ⊣ (SheafOfModules.forget (asRingSheaf R') :
      _ ⥤ PresheafOfModules.{max u v} (R'.obj ⋙ forget₂ _ RingCat)) :=
  sheafifyAdj _

end

variable {L : PresheafOfModules.{max u v} (R'.obj ⋙ forget₂ _ RingCat) ⥤
    SheafOfModules (asRingSheaf R')}
  (a : L ⊣ SheafOfModules.forget (asRingSheaf R'))

def tensorCompare :
    L.obj (e.presheafTensor M N) ⟶
    e.modFunctor.obj (M.tensor N) :=
  (a.homEquiv _ _).symm (e.tensorArrow M N)

instance instIsIsoSheafOfModulesObjAsRingSheafTensorCompare : IsIso (e.tensorCompare M N a) :=
  isIso_adj_equivalence e.modFunctor a (m := M.tensor N) (e.tensorArrow M N)
    (fun _ => e.bijective_comp_tensorArrow M N)

/-- Comparison with the sheafification of the Mathlib presheaf tensor product.
Use e.g. `modSheafifyAdj` as adjunction, the one in Mathlib for identity change
of rings. `tensorCompare_adj` and `tensorArrow_tmul` say that pure tensors on the
presheaf side go to pure tensors on the concrete side.
-/
def tensorComparison :
    L.obj (e.presheafTensor M N) ≅
    e.modFunctor.obj (M.tensor N) :=
  asIso (e.tensorCompare M N a)

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_RingSh_Restriction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison for restriction to opens

For a ring sheaf comparison `e : Realization R R'` on a topological
space and an open subset `U`, `e.overEquivalence U` compares concrete
modules on the subspace with Mathlib sheaves of modules on the slice
site. Compatible with restriction and unit object.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Opposite

universe v w

variable {X : Type} [TopologicalSpace X]

namespace TopSite

/-- Image along the open inclusion. -/
abbrev includeOpens (U : Opens X) : Opens (↥U) ⥤ Opens X :=
  (Opens.isOpenEmbedding (X := TopCat.of X) U).isOpenMap.functor

variable (U : Opens X) (V : Opens U)

lemma includeOpens_le : (includeOpens U).obj V ≤ U := by
  rintro _ ⟨x, -, rfl⟩
  exact x.property

lemma mem_includeOpens (x : U) : (x : X) ∈ (includeOpens U).obj V ↔ x ∈ V :=
  Subtype.val_injective.mem_set_image

lemma mem_of_includeOpens {x : X} (hx : x ∈ (includeOpens U).obj V) :
    (⟨x, includeOpens_le U V hx⟩ : U) ∈ V :=
  (mem_includeOpens _ _ _).mp hx

end TopSite

open TopSite

namespace Sheets

variable {A : X → Type*}

/-- Sections of a restriction. -/
def secInclude (a : TopSheets A) (U : Opens X) (V : Opens U) :
    a.Sec ((includeOpens U).obj V) ≃ (a.onSet U).Sec V where
  toFun s :=
    (s.pullOpen (TopSite.val U)).res (homOfLE (fun x => (mem_includeOpens _ _ x).mpr))
  invFun t := mkSec _ (fun x hx =>
    t ⟨x, includeOpens_le U V hx.down⟩ ⟨mem_of_includeOpens _ _ hx.down⟩) (by
      apply good_of_pull (TopSite.val U)
      · intro W hW ho
        have e : Subtype.val '' ((TopSite.val U) ⁻¹' W) = W :=
          Set.image_preimage_eq_of_subset
            (by rw [Subtype.range_coe]; exact hW.trans (includeOpens_le U V))
        exact e ▸ U.isOpen.isOpenMap_subtype_val _ ho
      · exact t.good.res (homOfLE (fun x => (mem_includeOpens _ _ x).mp)))
  left_inv _ := rfl
  right_inv _ := rfl

end Sheets

namespace RingSh.Realization

variable {R : RingSh.{0, v} (TopSite X)} {R' : Sheaf (Opens.grothendieckTopology X) RingCat}
variable (e : Realization R R')

/-- Comparing the restrictions to an open. -/
def restrict (U : Opens X) :
    Realization (R.onSet U) ((Opens.sheafRestrict (X := TopCat.of X) U).obj R') where
  topology_eq := TopSite.topology_eq _
  app V :=
    (e.app ((includeOpens U).obj V)).trans
      { toEquiv := R.sheets.secInclude U V
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
  naturality {_ W} i x :=
    congrArg (R.sheets.secInclude U W)
      (e.naturality ((includeOpens U).map i) x)

def overEquivalence (U : Opens X) :
    ModSh.{0, v, w} (R.onSet U) ≌ SheafOfModules.{w} (R'.over U) :=
  (e.restrict U).modEquivalence.trans (Opens.sheafOfModulesEquivOver (X := TopCat.of X) U R').symm

def onSetFunctor (R : RingSh.{0, v} (TopSite X)) (U : Set X) :
    ModSh.{0, v, w} R ⥤ ModSh.{0, v, w} (R.onSet U) where
  obj M := M.onSet U
  map f := {
    stalk x := ModSh.Hom.stalk f x
    good := (TopSite.subtype U).pull_map (ModSh.Hom.good f) }
  map_id _ := rfl
  map_comp _ _ := rfl

def overRestrict (U : Opens X) :
    (e.modFunctor ⋙ SheafOfModules.overFunctor R' U) ⋙
      (Opens.sheafOfModulesEquivOver.{w} (X := TopCat.of X) U R').functor ≅
    onSetFunctor R U ⋙ (e.restrict U).modFunctor :=
  NatIso.ofComponents (fun M =>
    isoMk (fun V => {
      toEquiv := M.sheets.secInclude U V
      map_add' _ _ := rfl })
      (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl)) (fun _ => rfl)

def overCompare (U : Opens X) :
    onSetFunctor.{v, w} R U ⋙ (e.overEquivalence U).functor ≅
    e.modFunctor ⋙ SheafOfModules.overFunctor R' U :=
  let E := Opens.sheafOfModulesEquivOver.{w} (X := TopCat.of X) U R'
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (e.overRestrict U).symm E.inverse ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ E.unitIso.symm ≪≫ Functor.rightUnitor _

def overIso (U : Opens X) (M : ModSh R) :
    (e.overEquivalence U).functor.obj (M.onSet U) ≅ (e.modFunctor.obj M).over U :=
  (e.overCompare U).app M

variable {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{v}} (e : Realization R R')

def overUnitIso (U : Opens X) :
    (e.overEquivalence U).functor.obj (R.onSet U).self ≅ SheafOfModules.unit (R'.over U) :=
  e.overIso U R.self ≪≫ (SheafOfModules.overFunctor R' U).mapIso e.unitIso

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_QC_Comparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison of quasi-coherent sheaves and vector bundles

For the equivalence `RingSh.Realization.modEquivalence`, we show compatibility
with the predicates QC, FT, FP, VB: the first three correspond exactly to
Mathlib's quasi-coherence, finite-type and finite-presentation conditions;
VB corresponds to finite presentation plus local freeness.

See the `qc_iff`, `ft_iff`, `fp_iff`, `vb_iff` lemmas in namespace `QC.Bridge`.
They take an arbitrary identification, so can also be used for modules
constructed by the inverse functor, with `i` the counit.

We spell out the specialization to the equivalence for a scheme.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory Limits SheafOfModules

namespace QC.Bridge

universe u
variable {X : Type} [TopologicalSpace X] {R : RingSh.{0, u} (TopSite X)}
variable {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
variable (e : RingSh.Realization R R')
variable {M : ModSh.{0, u, u} R} {M' : SheafOfModules.{u} R'} (i : e.modFunctor.obj M ≅ M')

-- sheafification at universe u
open scoped ToposInterop

variable (U : Opens X) (I J : Type u)

/-- The corresponding identification on the open. -/
def onIso : (e.overEquivalence U).functor.obj (M.onSet U) ≅ M'.over U :=
  e.overIso U M ≪≫ (overFunctor R' U).mapIso i

lemma freeOn_iso_iff :
    M.FreeOn U I ↔ Nonempty (((R.free I).onSet U) ≅ M.onSet U) := by
  constructor
  · rintro ⟨g, hg, s⟩
    exact ⟨(ModSh.Equiv.ofBijective hg.onSet (fun x => s _ x.2)).toIso⟩
  · rintro ⟨g⟩
    obtain ⟨f, hf, a⟩ := ModSh.Hom.exists_extend g.hom U.isOpen
    refine ⟨f, hf, fun x hx => (funext (a ⟨x, hx⟩)).symm ▸ ?_⟩
    exact (ModSh.isIso_iff_bijective g.hom).mp g.isIso_hom ⟨x, hx⟩

end QC.Bridge
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Comparison_LineBundles
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Meaning of the Line representation

Explicit Mathlib comparison, to facilitate audit of the headline statements.

A line is interpreted as a sheaf of modules (`X.Modules` in Mathlib), with each stalk
identified with a copy of the stalk of the structure sheaf as module
(by a different basis at each point). This uses `modFunctor` from Transcendence,
part of a categorical equivalence.

The bridge below spells out:

* These are invertible sheaves, i.e. locally isomorphic to the structure sheaf
  (using restrictions to opens as over-sites), and this is exhaustive up to iso.
* Isomorphism is what it should be.
* A raw section is regular iff it corresponds to a section.
* 1, tensor product and pullback.

In particular, all invertible sheaves are covered. There is no need to rely
on particular presentations of line bundles by e.g. divisors or
linear combinations of embeddings.
-/

section
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence CategoryTheory
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}}

namespace Bridge

abbrev sheaf (L : X.Line) : X.Modules := X.modFunctor.obj L.toMod

def trivialization (L : X.Line) (x : X) :
    (sheaf L).presheaf.stalk x ≃ₗ[X.Os x] X.Os x :=
  X.modStalk L.toMod x

def eval (L : X.Line) {U : X.Opens} (s : Γ(sheaf L, U)) (x : X) (hx : x ∈ U) :
    X.Os x :=
  trivialization L x ((sheaf L).presheaf.germ U x hx s)

/-- The stalk isomorphisms are multiplication by the given units, in our bases. -/
def MulBy {L K : X.Line} (e : sheaf L ≅ sheaf K) (u : X.Rawˣ) : Prop :=
  ∀ (x : X) (a : (sheaf L).presheaf.stalk x),
    trivialization K x
      ((TopCat.Presheaf.stalkFunctor _ x).map e.hom.mapPresheaf a) =
        u.val x * trivialization L x a

abbrev presheaf (M : X.Modules) :
    PresheafOfModules.{0} (X.presheaf ⋙ forget₂ _ RingCat) := M.val

open MonoidalCategory in
def tensor (M N : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (presheaf M ⊗ presheaf N :)

end Bridge

open Bridge

structure LineMeaning : Prop where
  cover {X : Scheme.{0}} (N : X.Modules) :
    (∃ L : X.Line, Nonempty (sheaf L ≅ N)) ↔
      ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
        Nonempty (SheafOfModules.over N U ≅ SheafOfModules.unit _)
  iso {X : Scheme.{0}} (L K : X.Line) :
    L.Isomorphic K ↔ Nonempty (sheaf L ≅ sheaf K)
  section_iff {X : Scheme.{0}} (L : X.Line) (U : X.Opens) (s : X.Raw) :
    L.RegOn U s ↔ ∃ t : Γ(sheaf L, U), ∀ x hx, eval L t x hx = s x
  one (X : Scheme.{0}) :
    Nonempty (sheaf (1 : X.Line) ≅ SheafOfModules.unit X.ringCatSheaf)
  tensor {X : Scheme.{0}} (L K : X.Line) :
    Nonempty (sheaf (L * K) ≅ Bridge.tensor (sheaf L) (sheaf K))
  unitOpen {X : Scheme.{0}} (L : X.Line) (s : X.Raw) (hs : L.Reg s) (x : X) :
    x ∈ X.unitOpen s ↔ IsUnit (s x)
  at_iff {X : Scheme.{0}} (L : X.Line) (s : X.Raw) (x : X) :
    L.RegAt x s ↔ ∃ U : X.Opens, x ∈ U ∧ L.RegOn U s
  from_unit {X : Scheme.{0}} (L K : X.Line) (u : X.Rawˣ) (hu : (K / L).Reg (u : X.Raw)) :
    ∃ e : sheaf L ≅ sheaf K, MulBy e u
  to_unit {X : Scheme.{0}} (L K : X.Line) (e : sheaf L ≅ sheaf K) :
    ∃ u : X.Rawˣ, (K / L).Reg (u : X.Raw) ∧ MulBy e u
  pullback {X Y : Scheme.{0}} (f : X ⟶ Y) (L : Y.Line) :
    ∃ e : (Scheme.Modules.pullback f).obj (sheaf L) ≅ sheaf (f.lineMap L),
      ∀ (U : Y.Opens) (s : Γ(sheaf L, U)) (x : X) (hx : f x ∈ U),
        eval (f.lineMap L) (U := f ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ e.hom).app U s) x hx =
            f.stalkMap x (eval L s (f x) hx)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_LineBundle_InvertibleSheaves
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Realizing `X.Line` as mathlib invertible sheaves

We collect bridges here, as a convenience for checking statement meaning.
`realize` associates a mathlib `X.Modules` object (sheaf of modules for the
structure sheaf) to the line bundle model `X.Line`. In particular:

* The modules realizable this way, up to isomorphism, are exactly the
  invertible sheaves (*i.e.*, locally isomorphic to the unit).
* The notion of isomorphism is the expected one.
* Pullback/product correspond to pullback/tensor.
* Raw regular sections correspond to global sections; evaluation at each
  point corresponds to taking the germ.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry.Line

variable {X Y : Scheme.{0}}

/-- Realization in mathlib sheaves of modules. -/
def realize (L : X.Line) : X.Modules := X.modFunctor.obj L.toMod

lemma isomorphic_iff {L M : X.Line} : L.Isomorphic M ↔ Nonempty (realize L ≅ realize M) := by
  rw [LineBundle.isomorphic_iff_equiv]
  constructor
  · rintro ⟨e⟩
    exact ⟨X.modFunctor.mapIso e.toIso⟩
  · rintro ⟨e⟩
    let i : L.toMod ≅ M.toMod := X.modEquivalence.fullyFaithfulFunctor.preimageIso e
    exact ⟨ModSh.Equiv.ofBijective i.hom ((ModSh.isIso_iff_bijective _).mp i.isIso_hom)⟩

lemma freeOn_iff {M : ModSh.{0, 0, 0} X.𝒪} {F : X.Modules}
    (i : X.modFunctor.obj M ≅ F) (U : X.Opens) :
    M.FreeOn U Unit ↔ Nonempty (SheafOfModules.over F U ≅ .unit _) := by
  rw [QC.Bridge.freeOn_iso_iff]
  obtain ⟨e⟩ := (QC.Bridge.freeOn_iso_iff U Unit).mp (X.𝒪.freeOn_self U)
  let E := X.ringRealization.overEquivalence U
  let s := E.functor.mapIso e ≪≫ X.ringRealization.overUnitIso U
  let t := QC.Bridge.onIso X.ringRealization i U
  constructor
  · rintro ⟨f⟩
    exact ⟨t.symm ≪≫ E.functor.mapIso f.symm ≪≫ s⟩
  · rintro ⟨f⟩
    exact ⟨E.fullyFaithfulFunctor.preimageIso (s ≪≫ f.symm ≪≫ t.symm)⟩

/-- Realizable up to isomorphism iff locally isomorphic to the structure sheaf.
The opens live in the usual Zariski site (`over U` is restriction to the site
of opens over `U`). -/
theorem exists_iff (F : X.Modules) :
    (∃ L : X.Line, Nonempty (realize L ≅ F)) ↔
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (SheafOfModules.over F U ≅ .unit _) := by
  constructor
  · rintro ⟨L, ⟨i⟩⟩ x
    obtain ⟨V, hx, h⟩ := LineBundle.freeAt L x
    obtain ⟨U, hle, ho, hx⟩ := mem_nhds_iff.mp hx
    exact ⟨⟨U, ho⟩, hx, (freeOn_iff i _).mp (h.mono hle)⟩
  · intro h
    let M := X.modEquivalence.inverse.obj F
    let i : X.modFunctor.obj M ≅ F := X.modEquivalence.counitIso.app F
    have hM (x : X) : M.FreeAt x Unit := by
      obtain ⟨U, hx, e⟩ := h x
      exact ⟨U, U.isOpen.mem_nhds hx, (freeOn_iff i U).mpr e⟩
    obtain ⟨L, ⟨e⟩⟩ := ModSh.exists_lineBundle_iff.mpr hM
    exact ⟨L, ⟨X.modFunctor.mapIso e.toIso ≪≫ i⟩⟩

theorem realize_mul (L M : X.Line) :
    Nonempty (realize (L*M) ≅ X.modFunctor.obj (L.toMod.tensor M.toMod)) :=
  ⟨X.modFunctor.mapIso (M.toMod.tensorTwist L).toIso.symm⟩

variable (L : X.Line)

/-- The raw regular sections are exactly global sections. -/
def sections : Γ(realize L, ⊤) ≃ {s : X.Raw // L.Reg s} :=
  (X.modSec L.toMod _).toEquiv.trans
    { toFun := fun t => ⟨fun x => t x ⟨trivial⟩, fun x => by
        have : L.toMod.sheets.RegOn (⊤ : X.Opens) (fun x => t x ⟨trivial⟩) :=
          Sheets.regOn_iff_good.mpr t.good
        exact this (x := x) trivial⟩
      invFun := fun s => L.toMod.sheets.mkSec (fun x _ => s.1 x)
        (Sheets.regOn_iff_good.mp (fun x _ => s.2 x))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end OAI.NumberTheory.Vojta.Geometry.Line
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Comparison_TensorProduct
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bridge on line bundles: proof -/

open OAI.NumberTheory.Transcendence CategoryTheory AlgebraicGeometry
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry

open Bridge
variable {X : Scheme.{0}}

lemma sections (L : X.Line) (U : X.Opens) (s : X.Raw) :
    L.RegOn U s ↔ ∃ t : Γ(sheaf L, U), ∀ x hx, eval L t x hx = s x := by
  have h (t : Γ(sheaf L, U)) x hx : eval L t x hx = (X.modSec L.toMod U t x ⟨hx⟩ : X.Os x) :=
    X.modStalk_germ L.toMod U x hx t
  constructor
  · intro hs
    let z : L.toMod.Sec U := Sheets.mkSec _ _ (Sheets.regOn_iff_good.mp hs)
    refine ⟨(X.modSec L.toMod U).symm z, fun x hx => ?_⟩
    rw [h, AddEquiv.apply_symm_apply]
    rfl
  · rintro ⟨t, ht⟩
    let z := X.modSec L.toMod U t
    apply Sheets.regOn_iff_good.mpr
    have e : z.app = fun x _ => s x := by
      funext x hx
      exact (h t x hx.down).symm.trans (ht _ _)
    exact e ▸ z.good

theorem lineMeaning : LineMeaning where
  cover N := Line.exists_iff N
  iso _ _ := Line.isomorphic_iff
  section_iff := sections
  one X := ⟨X.modUnitIso⟩
  tensor {X} L K := by
    obtain ⟨e⟩ := Line.realize_mul L K
    exact ⟨e ≪≫ (X.ringRealization.tensorComparison (X := TopSite X)
      (R' := X.sheaf) L.toMod K.toMod
      (RingSh.Realization.modSheafifyAdj (X := TopSite X) X.sheaf)).symm⟩
  unitOpen _ _ hs _ := hs.mem_unitOpen
  at_iff _ _ _ := ⟨LineBundle.RegAt.exists_regOn, by rintro ⟨U, hx, hr⟩; exact hr hx⟩
  from_unit {X} L K u h := by
    have h' := LineBundle.principal_mul_eq_iff.mpr h
    let g := LineBundle.equivOfPrincipal (L := L) (K := K) u h'
    refine ⟨X.modFunctor.mapIso g.toIso, fun x a =>
      (X.modStalk_map g.toHom x a).trans
        (LineBundle.equivOfPrincipal_apply (L := L) (K := K) u h' _ _)⟩
  to_unit {X} L K e := by
    let i : L.toMod ≅ K.toMod := X.modEquivalence.fullyFaithfulFunctor.preimageIso e
    have eq : X.modFunctor.mapIso i = e := by ext : 1; simp [i]
    rw [← eq]
    obtain ⟨u, h, E⟩ := LineBundle.exists_unit_of_equiv (L := L) (K := K)
      (ModSh.Equiv.ofBijective i.hom ((ModSh.isIso_iff_bijective _).mp i.isIso_hom))
    exact ⟨u, LineBundle.principal_mul_eq_iff.mp h, fun x a =>
      (X.modStalk_map i.hom x a).trans (E x _)⟩
  pullback f L := by
    let u := f.map𝒪.mapLine L
    have : IsIso u.schemePullArrow :=
      u.isIso_schemePullArrow.mpr (f.map𝒪.isBC_mapLine L)
    refine ⟨(asIso u.schemePullArrow :), fun U s x hx => ?_⟩
    erw [u.homEquiv_schemePullArrow]
    unfold eval trivialization
    erw [Scheme.modStalk_germ, Scheme.modStalk_germ]
    rfl

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ845VU.Vojta_Comparison_LineBundle
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passage to the Mathlib-only formulation: representation of lines -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (lineMeaning)
open Geometry.Bridge (sheaf trivialization eval)

variable {X Y : Scheme.{0}}
variable {L L' : X.Line} {M N : X.Modules}

/-- Basic relation: L represents M. -/
def Represents (L : X.Line) (M : X.Modules) : Prop :=
  Nonempty (M ≅ sheaf L)

/-! ### Stalk coordinates -/

/-- Coordinates induced by an isomorphism ("presentation"). -/
def coord (e : M ≅ sheaf L) : StalkCoordinates M :=
  fun x => (stalkEquiv e x).trans (show stalk (sheaf L) x ≃ₗ[O x] O x from trivialization L x)

open scoped Classical

abbrev raw (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) : X.Raw :=
  rawCoord (coord e) s

/-- Coordinate in the presentation, via its map on sections. -/
theorem coord_eq (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    coord e x (germ M s x hx) = eval L (e.hom.app U s) x hx := by
  unfold coord
  rw [LinearEquiv.trans_apply, stalkEquiv_germ]
  rfl

theorem raw_coord (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    coord e x (germ M s x hx) = raw e s x :=
  by unfold raw rawCoord; erw [dite_eq_left hx]

theorem raw_eval (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    raw e s x = eval L (e.hom.app U s) x hx :=
  (raw_coord ..).symm.trans (coord_eq ..)

theorem raw_regOn (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) :
    L.RegOn U (raw e s) :=
  (lineMeaning.section_iff ..).mpr ⟨_, fun x hx => (raw_eval e s x hx).symm⟩

theorem lift_section (e : M ≅ sheaf L) {U : X.Opens} {r : X.Raw} (hr : L.RegOn U r) :
    ∃ s : Γ(M, U), ∀ x ∈ U, raw e s x = r x := by
  obtain ⟨t, h⟩ := (lineMeaning.section_iff ..).mp hr
  obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app U)).2 t
  exact ⟨s, fun x hx => (raw_eval ..).trans (h x hx)⟩

theorem raw_generates (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    Generates M s x hx ↔ IsUnit (raw e s x) := by
  rw [generates_iff (coord e), raw_coord]
  rfl

/-! ### Line of a divisor -/

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Comparison_Archimedean
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hermitian metrics in stalk coordinates -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (heightCertificate HermitianMetric)
open Geometry.Bridge (sheaf)

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ sp k} {L : X.Line} {M : X.Modules}

lemma value_eq (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U))
    {F : Type} [CommRing F] [IsLocalRing F] (x : X.pt F) (hx : x.support ∈ U) :
    value (coord e) s x.hom hx = x.eval (raw e s) :=
  value_coord ..

lemma continuous_test {X : Scheme.{0}} (L : X.Line) (c : X.pt ℂ → ℝ) :
  (∀ {x : X.pt ℂ} {s : X.Raw}, L.RegAt x.support s → IsUnit (s x.support) →
    ContinuousAt (fun y => c y * ‖y.eval s‖) x) ↔
  ∀ (U : X.Opens) (s : X.Raw), L.RegOn U s → (∀ x ∈ U, IsUnit (s x)) →
    ContinuousOn (fun y => c y * ‖y.eval s‖) {y | y.support ∈ U} := by
  constructor
  · exact fun h _ _ hr hu _ hx => (h (hr hx) (hu _ hx)).continuousWithinAt
  · intro h x s hr hu
    obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp
      (hr.eventually.and (hr.eventually_isUnit hu))
    exact (h ⟨U, ho⟩ s (fun _ hy => (hU hy).1) (fun _ hy => (hU hy).2)).continuousAt
      ((ho.preimage Scheme.pt.continuous_support).mem_nhds hx)

local instance instTopologicalSpaceRingHomComplex_q843 (R : Type) [CommRing R] : TopologicalSpace (R →+* ℂ) :=
  .induced (fun p => (p : R → ℂ)) inferInstance

/-- Metric on a framed line bundle associated to the given Hermitian scale. -/
def metric [NumberField k] (e : M ≅ sheaf L) (H : Hermitian π (coord e)) :
    HermitianMetric L where
  scale x := H.scale x.hom
  pos _ := H.pos _
  conj _ := H.conj _
  continuous := (continuous_test ..).mpr (by
    intro U r reg gen
    obtain ⟨s, hs⟩ := lift_section e reg
    have frame (x : X) (hx : x ∈ U) : Generates M s x hx := by
      rw [raw_generates e, hs x hx]
      exact gen x hx
    refine chart_test π _ _ fun R _ i _ hi σ => ?_
    refine (H.continuous U s frame R i hi σ).congr fun p _ => ?_
    let x := i.pt (Sp.pt p)
    have hx : x.support ∈ U := hi _
    change H.scale x.hom * ‖x.eval r‖ = H.scale x.hom * ‖value _ _ x.hom _‖
    erw [value_eq, x.eval_congr (hs _ hx)])

attribute [local instance] OAI.NumberTheory.Vojta.Comparison.instTopologicalSpaceRingHomComplex_solutions
/-- The Hermitian scale in the stalk coordinates of the chosen presentation. -/
def hermitian (π : X ⟶ sp k) (e : M ≅ sheaf L) (H : HermitianMetric L) :
    Hermitian π (coord e) where
  scale x := H.scale ⟨x⟩
  pos _ := H.pos _
  conj _ := H.conj _
  continuous U s frame R _ i _ hi σ := by
    have hc := (continuous_test L H.scale).mp H.continuous U _ (raw_regOn e s)
      (fun x hx => (raw_generates ..).mp (frame x hx))
    refine (hc.comp (i.continuous_pt.comp chart_in).continuousOn
      (fun p _ => hi _)).congr fun p _ => ?_
    let x := i.pt (Sp.pt p)
    change H.scale x * ‖value _ _ x.hom _‖ = H.scale x * ‖x.eval (raw e s)‖
    erw [value_eq]

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Comparison_LocalOrder
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local orders in stalk coordinates

The generic-fibre identification for a model determines a scalar for every
choice of stalk coordinates. Its value at a frame compares the two orders,
and generates the model lattice over the completed valuation ring.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (heightCertificate cvHeights lineMeaning LineModel)
open Geometry.Bridge (sheaf)

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ sp k} {L : X.Line} {M : X.Modules}

/-- Represent the line bundles and the generic-fibre isomorphism. -/
structure Chart (m : Model π M) (e : M ≅ sheaf L) where
  extension : m.Y.Line
  present : m.ext ≅ sheaf extension
  unit : X.Rawˣ
  regular : (L / m.j.lineMap extension).Reg unit.val
  restrict {U : m.Y.Opens} (s : Γ(m.ext, U)) (x : X) (hx : m.j x ∈ U) :
    raw e (restrictSection m s) x = unit.val x * m.j.rawMap (raw present s) x

variable {m : Model π M} {e : M ≅ sheaf L}
variable {F : Type} [Field F]

abbrev Chart.rep (c : Chart m e) : LineModel π L :=
  ⟨_, _, m.proper, _, m.genericFibre, c.extension, c.unit, c.regular⟩

open OAI.NumberTheory.Transcendence.LineBundle

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Comparison_VolumeCriterion
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Volume characterization of Big -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter

namespace OAI.NumberTheory.Vojta.Geometry

open Bridge

variable {k : Type} [Field k] {X : Scheme.{0}}

abbrev globalModule (π : X ⟶ Sp k) (L : X.Line) : Module k Γ(sheaf L, ⊤) :=
  Module.compHom _ (π.appTop.hom.comp Sp.global.toRingHom)

def h0 (π : X ⟶ Sp k) (L : X.Line) : ℕ :=
  letI := globalModule π L
  Module.finrank k Γ(sheaf L, ⊤)

structure VolumeFacts (π : X ⟶ Sp k) (L : X.Line) : Prop where
  finite : letI := globalModule π L; Module.Finite k Γ(sheaf L, ⊤)
  eff : Eff L ↔ 0 < h0 π L
  growth : ∃ d : ℕ, ↑d = topologicalKrullDim X ∧
    (Big L ↔ ∃ C : ℕ, ∃ᶠ n in atTop, n ^ d ≤ C * h0 π (L^n)) ∧
    (Big L → ∃ C : ℕ, ∀ᶠ n in atTop, n ^ d ≤ C * h0 π (L^n))

def VolumeSpec : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    [IsIntegral X] (π : X ⟶ Sp k) [IsProper π] (L : X.Line),
    VolumeFacts π L

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_BundleCriterion
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Semantic certificate: boundaries and canonical bundles

For brevity we package for smooth proper integral varieties over
characteristic zero fields, as needed in statements A, B and C.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry
namespace BoundaryProperties

variable {X : Scheme.{0}}

/-- Standard realization of a line as an invertible sheaf. -/
abbrev sheaf (L : X.Line) : X.Modules := X.modFunctor.obj L.toMod

/-- Free locally, rank n: local sections forming stalkwise bases. -/
def LocFree (M : X.Modules) (n : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Fin n → Γ(M, U),
    ∀ y (hy : y ∈ U), ∃ b : Module.Basis (Fin n) (X.Os y) (M.presheaf.stalk y),
      ∀ i, b i = M.presheaf.germ U y hy (s i)

/-- Exterior product: alternating map of module sheaves. -/
@[ext]
structure Alt (M P : X.Modules) (n : ℕ) where
  app (U : X.Opens) : Γ(M, U) [⋀^Fin n]→ₗ[Γ(X, U)] Γ(P, U)
  natural {U V : X.Opens} (i : V ⟶ U) (v : Fin n → Γ(M, U)) :
    P.presheaf.map i.op (app U v) =
      app V (fun j => M.presheaf.map i.op (v j))

/-- P is exterior power sheaf via universal property. -/
def IsExterior (M P : X.Modules) (n : ℕ) : Prop :=
  ∃ a : Alt M P n, ∀ (N : X.Modules) (b : Alt M N n),
    ∃! h : P ⟶ N, ∀ U v, h.app U (a.app U v) = b.app U v

/-- Kähler differential sheaf via universal property
(Mathlib derivations into module sheaves). -/
def IsKaehler {S : Scheme.{0}} (f : X ⟶ S) (M : X.Modules) : Prop :=
  ∃ d : PresheafOfModules.Derivation (F := TopologicalSpace.Opens.map f.base) M.val f.c,
    ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N => d.postcomp h.val)

/-- For a line L: I is an effective Cartier divisor with corresponding line L, i.e.,
L has a section whose zero scheme is I and whose germ is
a nonzerodivisor everywhere in a stalk frame. -/
def IsDivisorLine (I : X.IdealSheafData) (L : X.Modules) : Prop :=
  ∃ s : Γ(L, ⊤), ∀ x, ∃ e : L.presheaf.stalk x ≃ₗ[X.Os x] X.Os x,
    let a := e (L.presheaf.germ ⊤ x trivial s)
    I.stalk x = Ideal.span {a} ∧ a ∈ nonZeroDivisors (X.Os x)

variable {k : Type} [Field k]

/-- Conclusions over integral schemes proper over a field of characteristic zero. -/
structure Facts (π : X ⟶ Sp k) : Prop where
  snc (D : Set X) : SNC π D ↔ Smooth π ∧ IsClosed D ∧ ParameterSNC (boundaryIdeal D)
  nc [Smooth π] (D : Set X) : NC π D ↔ IsClosed D ∧ ParameterNC (boundaryIdeal D)
  sncIdeal [Smooth π] (I : X.IdealSheafData) :
    ParameterSNC I ↔ SNC π I.support ∧ I = boundaryIdeal I.support
  ncIdeal [Smooth π] (I : X.IdealSheafData) :
    ParameterNC I ↔ NC π I.support ∧ I = boundaryIdeal I.support
  coordinates (D : Set X) :
    (NC π D ↔ EtaleLocallyCrossing π D) ∧
      (SNC π D ↔ ZariskiLocallyCrossing π D)
  geometric [Smooth π] {K : Type} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
      {X' : Scheme.{0}} {p : X' ⟶ X} {π' : X' ⟶ Sp K} :
    IsPullback p π' π (Sp.map (algebraMap k K)) →
    (∀ D, NC π D ↔ NC π' (p ⁻¹' D)) ∧
      ∀ I : X.IdealSheafData, ParameterNC I ↔ ParameterNC (I.comap p)
  subset (D : Set X) : SNC π D → NC π D
  empty [Smooth π] : SNC π ∅ ∧ (logCanonical π ∅).Isomorphic (canonical π)
  divisor (D : Set X) : NC π D →
    ((boundaryIdeal D).support : Set X) = D ∧
    IsReduced (boundaryIdeal D).subscheme ∧
    IsDivisorLine (boundaryIdeal D) (sheaf (boundaryLine D))
  canonical [Smooth π] :
    ∃ (n : ℕ) (M : X.Modules), topologicalKrullDim X = n ∧ IsKaehler π M ∧ LocFree M n ∧
      IsExterior M (sheaf (canonical π)) n

end BoundaryProperties

def LogMeaning : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    [IsIntegral X] (π : X ⟶ Sp k) [IsProper π], BoundaryProperties.Facts π

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_BundleProperties
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry
namespace BoundaryProperties

variable {X : Scheme.{0}} {n : ℕ}

namespace Alt

variable {A P N N' : X.Modules}

def post (a : Alt A P n) (h : P ⟶ N) : Alt A N n where
  app U :=
    let l : Γ(P, U) →ₗ[Γ(X, U)] Γ(N, U) :=
      { (h.app U).hom with map_smul' := h.app_smul }
    l.compAlternatingMap (a.app U)
  natural {U V} i v :=
    (ConcreteCategory.congr_hom (h.mapPresheaf.naturality i.op).symm (a.app U v)).trans
      (congrArg (fun t => h.app V t) (a.natural i v))

lemma post_comp (a : Alt A P n) (h : P ⟶ N) (h' : N ⟶ N') :
    (a.post h).post h' = a.post (h ≫ h') := by
  ext; rfl

lemma post_id (a : Alt A P n) : a.post (𝟙 _) = a := by
  ext; rfl

def congrPost (j : N ≅ N') : Alt A N n ≃ Alt A N' n where
  toFun a := a.post j.hom
  invFun a := a.post j.inv
  left_inv a := by dsimp; rw [post_comp, j.hom_inv_id, post_id]
  right_inv a := by dsimp; rw [post_comp, j.inv_hom_id, post_id]

end Alt

variable {M N : ModSh.{0, 0, 0} X.𝒪}

abbrev F (M : ModSh.{0, 0, 0} X.𝒪) := X.modFunctor.obj M

def ofSecAlt (a : M.SecAlt N (Fin n)) : Alt (F M) (F N) n where
  app U :=
    { toFun := a.app U
      map_update_add' := (a.app U).map_update_add'
      map_update_smul' v i c x := (a.app U).map_update_smul' v i (X.secEquiv U c) x
      map_eq_zero_of_eq' := (a.app U).map_eq_zero_of_eq' }
  natural i v := (a.naturality i v).symm

def toSecAlt (a : Alt (F M) (F N) n) : M.SecAlt N (Fin n) where
  app U :=
    { toFun := a.app U
      map_update_add' := (a.app U).map_update_add'
      map_update_smul' v i c x := by
        obtain ⟨c, rfl⟩ := (X.secEquiv U).surjective c
        exact (a.app U).map_update_smul' v i c x
      map_eq_zero_of_eq' := (a.app U).map_eq_zero_of_eq' }
  naturality i v := (a.natural i v).symm

def altEquiv : M.SecAlt N (Fin n) ≃ Alt (F M) (F N) n where
  toFun := ofSecAlt
  invFun := toSecAlt
  left_inv _ := rfl
  right_inv _ := rfl

open Topology Filter

open Scheme.IdealSheafData

end BoundaryProperties

end OAI.NumberTheory.Vojta.Geometry
end
end


