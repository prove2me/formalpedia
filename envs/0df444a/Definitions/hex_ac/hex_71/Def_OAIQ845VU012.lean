-- Prove2me | Definitions.hex_ac.hex_71.Def_OAIQ845VU012
-- name    : OAIQ845VU012
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T06:02:51.808454+00:00
-- url     : https://prove2.me/theorems/ac7162eb-cc13-5956-a493-9660c8c329fb
-- title:
--   Definitions bundle OAIQ845VU012 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 648 declarations of OpenAI's Lean: 221 definitions, 36 inductive types or structures, 43 instances and 348 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.PeriodRelations.Score.Bid`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.Keys`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sector`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.mask`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.piece`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.sample`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.sect`, `OAI.NumberTheory.Transcendence.PeriodRelations.Tot`, `OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso`, `OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift`, `OAI.NumberTheory.Transcendence.PeriodRelations.Tot.pull`, `OAI.NumberTheory.Transcendence.PeriodRelations.Tot.pullOfSquare`, `OAI.NumberTheory.Transcendence.PeriodRelations.TotalSpaceExists`, `OAI.NumberTheory.Transcendence.QC.Bridge.instCategoryModSh`, `OAI.NumberTheory.Transcendence.Resolution`, `OAI.NumberTheory.Transcendence.Resolution.CleanAt`, `OAI.NumberTheory.Transcendence.Resolution.Family`, `OAI.NumberTheory.Transcendence.Resolution.Family.Bounded`, `OAI.NumberTheory.Transcendence.Resolution.Family.Cold`, `OAI.NumberTheory.Transcendence.Resolution.Family.Contact`, `OAI.NumberTheory.Transcendence.Resolution.Family.Done`, `OAI.NumberTheory.Transcendence.Resolution.Family.Nearby`, `OAI.NumberTheory.Transcendence.Resolution.Family.Simple`, `OAI.NumberTheory.Transcendence.Resolution.Family.Valid`, `OAI.NumberTheory.Transcendence.Resolution.Family.companion`, `OAI.NumberTheory.Transcendence.Resolution.Family.descent`, `OAI.NumberTheory.Transcendence.Resolution.Family.wall`, `OAI.NumberTheory.Transcendence.Resolution.Horizontal`, `OAI.NumberTheory.Transcendence.Resolution.Ideals`, `OAI.NumberTheory.Transcendence.Resolution.Journey`, `OAI.NumberTheory.Transcendence.Resolution.Journey.Complete`, `OAI.NumberTheory.Transcendence.Resolution.Journey.Labels`, `OAI.NumberTheory.Transcendence.Resolution.Model`, `OAI.NumberTheory.Transcendence.Resolution.Model.Extends`, `OAI.NumberTheory.Transcendence.Resolution.Model.Hyperplane`, `OAI.NumberTheory.Transcendence.Resolution.Model.Resolves`, `OAI.NumberTheory.Transcendence.Resolution.RegularSys` and 217 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Deep_Comonad_Algebra`, `Transcendence_Deep_Lisse_Near`, `Transcendence_Geo_Deligne_SnPair`, `Transcendence_Geo_Limit_Approximation`, `Transcendence_Geo_Limit_Local`, `Transcendence_Geo_Limit_SNC`, `Transcendence_Geo_Limit_Spectral`, `Transcendence_Geo_ModSh_Fallback`, `Transcendence_Geo_Resolution_Bounded`, `Transcendence_Geo_Resolution_Clean`, `Transcendence_Geo_Resolution_Family`, `Transcendence_Geo_Resolution_Geom`, `Transcendence_Geo_Resolution_Horizontal`, `Transcendence_Geo_Resolution_Journey`, `Transcendence_Geo_Resolution_Run`, `Transcendence_Geo_Resolution_Scene`, `Transcendence_Geo_Resolution_SceneBorder`, `Transcendence_Geo_Resolution_Simple`, `Transcendence_Geo_Resolution_Spec`, `Transcendence_Geo_Resolution_Spread`, `Transcendence_Geo_Spectral_Tower`, `Transcendence_PeriodRelations_Nagata_Compactification`, `Transcendence_PeriodRelations_Nagata_Denominators`, `Transcendence_PeriodRelations_Nagata_Ideal`, `Transcendence_PeriodRelations_Score_Basic`, `Transcendence_PeriodRelations_Score_Sectors`, `Transcendence_PeriodRelations_TotalSpace`, `Transcendence_QC_Presentations`, `Transcendence_Schanuel_Cube_Amplification`, `Transcendence_Schanuel_Cube_Basic`, `Transcendence_Schanuel_Cube_Geodesic`, `Transcendence_Schanuel_Cube_Plane`, `Transcendence_Schanuel_Cube_Scaffold`, `Transcendence_Schanuel_TensorHeight_Boundary`, `Transcendence_Schanuel_TensorHeight_Comparison`, `Transcendence_Schanuel_TensorHeight_Defect`, `Transcendence_Schanuel_TensorHeight_Expansion`, `Transcendence_Schanuel_TensorHeight_Obstruction`, `Transcendence_Schanuel_TensorHeight_Powers`, `Transcendence_Schanuel_TensorHeight_Span`, `Transcendence_Schanuel_TensorHeight_UniformBounds`, `Transcendence_Schanuel_TensorHeight_Weights`, `Transcendence_Schanuel_TensorPrice_Basic`, `Transcendence_Schanuel_TensorPrice_Composition`, `Transcendence_Schanuel_TensorPrice_Duality`, `Transcendence_Schanuel_TensorPrice_Labels`, `Transcendence_Schanuel_TensorPrice_Mask`, `Transcendence_Schanuel_TensorPrice_Menu`, `Transcendence_Schanuel_TensorPrice_Square`, `Transcendence_Schanuel_TensorPrice_Tensor`, `Transcendence_Schanuel_ThermalPrice_Height`, `Transcendence_Tensor_Diagonal_DSLGrid`, `Transcendence_Tensor_Diagonal_DiskBasic`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_GrammarProject`, `Transcendence_Tensor_Diagonal_HostCargo`, `Transcendence_Tensor_Diagonal_HostNetwork`, `Transcendence_Tensor_Diagonal_HostPacket`, `Transcendence_Tensor_Diagonal_HostSimulate`, `Transcendence_Tensor_Diagonal_HostVerify`, `Transcendence_Tensor_Diagonal_Map`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PhaseALoom`, `Transcendence_Tensor_Diagonal_PhaseASpeed`, `Transcendence_Tensor_Diagonal_SocketCharge`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Layout_Restrictions`, `Transcendence_Tensor_Robust_BlockSpec`, `Transcendence_Tensor_WireGeometry_LogPrice`.
--
--   **Imports.** It imports the bundles `OAIQ845VU005`, `OAIQ845VU006`, `OAIQ845VU007` and `OAIQ845VU008` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ845VU017` and `OAIQ845VU018`; the statements `OAI.NumberTheory.Transcendence.Schanuel.Cube.of_estimates_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.fast_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.exists_soup_s845` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.emits_socketCharge_s845`; the proofs of `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.fast_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test_step_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.exists_soup_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.obtain_stage_s845` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.emits_socketCharge_s845`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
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
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.MinMax
import Mathlib.Order.WithBotTop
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
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UnitInterval
import Definitions.hex_14.hex_e3.Def_OAIQ845VU005
import Definitions.hex_d4.hex_72.Def_OAIQ845VU006
import Definitions.hex_48.hex_de.Def_OAIQ845VU007
import Definitions.hex_83.hex_6d.Def_OAIQ845VU008

section
-- module Solutions.OAIQ845VU.Transcendence_Deep_Comonad_Algebra
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra structures on Godement germs

The Godement comonad operates on algebraic structures. This file gives
instances for rings, modules and some related structures.

Only *germ scalars* get module instances. For constant scalars one may
restrict along the map into germ scalars (not an instance: these can
overlap when constant scalars happen to be a germ type themselves).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Site.G

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*} {R : S.pt → Type*}
variable {U : S.Obj} {p : S.pt}

instance instAddCommGroupWithOne [∀ q, AddCommGroupWithOne (A q)] : AddCommGroupWithOne (G A p) where

instance instNonAssocRing [∀ q, NonAssocRing (A q)] : NonAssocRing (G A p) where

instance instNonUnitalRing [∀ q, NonUnitalRing (A q)] : NonUnitalRing (G A p) where

instance instCommMonoidWithZero [∀ q, CommMonoidWithZero (A q)] : CommMonoidWithZero (G A p) where

/-! ## Maps -/

/-! ## Additive sheaves -/

end OAI.NumberTheory.Transcendence.Site.G
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Deep_Lisse_Near
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite refinements and products

Refinement lemmas for concrete sites, including working "near" a chart point.
Finite products of sheaves in the concrete model.
-/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace Sheets

variable {S : Site} {U : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
  {C : S.pt → Type*} {c : Sheets C}

instance instAdditiveProdProd [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)] [a.Additive] [b.Additive] :
    (a.prod b).Additive where
  zero _ := ⟨a.good_zero _, b.good_zero _⟩
  add _ _ _ h g := ⟨h.1.add g.1, h.2.add g.2⟩
  neg _ _ h := ⟨h.1.neg, h.2.neg⟩

end Sheets

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Deligne_SnPair
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.SFT.CModel.Enlarge.instIsClosedImmersionHomB _root_.AlgebraicGeometry.SFT.CModel.Enlarge.instIsClosedImmersionHomI _root_.AlgebraicGeometry.SFT.CModel.instIsClosedImmersionHomB _root_.AlgebraicGeometry.SFT.CModel.instIsOpenImmersionHomJ _root_.AlgebraicGeometry.SFT.CModel.instIsProperπD _root_.AlgebraicGeometry.SFT.CModel.instIsReducedXDOfOpen _root_.AlgebraicGeometry.SFT.Cart.instIsIsoSchemeHom _root_.AlgebraicGeometry.SFT.Hom.isClosedImmersion_from_base _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsClosedImmersionHomClosedImm _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.SFT.instIsIsoProdMap _root_.AlgebraicGeometry.SFT.instIsNoetherianX _root_.AlgebraicGeometry.SFT.instLocallyNoetherian _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.SFT.instReflectsColimitsOfSizeSchemeForget _root_.AlgebraicGeometry.SFT.smooth_fst _root_.AlgebraicGeometry.SFT.smooth_snd _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Category of good pairs -/
section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

/-- Smooth projective scheme over `S` equipped with a good boundary and a chosen
open complement. The labels are ordered for writing residue isomorphisms;
morphisms need not respect labels. -/
structure SnPair (S : Scheme.{0}) where
  bar : SFT S
  Label : Type
  [labelOrder : LinearOrder Label]
  D : Label → bar.X.IdealSheafData
  snc : bar.π.SNC D
  [projective : IsProjective bar.π]
  U : SFT S
  j : U ⟶ bar
  [openImm : IsOpenImmersion j.hom]
  range : ∀ x, x ∈ Set.range j.hom ↔ ∀ i, x ∉ (D i).support

namespace SnPair

attribute [instance] labelOrder projective openImm

variable {S : Scheme.{0}} {X Y Z : SnPair S}

instance instIsProperπBar (X : SnPair S) : IsProper X.bar.π := IsProjective.isProper _
instance instSmoothπBar (X : SnPair S) : Smooth X.bar.π := X.snc.smooth
instance instSmoothπU (X : SnPair S) : Smooth X.U.π := by rw [← X.j.over]; infer_instance
instance instFiniteLabel (X : SnPair S) : Finite X.Label := X.snc.finite

end SnPair
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Spectral_Tower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Towers of topological spaces

Convenient bundling for inverse systems over a directed preorder; parallel to `SiteTower`.
In this file we concentrate on inverse limits of spectral spaces along spectral maps.
Offers the pointwise criterion (compatible points lift, specializations jointly detected)
and results including finite detection of patch emptiness.
Also prove that for spectral limits the tower of sites is coherent.
-/

section
noncomputable section

open Set Filter Topology TopologicalSpace

namespace OAI.NumberTheory.Transcendence
open Spectral

universe u v w

structure TopTower (I : Type w) [Preorder I] where
  obj : I → Type u
  tip : Type v
  [topObj : ∀ i, TopologicalSpace (obj i)]
  [topTip : TopologicalSpace tip]
  step {i j : I} (h : i ≤ j) : C(obj j, obj i)
  proj (i : I) : C(tip, obj i)
  step_refl (i : I) : step (le_refl i) = ContinuousMap.id _
  step_trans {i j k : I} (h : i ≤ j) (h' : j ≤ k) :
    step (h.trans h') = (step h).comp (step h')
  step_proj {i j : I} (h : i ≤ j) : (step h).comp (proj j) = proj i

namespace TopTower

attribute [instance] topObj topTip

variable {I : Type*} [Preorder I] (T : TopTower I) {i j k : I}

@[simp] lemma step_step (h : i ≤ j) (g : j ≤ k) (x : T.obj k) :
    T.step h (T.step g x) = T.step (h.trans g) x := by
  rw [T.step_trans h g]
  rfl

@[simp] lemma step_proj_apply (h : i ≤ j) (x : T.tip) :
    T.step h (T.proj j x) = T.proj i x := by
  exact DFunLike.congr_fun (T.step_proj h) x

/-- Criterion to be a spectral tower with its inverse limit. Gives
the usual universal property (even among all topological spaces). -/
structure IsSpectralLimit : Prop where
  obj : ∀ i, SpectralSpace (T.obj i)
  tip : SpectralSpace T.tip
  step {i j : I} (h : i ≤ j) : IsSpectralMap (T.step h)
  proj (i : I) : IsSpectralMap (T.proj i)
  points (x : ∀ i, T.obj i)
      (hx : ∀ ⦃i j⦄ (h : i ≤ j), T.step h (x j) = x i) :
    ∃ y, ∀ i, T.proj i y = x i
  detect {x y : T.tip} : (∀ i, T.proj i x ⤳ T.proj i y) → x ⤳ y

namespace IsSpectralLimit

variable {T} (L : T.IsSpectralLimit)
include L

variable [IsDirectedOrder I]

/-- If a patch-closed condition at each stage, strengthening along the tower,
has no solutions in the limit, it is already unsatisfiable at some stage. -/
theorem detect_empty {b : I} (A : ∀ j, i ≤ j → Set (T.obj j))
    (hp : ∀ j h, IsPatchClosed (A j h))
    (hm : ∀ ⦃j k⦄ (h : i ≤ j) (e : j ≤ k), MapsTo (T.step e) (A k (h.trans e)) (A j h))
    (hempty : ∀ x, ¬ ∀ j h, T.proj j x ∈ A j h) (hb : i ≤ b) :
    ∃ j, ∃ e : b ≤ j, A j (hb.trans e) = ∅ := by
  classical
  have : Nonempty I := ⟨i⟩
  by_contra! H
  -- choose eventual points
  choose k hb' hk using fun j => exists_ge_ge b j
  choose y hy using fun j => H (k j) (hb' j)
  let f (j l : I) : T.obj j :=
    if h : j ≤ k l then T.step h (y l) else T.step (hk j) (y j)
  let u := Ultrafilter.of (atTop : Filter I)
  have eventually (j : I) : ∀ᶠ l in (u : Filter I), j ≤ k l :=
    Ultrafilter.of_le _ ((eventually_ge_atTop j).mono fun l h => h.trans (hk l))
  have := L.obj
  let x (j : I) := Spectral.lim (u.map (f j))
  have hx {j m} (h : j ≤ m) : T.step h (x m) = x j := by
    dsimp only [x]
    rw [← Spectral.lim_map (L.step h), Ultrafilter.map_map]
    refine congrArg Spectral.lim (Ultrafilter.coe_inj.mp (Filter.map_congr ?_))
    exact (eventually m).mono (fun l hl => by simp [f, hl, h.trans hl])
  obtain ⟨z, hz⟩ := L.points x @hx
  refine hempty z fun j h => ?_
  rw [hz]
  refine isPatchClosed_iff_lim.mp (hp _ _) _ ?_
  change ∀ᶠ l in (u : Filter I), f j l ∈ _
  exact (eventually j).mono fun l hl => by simpa [f, hl] using hm h hl (hy l)

end IsSpectralLimit

/-! ## Intersections in a fixed spectral space -/

end TopTower
end OAI.NumberTheory.Transcendence

/-!
## Spectral limits give coherent site towers

Take compact open bases and neighborhoods under a basic open to be
all compact opens at later stages mapping in to it.
-/
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Limit_Spectral
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Spread.BasicFacts.instSpreadsIsIsoScheme _root_.OAI.NumberTheory.Transcendence.Spread.BasicFacts.instSpreadsMonoScheme _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instGoodSpecOfGood _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instIsAffineObjSpec _root_.OAI.NumberTheory.Transcendence.Spread.Tower.instGoodGammaOfStagesOfGood _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsDiagonalScheme _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsFormallyUnramifiedOfIsOpenImmersion _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsIsIsoScheme _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsIsSeparatedOfIsClosedImmersion _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsIsomorphismsScheme _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsMonoScheme _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsMonomorphismsScheme _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.spec_map _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.spec_obj _root_.OAI.NumberTheory.Transcendence.Spread.Tower.gamma_map _root_.OAI.NumberTheory.Transcendence.Spread.Tower.gamma_obj
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Points and topology of approximation towers

A good tower is a limit of spectral spaces, hence we can test patch
emptiness on the limit. As an application we show that a jointly
surjective family of fp morphisms spreads to a jointly surjective
family at a finite stage.
-/

section
noncomputable section

open CategoryTheory Limits Filter AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.Tower
open Spectral

universe u

variable {I : Type u} [Preorder I] [OrderTop I] (X : Tower I)


lemma exists_residue {A B : Scheme.{u}} (f : A ⟶ B) (x : A) (y : B)
    (h : f x = y) :
    ∃ a : B.residueField y ⟶ A.residueField x,
      Spec.map a ≫ B.fromSpecResidueField y = A.fromSpecResidueField x ≫ f := by
  subst y
  exact ⟨_, f.SpecMap_residueFieldMap_fromSpecResidueField x⟩

/-- Compatible points of stages lift to the apex. -/
lemma Limiting.points [Stages I] {X : Tower I} (hX : X.Limiting)
    (x : ∀ i : Stage I, X.obj i)
    (hx : ∀ ⦃i j : Stage I⦄ (h : i.val ≤ j.val), X.map h (x j) = x i) :
    ∃ y : X.obj ⊤, ∀ i, X.map le_top y = x i := by
  choose a ha using fun i j h => exists_residue _ _ _ (@hx i j h)
  let b (i : Stage I) := (X.obj i).fromSpecResidueField (x i)
  let F : Stage I ⥤ CommRingCat.{u} := {
    obj i := (X.obj i).residueField (x i)
    map f := a _ _ (leOfHom f)
    map_id i := Spec.map_injective (by rw [← cancel_mono (b i), ha]; simp [b])
    map_comp {i j k} f g := Spec.map_injective (by
      rw [← cancel_mono (b i), ha, Spec.map_comp, Category.assoc, ha,
        ← Category.assoc, ha, Category.assoc, X.map_comp]) }
  have (i : Stage I) : Nontrivial (F.obj i) := inferInstanceAs (Nontrivial ((X.obj i).residueField (x i)))

  have : Nontrivial (colimit F : CommRingCat) :=
    CommRingCat.FilteredColimits.nontrivial (colimit.isColimit F)
  let z : Spec (colimit F) := Classical.ofNonempty
  obtain ⟨f, hf⟩ := hX.exists_lift (fun i => Spec.map (colimit.ι F i) ≫ b i)
    (by
      intro i j h
      rw [← colimit.w F (homOfLE (show i ≤ j from h)), Spec.map_comp,
        Category.assoc, Category.assoc]
      exact congrArg _ (ha i j h).symm)
  refine ⟨f z, fun i => ?_⟩
  rw [← Scheme.Hom.comp_apply, hf, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply (x i) _

abbrev topTower : TopTower (Stage I) where
  obj i := X.obj i
  tip := X.obj ⊤
  step h := ⟨X.map h, (X.map h).continuous⟩
  proj _ := ⟨X.map le_top, (X.map le_top).continuous⟩
  step_refl _ := by ext; simp
  step_trans _ _ := by ext; simp [← Scheme.Hom.comp_apply]
  step_proj _ := by ext; simp [← Scheme.Hom.comp_apply]

variable [Stages I] [X.Good]

lemma spectralLimit : X.topTower.IsSpectralLimit where
  obj i := show SpectralSpace (X.obj i) from .mk
  tip := show SpectralSpace (X.obj ⊤) from .mk
  step h := (X.map h).isSpectralMap
  proj _ := (X.map le_top).isSpectralMap
  points := X.limiting.points
  detect {x y} h := by
    have {i j} (f : i ⟶ j) : IsAffineHom (X.diagram.map f) := Good.affine _
    have B := isBasis_preimage_isAffineOpen X.diagram X.cone X.isLimit
    refine (specializes_iff_subbasis B.eq_generateFrom).mpr ?_
    rintro _ ⟨_, ⟨i, V, -, rfl⟩, rfl⟩
    exact specializes_iff_forall_open.mp (h i.unop) _ V.isOpen

/-- A local-to-global principle for obtaining eventual results on all points.

`P` is a condition on points, open in patch topology and stable under
passage to a later stage. Suppose that for each limit point the condition
holds at its projection at *some* stage. Then it holds globally at all
sufficiently large stages. -/
lemma eventually_forall (P : ∀ i, X.obj i → Prop)
    (hopen : ∀ i, IsPatchClosed {x | ¬P i x})
    (hmono : ∀ ⦃i j⦄ (h : i ≤ j) x, P i (X.map h x) → P j x)
    (h : ∀ y : X.obj ⊤, ∃ i ≠ ⊤, P i (X.map le_top y)) :
    ∀ᶠ i in stages I, ∀ x, P i x := by
  let a := Classical.ofNonempty (α := Stage I)
  obtain ⟨j, -, hj⟩ := X.spectralLimit.detect_empty
    (fun i (_ : a ≤ i) => {x | ¬P i x}) (fun i _ => hopen i)
    (fun _ _ _ e x hx => mt (hmono e x) hx) (by
      intro y hy
      obtain ⟨i, hi, hiy⟩ := h y
      obtain ⟨j, ej, e⟩ := exists_ge_ge a ⟨i,hi⟩
      exact hy j ej (hmono e _ (by
        change P i (X.map e (X.map le_top y))
        rwa [← Scheme.Hom.comp_apply, map_comp]))) le_rfl
  refine (eventually_ge_stages j.property).mono fun i e x => hmono e x ?_
  exact not_not.mp (Set.eq_empty_iff_forall_notMem.mp hj _)

open Topology

lemma patchClosed {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {s : Set A} (hs : IsConstructible s) : IsPatchClosed s := by
  suffices IsPatchClosed s ∧ IsPatchClosed sᶜ from this.1
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact _ ho hr =>
    exact ⟨isPatchClosed_of_isOpen ho hr.isCompact,
      @IsOpen.isClosed_compl A (constructibleTopology A) _
        (hr.isCompact.isOpen_constructibleTopology_of_isOpen ho)⟩
  | union _ _ _ _ ih jh =>
    rw [Set.compl_union]
    exact ⟨ih.1.union jh.1, ih.2.inter jh.2⟩
  | compl _ _ ih =>
    rw [compl_compl]
    exact ih.symm

lemma eventually_forall_cart (P : ∀ i, X.obj i → Prop)
    (hopen : ∀ i, IsPatchClosed {x | ¬P i x})
    (hcart : ∀ ⦃i j⦄ (h : i ≤ j) x, P i (X.map h x) ↔ P j x)
    (h : ∀ y, P ⊤ y) : ∀ᶠ i in stages I, ∀ x, P i x := by
  obtain ⟨i, hi⟩ := exists_stage I
  exact X.eventually_forall P hopen (fun _ _ e x => (hcart e x).mp)
    (fun y => ⟨i,hi,(hcart _ _).mpr (h y)⟩)

variable {X}

lemma eventually_jointly_surjective_of_pullback {α : Sort*}
    {Y : α → I → Scheme.{u}} (f : ∀ a i, Y a i ⟶ X.obj i)
    (hcart : ∀ a ⦃i j⦄ (e : i ≤ j), ∃ u, IsPullback u (f a j) (f a i) (X.map e))
    (hlfp : ∀ a i, LocallyOfFinitePresentation (f a i))
    (hqc : ∀ a i, QuasiCompact (f a i))
    (hc : ∀ x, ∃ a, x ∈ Set.range (f a ⊤)) :
    ∀ᶠ i in stages I, ∀ x, ∃ a, x ∈ Set.range (f a i) := by
  refine X.eventually_forall_cart _ ?_ ?_ hc
  · intro i
    have e : {x | ¬ ∃ a, x ∈ Set.range (f a i)} = ⋂ a, (Set.range (f a i))ᶜ := by ext; simp
    rw [e]
    refine isPatchClosed_iInter fun a => patchClosed ?_
    rw [isConstructible_compl, ← Set.image_univ]
    exact (f a i).isConstructible_image .univ
  · intro i j h x
    refine exists_congr fun a => ?_
    obtain ⟨u, hu⟩ := hcart a h
    have e := Scheme.image_preimage_eq_of_isPullback hu Set.univ
    simp only [Set.preimage_univ, Set.image_univ] at e
    rw [e]; rfl

lemma eventually_jointly_surjective {α : Sort*}
    {Y : α → Tower I} [∀ a, (Y a).Good] (f : ∀ a i, (Y a).obj i ⟶ X.obj i)
    (hcart : ∀ a, (Y a).Cartesian X (f a))
    (hlfp : ∀ a i, LocallyOfFinitePresentation (f a i))
    (hc : ∀ x, ∃ a, x ∈ Set.range (f a ⊤)) :
    ∀ᶠ i in stages I, ∀ x, ∃ a, x ∈ Set.range (f a i) :=
  eventually_jointly_surjective_of_pullback f (fun a _ _ e => ⟨_, hcart a e⟩) hlfp
    (fun _ _ => inferInstance) hc

instance spreads_surjective : Spreads @Surjective where
  eventually := by
    intro _ _ _ _ Y X _ _ f hf hl h
    exact
      (eventually_jointly_surjective (Y := fun _ : Unit => Y)
        (fun _ => f) (fun _ => hf) (fun _ => hl)
        (fun x => ⟨(), (f ⊤).surjective x⟩)).mono fun _ h' =>
          ⟨fun x => (h' x).choose_spec⟩

/-! ## Opens -/

variable (X)

lemma eventually_isAffine (h : IsAffine (X.obj ⊤)) :
    ∀ᶠ i in stages I, IsAffine (X.obj i) := by
  have {i j} (f : i ⟶ j) : IsAffineHom (X.diagram.map f) := Good.affine _
  obtain ⟨i,hi⟩ := Scheme.exists_isAffine_of_isLimit X.diagram X.cone X.isLimit
  change IsAffine (X.obj i.unop) at hi
  exact (eventually_ge_stages i.unop.property).mono fun _ e => isAffine_of_isAffineHom (X.map e)

lemma descends_open (U : (X.obj ⊤).Opens) (h : IsCompact (U : Set (X.obj ⊤))) :
    ∀ᶠ i in stages I, ∃ V : (X.obj i).Opens, IsCompact (V : Set (X.obj i)) ∧
      X.map le_top ⁻¹ᵁ V = U := by
  have {i j} (f : i ⟶ j) : IsAffineHom (X.diagram.map f) := Good.affine _
  obtain ⟨i,V,hV,e⟩ := exists_preimage_eq X.diagram X.cone X.isLimit U h
  exact (eventually_ge_stages i.unop.property).mono fun _ g =>
    ⟨X.map g ⁻¹ᵁ V, QuasiCompact.isCompact_preimage (f := X.map g) _ V.isOpen hV,
      by rw [← Scheme.Hom.comp_preimage, map_comp]; exact e⟩

end OAI.NumberTheory.Transcendence.Spread.Tower
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Limit_Local
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instGoodSpecOfGood _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instIsAffineObjSpec _root_.OAI.NumberTheory.Transcendence.Spread.Tower.instGoodGammaOfStagesOfGood _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.spec_map _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.spec_obj _root_.OAI.NumberTheory.Transcendence.Spread.Tower.gamma_map _root_.OAI.NumberTheory.Transcendence.Spread.Tower.gamma_obj
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Models and local criteria for spreading

Ad hoc definition `DescendsWith P f`: an fp model exists over a finite
stage, satisfying some property `P`. Comparison with a given descent;
if `P` stable under base-change, it suffices to produce *some* such model.

Applications: open immersions spread; affine morphisms spread;
local criteria for spreading; smooth, étale and closed immersion
properties spread by exhibiting *absolute* fp models on affines
(using Mathlib's results on Noetherian descent of smooth algebras).
-/

section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.Tower

universe u
variable {I : Type u} [Preorder I] [OrderTop I] {X S : Tower I}
  {P Q : MorphismProperty Scheme.{u}} {A : Scheme.{u}} {f : A ⟶ S.obj ⊤}

/-- A finite-presentation model with property `P` exists (at all
sufficiently late stages). -/
def DescendsWith (S : Tower I) (P : MorphismProperty Scheme.{u}) (f : A ⟶ S.obj ⊤) : Prop :=
  ∀ᶠ i in stages I, ∃ (B : Scheme.{u}) (g : B ⟶ S.obj i) (a : A ⟶ B),
    IsFP g ∧ IsPullback a f g (S.map le_top) ∧ P g

lemma DescendsWith.weaken (h : S.DescendsWith P f)
    (hle : ∀ {i} {B} (g : B ⟶ S.obj i), IsFP g → P g → Q g) :
    S.DescendsWith Q f :=
  h.mono fun _ ⟨_, _, _, hfp, sq, hp⟩ => ⟨_, _, _, hfp, sq, hle _ hfp hp⟩

/-- Extend a cartesian square along a factorization. -/
lemma pullback_step {B C D E : Scheme.{u}} {g : B ⟶ E} {c : C ⟶ D} {d : D ⟶ E}
    {f : A ⟶ C} {a : A ⟶ B} (sq : IsPullback a f g (c ≫ d)) :
    ∃ b, IsPullback b f (pullback.snd g d) c := by
  obtain ⟨b, e, e'⟩ := (IsPullback.of_hasPullback g d).exists_lift a (f ≫ c)
    (by rw [sq.w, Category.assoc])
  exact ⟨b, IsPullback.of_right (by rw [e]; exact sq) e' (IsPullback.of_hasPullback g d)⟩

lemma DescendsWith.iff_after [Stages I] {i : I} (hi : i ≠ ⊤) :
    S.DescendsWith P f ↔ (S.after hi).DescendsWith P f := eventually_after hi

section
variable [P.IsStableUnderBaseChange]

lemma familyOfSquare [OrderBot I]
    {B : Scheme.{u}} {g : B ⟶ S.obj ⊥} [IsFP g] {a : A ⟶ B}
    (sq : IsPullback a f g (S.map le_top)) (hp : P g) :
    ∃ (X : Tower I) (u : ∀ i, X.obj i ⟶ S.obj i),
      X.Cartesian S u ∧ (∀ i, IsFP (u i)) ∧ (∀ i, P (u i)) ∧ X.obj ⊤ = A ∧ u ⊤ ≍ f := by
  classical
  let Data (i : I) := {p : Σ W : Scheme.{u}, W ⟶ S.obj i //
    ∃ v : p.1 ⟶ B, IsPullback v p.2 g (S.map bot_le)}
  let defaultData (i) : Data i := ⟨⟨_, _⟩, _, IsPullback.of_hasPullback _ _⟩
  let apexData : Data ⊤ := ⟨⟨A, f⟩, a, sq⟩
  let d := Function.update defaultData ⊤ apexData
  choose v hv using fun i => (d i).property
  refine ⟨_, _, (cartesian_const g).ofPullback S.natural_bot hv, ?_, ?_, ?_⟩
  · exact fun i => MorphismProperty.of_isPullback (P := @IsFP) (hv i) inferInstance
  · exact fun i => P.of_isPullback (hv i) hp
  · exact Sigma.mk.inj (congrArg Subtype.val (show d ⊤ = apexData from Function.update_self ..))

/-- Obtain a cartesian family with prescribed generic fiber. -/
lemma DescendsWith.family (h : S.DescendsWith P f) :
    ∀ᶠ i in stages I, ∀ hi : i ≠ ⊤,
      ∃ (X : Tower (After hi)) (u : ∀ j, X.obj j ⟶ (S.after hi).obj j),
      X.Cartesian (S.after hi) u ∧ (∀ j, IsFP (u j)) ∧ (∀ j, P (u j)) ∧
        X.obj ⊤ = A ∧ u ⊤ ≍ f :=
  h.mono fun _ ⟨_, _, _, _, sq, hp⟩ hi => familyOfSquare (S := S.after hi) sq hp

lemma iso_of_heq {B C : Scheme.{u}} {u : A ⟶ C} {v : B ⟶ C}
    (h : B = A) (e : v ≍ u) : ∃ i : A ⟶ B, IsIso i ∧ i ≫ v = u := by
  cases h
  cases e
  exact ⟨𝟙 _, inferInstance, Category.id_comp _⟩

lemma Cartesian.spread_of_model [Stages I] [X.Good] [S.Good]
    {g : ∀ i, X.obj i ⟶ S.obj i} (hg : X.Cartesian S g)
    (hl : ∀ i, LocallyOfFinitePresentation (g i)) (h : S.DescendsWith P (g ⊤)) :
    ∀ᶠ i in stages I, P (g i) := by
  obtain ⟨i, hi, hi'⟩ := h.family.exists_stage
  obtain ⟨Y, u, hu, hfp, hp, e, e'⟩ := hi' hi
  obtain ⟨b, hb, hb'⟩ := iso_of_heq e e'
  have := hu.good hfp
  rw [eventually_after hi]
  filter_upwards [hu.descends_with (fun _ => inferInstance) (hg.after hi) (fun _ => hl _)
    b hb' (@IsIso Scheme _) hb]
  rintro j ⟨a, eq, -, ha⟩
  have sq : IsPullback a (g j.val) (u j) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [eq, Category.comp_id]⟩
  exact P.of_isPullback sq (hp j)

lemma Cartesian.spread_factorization [Stages I] [X.Good] [S.Good] [Spreads Q]
    {g : ∀ i, X.obj i ⟶ S.obj i} (hg : X.Cartesian S g)
    (hl : ∀ i, LocallyOfFinitePresentation (g i))
    (hf : S.DescendsWith P f) {a : X.obj ⊤ ⟶ A} (ha : Q a) (he : a ≫ f = g ⊤) :
    ∀ᶠ i in stages I, ∃ (B : Scheme.{u}) (u : B ⟶ S.obj i) (b : X.obj i ⟶ B)
      (c : A ⟶ B), b ≫ u = g i ∧ IsFP u ∧ P u ∧ Q b ∧
      IsPullback c f u (S.map le_top) ∧ IsPullback (X.map le_top) a b c := by
  obtain ⟨i, hi, hi'⟩ := hf.family.exists_stage
  obtain ⟨Y, u, hu, hfp, hp, rfl, e⟩ := hi' hi
  cases e
  have := hu.good hfp
  exact (eventually_after hi).mpr ((hu.descends_with (fun _ => inferInstance) (hg.after hi)
    (fun _ => hl _) a he Q ha).mono fun j ⟨b, eq, sq, hb⟩ =>
      ⟨_, _, _, _, eq, hfp _, hp _, hb, hu le_top, sq⟩)

end

/-! ## Open immersions -/

variable [Stages I] [S.Good]

lemma descendsWith_open [CompactSpace A] (f : A ⟶ S.obj ⊤) [IsOpenImmersion f] :
    S.DescendsWith @IsOpenImmersion f := by
  refine (S.descends_open f.opensRange (isCompact_range f.continuous)).mono ?_
  rintro i ⟨U, hU, he⟩
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  have hs : Set.range (f ≫ S.map le_top) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change f x ∈ S.map le_top ⁻¹ᵁ U
    rw [he]
    exact ⟨x, rfl⟩
  refine ⟨_, U.ι, IsOpenImmersion.lift _ _ hs, .mk, ?_, inferInstance⟩
  exact IsOpenImmersion.isPullback _ _ _ _ (IsOpenImmersion.lift_fac ..).symm
    ((congrArg _ U.opensRange_ι).trans he)

instance instSpreadsIsOpenImmersion : Spreads @IsOpenImmersion where
  eventually hf hl _ := hf.spread_of_model hl (descendsWith_open _)

lemma immersion_fp_factorization [CompactSpace A]
    {B : Scheme.{u}} [QuasiSeparatedSpace B] (a : A ⟶ B) [IsImmersion a] :
    ∃ (C : Scheme.{u}) (b : A ⟶ C) (c : C ⟶ B), CompactSpace C ∧
      IsClosedImmersion b ∧ IsOpenImmersion c ∧ b ≫ c = a := by
  obtain ⟨D, d, e, hd, he, rfl⟩ := IsImmersion.isImmersion_iff_exists.mp (inferInstance : IsImmersion a)
  have := quasiSeparatedSpace_of_quasiSeparated e
  obtain ⟨s, hs, ho, h, -⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (isCompact_range d.continuous) isOpen_univ (Set.subset_univ _)
  let U : D.Opens := ⟨s, ho⟩
  have h' : Set.range d ⊆ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact h
  let b := IsOpenImmersion.lift _ _ h'
  have eq : b ≫ U.ι = d := IsOpenImmersion.lift_fac ..
  have : IsClosedImmersion (b ≫ U.ι) := eq.symm ▸ hd
  exact ⟨_, b, U.ι ≫ e, isCompact_iff_compactSpace.mp hs, IsClosedImmersion.of_comp _ U.ι,
    inferInstance, by rw [← Category.assoc, eq]⟩

instance instSpreadsIsImmersionOfIsClosedImmersion [Spreads @IsClosedImmersion.{u}] : Spreads @IsImmersion.{u} where
  eventually := by
    intro _ _ _ _ _ _ _ _ f hf hl _
    obtain ⟨C, b, c, _, hb, hc, eq⟩ := immersion_fp_factorization (f ⊤)
    filter_upwards [hf.spread_factorization hl (descendsWith_open c) (Q := @IsClosedImmersion) hb eq]
    rintro i ⟨_, _, _, _, e, _, _, _, _⟩
    rw [← e]
    infer_instance

/-! ## Restriction to opens -/

section
omit [OrderTop I] [Stages I] [S.Good]

/-- Compatible family of opens of a tower. -/
def OpenFamily (S : Tower I) (U : ∀ i, (S.obj i).Opens) : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j), S.map h ⁻¹ᵁ U i = U j

lemma openFamily_bot [OrderBot I] (S : Tower I) (U : (S.obj ⊥).Opens) :
    S.OpenFamily (fun _ => S.map bot_le ⁻¹ᵁ U) :=
  fun _ _ _ => by rw [← Scheme.Hom.comp_preimage, map_comp]

variable {U : ∀ i, (S.obj i).Opens} {V : ∀ i, (X.obj i).Opens}
  {g : ∀ i, X.obj i ⟶ S.obj i}

namespace OpenFamily
variable (hU : S.OpenFamily U)
include hU

lemma preimage (hg : X.Natural S g) : X.OpenFamily (fun i => g i ⁻¹ᵁ U i) :=
  fun _ _ e => by rw [← Scheme.Hom.comp_preimage, hg e, Scheme.Hom.comp_preimage, hU e]

/-- Restrict tower to open family. -/
@[implicit_reducible] def tower : Tower I where
  obj i := U i
  map h := (S.map h).resLE _ _ (hU h).ge
  map_refl i := by
    rw [← cancel_mono (U i).ι, Scheme.Hom.resLE_comp_ι, map_refl]
    simp
  map_comp {i _ _} _ _ := by
    rw [← cancel_mono (U i).ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
      ← Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
      Category.assoc, map_comp]

lemma cartesian : hU.tower.Cartesian S (fun i => (U i).ι) :=
  fun _ _ h => IsOpenImmersion.isPullback _ _ _ _ (Scheme.Hom.resLE_comp_ι ..).symm
    (by rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, hU h])

end OpenFamily

lemma Cartesian.of_openFamily (hg : X.Cartesian S g)
    (hU : S.OpenFamily U) (hV : X.OpenFamily V) {a : ∀ i, (V i : Scheme) ⟶ (U i : Scheme)}
    (ha : ∀ i, a i ≫ (U i).ι = (V i).ι ≫ g i) :
    hV.tower.Cartesian hU.tower a := by
  refine Natural.cartesian_of_comp_eq ?_ hU.cartesian (hV.cartesian.comp hg) ha
  intro i j h
  rw [← cancel_mono (U i).ι, Category.assoc, ha, hV.cartesian.w_assoc, hg.w,
    Category.assoc, hU.cartesian.w, ← Category.assoc (a j), ha, Category.assoc]

lemma Cartesian.restrict (hg : X.Cartesian S g) (hU : S.OpenFamily U) :
    (hU.preimage hg.natural).tower.Cartesian hU.tower (fun i => g i ∣_ U i) :=
  hg.of_openFamily _ _ fun _ => (isPullback_morphismRestrict ..).w

end

omit [Stages I] in
lemma exists_affine_cover [OrderBot I] :
    ∃ (J : Type u) (_ : Finite J) (U : J → ∀ i, (S.obj i).Opens),
      (∀ j, S.OpenFamily (U j)) ∧ (∀ j i, IsAffineOpen (U j i)) ∧
      (∀ i, ⨆ j, U j i = (⊤ : (S.obj i).Opens)) := by
  let 𝒰 := (S.obj ⊥).affineCover.finiteSubcover
  exact ⟨_, inferInstance, _, fun j => S.openFamily_bot (𝒰.f j).opensRange,
    fun j i => (isAffineOpen_opensRange _).preimage _,
    fun i => by rw [← Scheme.Hom.preimage_iSup, 𝒰.iSup_opensRange]; rfl⟩

lemma OpenFamily.good {U : ∀ i, (S.obj i).Opens} (hU : S.OpenFamily U)
    (hc : ∀ i, IsCompact (U i : Set (S.obj i))) : hU.tower.Good := by
  exact hU.cartesian.good fun i => by
    let : CompactSpace (U i).toScheme := isCompact_iff_compactSpace.mp (hc i)
    let : QuasiCompact (U i).ι := quasiCompact_of_compactSpace _
    exact .mk

/-! ## Local criteria -/

set_option backward.isDefEq.respectTransparency.types false in
/-- For properties local on target we may assume all targets affine. -/
lemma spreads_of_target [IsZariskiLocalAtTarget P]
    (h : ∀ {I : Type u} [Preorder I] [OrderTop I] [Stages I] [OrderBot I]
      {X S : Tower I} [X.Good] [S.Good] {g : ∀ i, X.obj i ⟶ S.obj i},
      X.Cartesian S g → (∀ i, IsFP (g i)) → P (g ⊤) → (∀ i, IsAffine (S.obj i)) →
      ∀ᶠ i in stages I, P (g i)) :
    Spreads P where
  eventually := by
    intro J _ _ _ Y T _ _ g hg hl hp
    obtain ⟨j, hj⟩ := exists_stage J
    obtain ⟨K, _, U, hU, ha, hc⟩ := exists_affine_cover (S := T.after hj)
    have (i : J) : IsFP (g i) := .mk
    rw [eventually_after hj]
    let f (i : After hj) : (Y.after hj).obj i ⟶ (T.after hj).obj i := g i.val
    suffices ∀ᶠ i in stages (After hj), ∀ k, P (f i ∣_ U k i) from
      this.mono fun i => IsZariskiLocalAtTarget.of_iSup_eq_top _ (hc i)
    rw [eventually_all]
    intro k
    have hcart := (hg.after hj).restrict (hU k)
    have hfp (i : After hj) : IsFP (f i ∣_ U k i) :=
      IsZariskiLocalAtTarget.restrict (P := @IsFP) inferInstance _
    have := (hU k).good (fun i => (ha k i).isCompact)
    have := hcart.good hfp
    exact h hcart hfp (IsZariskiLocalAtTarget.restrict hp _) (ha k)

/-- For properties local on both source and target we may assume
both source and target affine. -/
lemma spreads_of_source [IsZariskiLocalAtTarget P] [IsZariskiLocalAtSource P]
    (h : ∀ {I : Type u} [Preorder I] [OrderTop I] [Stages I] [OrderBot I]
      {X S : Tower I} [X.Good] [S.Good] {g : ∀ i, X.obj i ⟶ S.obj i},
      X.Cartesian S g → (∀ i, IsFP (g i)) → P (g ⊤) →
      (∀ i, IsAffine (X.obj i)) → (∀ i, IsAffine (S.obj i)) →
      ∀ᶠ i in stages I, P (g i)) :
    Spreads P := by
  apply spreads_of_target
  intro J _ _ _ _ Y T _ _ g hg hl hp ht
  obtain ⟨K, _, U, hU, ha, hc⟩ := exists_affine_cover (S := Y)
  suffices ∀ᶠ i in stages J, ∀ k, P ((U k i).ι ≫ g i) from
    this.mono fun i => IsZariskiLocalAtSource.of_iSup_eq_top _ (hc i)
  rw [eventually_all]
  intro k
  have (i : J) : IsAffine (U k i) := ha k i
  have (i : J) : IsFP (U k i).ι := .mk
  have := (hU k).good (fun i => (ha k i).isCompact)
  exact h ((hU k).cartesian.comp hg) (fun _ => inferInstance)
    (IsZariskiLocalAtSource.comp hp _) (ha k) ht

set_option backward.isDefEq.respectTransparency.types false in
instance : Spreads @IsAffineHom := spreads_of_target (by
  intro _ _ _ _ _ Y T _ _ g _ _ hp ht
  exact (Y.eventually_isAffine (isAffine_of_isAffineHom (g ⊤))).mono fun _ _ =>
    isAffineHom_of_isAffine _)

/-! ## Fixed models -/

lemma descends_abs {B : Scheme.{u}} [LocallyOfFinitePresentation (terminal.from B)]
    (b : S.obj ⊤ ⟶ B) :
    ∀ᶠ i in stages I, ∃ c : S.obj i ⟶ B, S.map le_top ≫ c = b :=
  let ⟨_, hi⟩ := exists_stage I
  (S.descends_map hi (terminal.from B) (terminal.from _) b (terminal.hom_ext ..)).mono
    fun _ ⟨_, _, hc, _⟩ => ⟨_, hc⟩

lemma DescendsWith.of_fixed [P.IsStableUnderBaseChange]
    {B C : Scheme.{u}} [LocallyOfFinitePresentation (terminal.from C)] {g : B ⟶ C}
    [IsFP g] {a : A ⟶ B} {b : S.obj ⊤ ⟶ C} (sq : IsPullback a f g b) (hp : P g) :
    S.DescendsWith P f := by
  refine (descends_abs b).mono ?_
  rintro i ⟨c, rfl⟩
  obtain ⟨_, hs⟩ := pullback_step sq
  exact ⟨_, _, _, inferInstance, hs, P.pullback_snd _ _ hp⟩

lemma isFP_spec_finiteType (R : Type u) [CommRing R] [Algebra ℤ R] [Algebra.FiniteType ℤ R] :
    IsFP (terminal.from (Spec (.of R))) := by
  let g := (algebraMap ℤ R).comp ULift.ringEquiv.{0, u}.toRingHom
  have hg : g.FinitePresentation :=
    (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)).comp
        (.of_bijective ULift.ringEquiv.bijective)
  have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom g)) :=
    HasRingHomProperty.Spec_iff.mpr hg
  let hiso := specULiftZIsTerminal.{u}.uniqueUpToIso terminalIsTerminal
  rw [terminal.hom_ext (terminal.from _) (Spec.map (CommRingCat.ofHom g) ≫ hiso.hom)]
  exact .mk

/-- Property of admitting a model over an absolute fp base. -/
def fixedModel (P : MorphismProperty Scheme.{u}) : MorphismProperty Scheme.{u} :=
  fun _ _ f => ∃ (B C : Scheme.{u}) (g : B ⟶ C) (a : _ ⟶ B) (b : _ ⟶ C),
    IsPullback a f g b ∧ IsFP g ∧ IsFP (terminal.from C) ∧ P g

lemma fixedModel_descendsWith [P.IsStableUnderBaseChange] (h : fixedModel P f) :
    S.DescendsWith P f := by
  obtain ⟨_, _, _, _, _, sq, _, _, hp⟩ := h
  exact .of_fixed sq hp

instance instIsStableUnderBaseChangeSchemeFixedModel : (fixedModel P).IsStableUnderBaseChange where
  of_isPullback := by
    rintro _ _ _ _ _ _ _ _ sq ⟨_, _, _, _, _, hs, h⟩
    exact ⟨_, _, _, _, _, sq.paste_horiz hs, h⟩

open scoped TensorProduct
local notation "sp[" R "," B "]" => Spec.map (CommRingCat.ofHom (algebraMap R B))

lemma fixedModel_tensor {R B R₀ B₀ : Type u} [CommRing R] [CommRing B] [CommRing R₀]
    [CommRing B₀] [Algebra R B] [Algebra R₀ B₀] [Algebra R₀ R] [Algebra ℤ R₀] [Algebra.FiniteType ℤ R₀]
    [Algebra.FinitePresentation R₀ B₀] (e : R ⊗[R₀] B₀ ≃ₐ[R] B)
    (hp : P sp[R₀, B₀]) : fixedModel P sp[R, B] := by
  have : LocallyOfFinitePresentation sp[R₀, B₀] :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  let g := Spec.map e.toRingEquiv.toCommRingCatIso.hom
  have sq : IsPullback (g ≫ (pullbackSpecIso R₀ R B₀).inv) sp[R, B]
      (pullback.fst _ _) (𝟙 _) := by
    apply IsPullback.of_horiz_isIso
    constructor
    dsimp only [g]
    rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp, Category.comp_id]
    congr 1
    ext r
    exact e.commutes r
  exact ⟨_, _, _, _, _, sq.paste_horiz (.flip (.of_hasPullback _ _)), .mk, isFP_spec_finiteType _, hp⟩

lemma fixedModel_affine [P.IsStableUnderBaseChange]
    (h : ∀ (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
      [Algebra.FinitePresentation R B], P sp[R, B] → fixedModel P sp[R, B])
    {Y : Scheme.{u}} [IsAffine A] [IsAffine Y] (g : A ⟶ Y)
    [LocallyOfFinitePresentation g] (hp : P g) : fixedModel P g := by
  let := g.appTop.hom.toAlgebra
  have : Algebra.FinitePresentation Γ(Y, ⊤) Γ(A, ⊤) :=
    HasRingHomProperty.iff_of_isAffine.mp (inferInstance : LocallyOfFinitePresentation g)
  have sq : IsPullback A.isoSpec.hom g (Spec.map g.appTop) Y.isoSpec.hom :=
    .of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality g⟩
  have sq' : IsPullback A.isoSpec.inv (Spec.map g.appTop) g Y.isoSpec.inv :=
    .of_horiz_isIso ⟨by rw [Iso.inv_comp_eq, ← Category.assoc, sq.w, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]⟩
  exact (fixedModel P).of_isPullback sq
    (h Γ(Y, ⊤) Γ(A, ⊤) (P.of_isPullback sq' hp))

lemma fixedModel_top_affine {Y : Scheme.{u}} [IsAffine A] [IsAffine Y] (g : A ⟶ Y)
    [LocallyOfFinitePresentation g] : fixedModel ⊤ g := by
  refine fixedModel_affine ?_ g trivial
  intro R B _ _ _ _ _
  let p := Algebra.Presentation.ofFinitePresentation R B
  exact fixedModel_tensor (p.tensorModelOfHasCoeffsEquiv p.Core) trivial

lemma fixedModel_smooth_affine {Y : Scheme.{u}} [IsAffine A] [IsAffine Y] (g : A ⟶ Y)
    [Smooth g] : fixedModel @Smooth g := by
  refine fixedModel_affine ?_ g inferInstance
  intro R B _ _ _ _ hp
  have : Algebra.Smooth R B := RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hp)
  obtain ⟨R₀, B₀, _, _, h, _, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ R B
  have : Algebra.FiniteType ℤ R₀ := (R₀.fg_iff_finiteType).mp h
  exact fixedModel_tensor e.symm (HasRingHomProperty.Spec_iff.mpr
    (RingHom.smooth_algebraMap.mpr inferInstance))

set_option backward.isDefEq.respectTransparency.types false in
instance : Spreads @Smooth := spreads_of_source (by
  intro _ _ _ _ _ _ _ _ _ _ hg hl hp _ _
  exact hg.spread_of_model (fun _ => inferInstance)
    (fixedModel_descendsWith (fixedModel_smooth_affine _)))

lemma fixedModel_etale_affine {Y : Scheme.{u}} [IsAffine A] [IsAffine Y] (g : A ⟶ Y)
    [Etale g] : fixedModel @Etale g := by
  refine fixedModel_affine ?_ g inferInstance
  intro R B _ _ _ _ hp
  have : Algebra.Etale R B := RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hp)
  obtain ⟨R₀, B₀, _, _, h, _, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg ℤ R B
  have : Algebra.FiniteType ℤ R₀ := (R₀.fg_iff_finiteType).mp h
  exact fixedModel_tensor e.symm (HasRingHomProperty.Spec_iff.mpr
    (RingHom.etale_algebraMap.mpr inferInstance))

set_option backward.isDefEq.respectTransparency.types false in
instance : Spreads @Etale := spreads_of_source (by
  intro _ _ _ _ _ _ _ _ _ _ hg hl hp _ _
  exact hg.spread_of_model (fun _ => inferInstance)
    (fixedModel_descendsWith (fixedModel_etale_affine _)))

lemma fixedModel_spec_closed (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.FinitePresentation R B] (h : Function.Surjective (algebraMap R B)) :
    fixedModel @IsClosedImmersion sp[R, B] := by
  -- Choose a finite presentation with no variables, to ensure
  -- surjectivity also on the model.
  let g := Algebra.Generators.ofSurjectiveAlgebraMap.{0} h
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (g.fg_ker_of_finitePresentation R B)
  let p := Algebra.Presentation.mk g s hs
  refine fixedModel_tensor (p.tensorModelOfHasCoeffsEquiv p.Core)
    (IsClosedImmersion.spec_of_surjective _ ?_)
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, rfl⟩ := MvPolynomial.C_surjective _ y
  exact ⟨a, rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma fixedModel_closed_affine {Y : Scheme.{u}} [IsAffine Y] (g : A ⟶ Y)
    [LocallyOfFinitePresentation g] [IsClosedImmersion g] :
    fixedModel @IsClosedImmersion g := by
  obtain ⟨_, h⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine g
  let := g.appTop.hom.toAlgebra
  have : Algebra.FinitePresentation Γ(Y, ⊤) Γ(A, ⊤) :=
    HasRingHomProperty.iff_of_isAffine.mp (inferInstance : LocallyOfFinitePresentation g)
  exact (fixedModel @IsClosedImmersion).of_isPullback
    (.of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality g⟩) (fixedModel_spec_closed _ _ h)

instance instSpreadsIsClosedImmersion : Spreads @IsClosedImmersion := spreads_of_target (by
  intro _ _ _ _ _ _ _ _ _ _ hg hl hp _
  exact hg.spread_of_model (fun _ => inferInstance)
    (fixedModel_descendsWith (fixedModel_closed_affine _)))

lemma basicFacts_of_approximation [Approximation.{u}] : BasicFacts.{u} := by
  constructor <;> infer_instance

end OAI.NumberTheory.Transcendence.Spread.Tower
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Limit_Approximation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instGoodSpecOfGood _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instIsAffineObjSpec _root_.OAI.NumberTheory.Transcendence.Spread.Tower.instGoodGammaOfStagesOfGood _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Descent of finitely presented schemes by binary gluing

We record the basic facts on gluing two schemes along an open
subscheme, using Mathlib's gluing theory. Then if `X = Y ∪ Z`
over the apex is fp as are its two opens, and both opens descend to
a finite stage, so does `X`: descend the common open and glue.

This yields descent of every fp scheme, by induction on the size
of an affine cover.
-/

section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread

universe u

variable {U X Y Z W : Scheme.{u}}

/-- `Z` is covered by two opens with intersection `U`. -/
structure OpenPair (a : U ⟶ X) (b : U ⟶ Y) (j : X ⟶ Z) (k : Y ⟶ Z) : Prop where
  sq : IsPullback a b j k
  left : IsOpenImmersion j
  right : IsOpenImmersion k
  covers (z : Z) : z ∈ Set.range j ∨ z ∈ Set.range k

namespace OpenPair
variable {a : U ⟶ X} {b : U ⟶ Y} {j : X ⟶ Z} {k : Y ⟶ Z} (h : OpenPair a b j k)
include h

lemma flip : OpenPair b a k j :=
  ⟨h.sq.flip, h.right, h.left, fun z => (h.covers z).symm⟩

lemma open_a : IsOpenImmersion a :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.sq.flip h.right

@[implicit_reducible] def cover : Z.OpenCover where
  I₀ := Bool
  X := Bool.rec X Y
  f := Bool.rec j k
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun z => (h.covers z).elim (fun hz => ⟨false, hz⟩) (fun hz => ⟨true, hz⟩), ?_⟩
    exact Bool.rec h.left h.right

lemma compatible {f : X ⟶ W} {g : Y ⟶ W} (e : a ≫ f = b ≫ g) :
    pullback.fst j k ≫ f = pullback.snd j k ≫ g := by
  obtain ⟨m, hm, hm'⟩ := h.sq.exists_lift _ _ (pullback.condition (f := j) (g := k))
  rw [← hm, ← hm', Category.assoc, Category.assoc, e]

omit h in
lemma compatible_self (j : X ⟶ Z) (hj : IsOpenImmersion j) (f : X ⟶ W) :
    pullback.fst j j ≫ f = pullback.snd j j ≫ f :=
  congrArg (· ≫ f) ((cancel_mono j).mp pullback.condition)

lemma pushout : IsPushout a b j k := by
  refine .mk' h.sq.w (fun _ _ _ e e' => h.cover.hom_ext _ _ (Bool.rec e e')) ?_
  intro T f g e
  let u : ∀ i, h.cover.X i ⟶ T := Bool.rec f g
  have hu (i i') : pullback.fst (h.cover.f i) (h.cover.f i') ≫ u i =
      pullback.snd _ _ ≫ u i' := by
    cases i <;> cases i'
    · exact compatible_self _ h.left f
    · exact h.compatible e
    · exact h.flip.compatible e.symm
    · exact compatible_self _ h.right g
  exact ⟨_, h.cover.ι_glueMorphisms u hu false, h.cover.ι_glueMorphisms u hu true⟩

lemma qc_left [QuasiCompact b] : QuasiCompact j := by
  have := h.left
  let : IsZariskiLocalAtTarget (@QuasiCompact.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  apply IsZariskiLocalAtTarget.of_openCover (P := @QuasiCompact) h.cover
  intro i; cases i
  · change QuasiCompact (pullback.snd j j)
    infer_instance
  · change QuasiCompact (pullback.snd j k)
    rw [← h.sq.isoPullback_inv_snd]
    infer_instance

lemma isCompact {s : Set Z} (hj : IsCompact (j ⁻¹' s)) (hk : IsCompact (k ⁻¹' s)) :
    IsCompact s := by
  have hu : Set.range j ∪ Set.range k = Set.univ := Set.eq_univ_of_forall h.covers
  have hv := (hj.image j.continuous).union (hk.image k.continuous)
  rwa [Set.image_preimage_eq_inter_range, Set.image_preimage_eq_inter_range,
    ← Set.inter_union_distrib_left, hu, Set.inter_univ] at hv

lemma compactSpace [CompactSpace X] [CompactSpace Y] : CompactSpace Z :=
  ⟨h.isCompact isCompact_univ isCompact_univ⟩

lemma quasiSeparatedSpace [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y]
    [QuasiCompact a] [QuasiCompact b] : QuasiSeparatedSpace Z := by
  have := h.qc_left
  have := h.flip.qc_left
  refine ⟨fun A B ha hca hb hcb => ?_⟩
  have H {T : Scheme.{u}} [QuasiSeparatedSpace T] (u : T ⟶ Z) [QuasiCompact u] :
      IsCompact (u ⁻¹' (A ∩ B)) :=
    (QuasiCompact.isCompact_preimage _ ha hca).inter_of_isOpen
      (QuasiCompact.isCompact_preimage _ hb hcb) (ha.preimage u.continuous) (hb.preimage u.continuous)
  exact h.isCompact (H j) (H k)

lemma isFP [CompactSpace W] [QuasiSeparatedSpace W] [CompactSpace U]
    (f : Z ⟶ W) (hj : IsFP (j ≫ f)) (hk : IsFP (k ≫ f)) : IsFP f := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace (j ≫ f)).mp inferInstance
  have : CompactSpace Y := (quasiCompact_iff_compactSpace (k ≫ f)).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated (j ≫ f)
  have := quasiSeparatedSpace_of_quasiSeparated (k ≫ f)
  have := h.compactSpace
  have := h.quasiSeparatedSpace
  let : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  have : LocallyOfFinitePresentation f :=
    IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFinitePresentation) h.cover
      (Bool.rec hj.toLocallyOfFinitePresentation hk.toLocallyOfFinitePresentation)
  exact .mk

variable {U' X' Y' Z' W' : Scheme.{u}}
  {a' : U' ⟶ X'} {b' : U' ⟶ Y'} {j' : X' ⟶ Z'} {k' : Y' ⟶ Z'}
  {u : U' ⟶ U} {x : X' ⟶ X} {y : Y' ⟶ Y} {z : Z' ⟶ Z} {s : W' ⟶ W}

lemma pull (hj : IsPullback x j' j z) (hk : IsPullback y k' k z)
    (ha : IsPullback u a' a x) (hb : u ≫ b = b' ≫ y)
    (e : a' ≫ j' = b' ≫ k') :
    OpenPair a' b' j' k' where
  sq := by
    refine (IsPullback.of_right ?_ e.symm hk).flip
    rw [← hb, ← hj.w]
    exact ha.paste_horiz h.sq.flip
  left := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hj h.left
  right := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hk h.right
  covers t := by
    have e₁ := Scheme.image_preimage_eq_of_isPullback hj Set.univ
    have e₂ := Scheme.image_preimage_eq_of_isPullback hk Set.univ
    simp only [Set.preimage_univ, Set.image_univ] at e₁ e₂
    rw [e₁, e₂]
    exact h.covers _

lemma cartesian_glue (h' : OpenPair a' b' j' k') {f : Z ⟶ W} {f' : Z' ⟶ W'}
    (hj : IsPullback x (j' ≫ f') (j ≫ f) s)
    (hk : IsPullback y (k' ≫ f') (k ≫ f) s)
    (ha : IsPullback u a' a x) (hb : u ≫ b = b' ≫ y) :
    ∃ z, IsPullback z f' f s ∧ j' ≫ z = x ≫ j ∧ k' ≫ z = y ≫ k := by
  have sq := IsPullback.of_hasPullback f s
  obtain ⟨ι, ιl, ιr⟩ := sq.exists_lift (x ≫ j) _ ((Category.assoc ..).trans hj.w)
  obtain ⟨κ, κl, κr⟩ := sq.exists_lift (y ≫ k) _ ((Category.assoc ..).trans hk.w)
  have pair : OpenPair a' b' ι κ := by
    refine h.pull (.of_bot ?_ ιl.symm sq) (.of_bot ?_ κl.symm sq) ha hb ?_
    · rw [ιr]
      exact hj
    · rw [κr]
      exact hk
    · apply sq.hom_ext
      · rw [Category.assoc, ιl, Category.assoc, κl,
          ← Category.assoc, ← ha.w, Category.assoc, h.sq.w, ← Category.assoc, hb, Category.assoc]
      · rw [Category.assoc, ιr, Category.assoc, κr, h'.sq.w_assoc]
  let i := IsPushout.isoIsPushout _ _ h'.pushout pair.pushout
  have ej : j' ≫ i.hom = ι := IsPushout.inl_isoIsPushout_hom ..
  have ek : k' ≫ i.hom = κ := IsPushout.inr_isoIsPushout_hom ..
  have hi : IsPullback i.hom f' (pullback.snd f s) (𝟙 _) :=
    .of_horiz_isIso ⟨by
      rw [Category.comp_id]
      apply h'.pushout.hom_ext
      · rw [← Category.assoc, ej, ιr]
      · rw [← Category.assoc, ek, κr]⟩
  have hc := hi.paste_horiz sq
  rw [Category.id_comp] at hc
  exact ⟨_, hc, by rw [← Category.assoc, ej, ιl], by rw [← Category.assoc, ek, κl]⟩

omit h in
lemma of_pushout (a : U ⟶ X) (b : U ⟶ Y) [IsOpenImmersion a] [IsOpenImmersion b] :
    OpenPair a b (pushout.inl a b) (pushout.inr a b) := by
  have hj : IsOpenImmersion (pushout.inl a b) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.left))
  have hk : IsOpenImmersion (pushout.inr a b) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.right))
  refine ⟨IsOpenImmersion.isPullback _ _ _ _ pushout.condition.symm ?_, hj, hk, ?_⟩
  · ext y
    change pushout.inr a b y ∈ Set.range (pushout.inl a b) ↔ y ∈ Set.range b
    constructor
    · rintro ⟨x, e⟩
      obtain ⟨k, f, g, t, -, ht⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (span a b) (i := .left) (j := .right)).mp e
      cases g
      · cases f
      · exact ⟨t, ht⟩
    · rintro ⟨t, rfl⟩
      exact ⟨a t, by rw [← Scheme.Hom.comp_apply, pushout.condition, Scheme.Hom.comp_apply]⟩
  · intro z
    obtain ⟨i, t, e⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span a b) z
    rcases i with (_ | (_ | _))
    · rw [← colimit.w _ WalkingSpan.Hom.fst, Scheme.Hom.comp_apply] at e
      exact Or.inl ⟨_, e⟩
    · exact Or.inl ⟨_, e⟩
    · exact Or.inr ⟨_, e⟩

end OpenPair

namespace Tower

variable {I : Type u} [Preorder I] [OrderTop I] [Stages I]
  {S : Tower I} [S.Good]

omit [Stages I] [S.Good] in
lemma DescendsWith.comp_cartesian {T : Tower I} {f : X ⟶ T.obj ⊤} (hf : T.DescendsWith ⊤ f)
    {g : ∀ i, T.obj i ⟶ S.obj i} (hg : T.Cartesian S g) (hl : ∀ i, IsFP (g i)) :
    S.DescendsWith ⊤ (f ≫ g ⊤) :=
  hf.mono fun _ ⟨_, _, _, _, sq, _⟩ => ⟨_, _, _, inferInstance, sq.paste_vert (hg le_top), trivial⟩

lemma DescendsWith.precomp_open {f : Y ⟶ S.obj ⊤} (hf : S.DescendsWith ⊤ f)
    (a : X ⟶ Y) [IsOpenImmersion a] [CompactSpace X] :
    S.DescendsWith ⊤ (a ≫ f) := by
  obtain ⟨i, hi, hi'⟩ := hf.family.exists_stage
  obtain ⟨T, g, hg, hl, -, rfl, e⟩ := hi' hi
  cases e
  have := hg.good hl
  exact (DescendsWith.iff_after hi).mpr
    (((descendsWith_open a).weaken (fun _ _ _ => trivial)).comp_cartesian hg hl)

lemma descendsWith_glue [CompactSpace U]
    {a : U ⟶ X} {b : U ⟶ Y} {j : X ⟶ Z} {k : Y ⟶ Z} (h : OpenPair a b j k)
    {f : Z ⟶ S.obj ⊤} (hj : S.DescendsWith ⊤ (j ≫ f)) (hk : S.DescendsWith ⊤ (k ≫ f)) :
    S.DescendsWith ⊤ f := by
  -- Descend U to get a cartesian family over a tail.
  have := h.open_a
  obtain ⟨i, hi, hi'⟩ := (hj.precomp_open a).family.exists_stage
  obtain ⟨T, g, hg, hl, -, rfl, e₀⟩ := hi' hi
  have ea : a ≫ j ≫ f = g ⊤ := (eq_of_heq e₀).symm
  have eb : b ≫ k ≫ f = g ⊤ := (h.sq.w_assoc f).symm.trans ea
  have := hg.good hl
  apply (DescendsWith.iff_after hi).mpr
  unfold DescendsWith
  -- Spread the two factorizations separately.
  filter_upwards [hg.spread_factorization (fun _ => inferInstance)
      ((DescendsWith.iff_after hi).mp hj) (Q := @IsOpenImmersion) h.open_a ea,
    hg.spread_factorization (fun _ => inferInstance)
      ((DescendsWith.iff_after hi).mp hk) (Q := @IsOpenImmersion) h.flip.open_a eb]
  rintro m ⟨_, f₁, a₁, x, e₁, hf₁, -, _, sq₁, sqa⟩ ⟨_, f₂, b₁, y, e₂, hf₂, -, _, sq₂, sqb⟩
  -- Glue at stage m by open pushout.
  have pair := OpenPair.of_pushout a₁ b₁
  obtain ⟨f₀, rfl, rfl⟩ := pair.pushout.exists_desc f₁ f₂ (e₁.trans e₂.symm)
  obtain ⟨_, sq, -⟩ := pair.cartesian_glue h sq₁ sq₂ sqa sqb.w
  exact ⟨_, _, _, pair.isFP _ hf₁ hf₂, sq, trivial⟩

omit [S.Good] in
lemma DescendsWith.isFP {P : MorphismProperty Scheme.{u}} {f : X ⟶ S.obj ⊤}
    (hf : S.DescendsWith P f) : IsFP f := by
  obtain ⟨_, _, _, _, _, sq, _⟩ := Filter.Eventually.exists hf
  exact MorphismProperty.of_isPullback (P := @IsFP) sq inferInstance

lemma DescendsWith.compactSpace {P : MorphismProperty Scheme.{u}} {f : X ⟶ S.obj ⊤}
    (hf : S.DescendsWith P f) : CompactSpace X := by
  have := hf.isFP
  exact QuasiCompact.compactSpace_of_compactSpace f

lemma descendsWith_sup [QuasiSeparatedSpace X] (f : X ⟶ S.obj ⊤)
    (V W : X.Opens) (hv : S.DescendsWith ⊤ (V.ι ≫ f)) (hw : S.DescendsWith ⊤ (W.ι ≫ f)) :
    S.DescendsWith ⊤ ((V ⊔ W).ι ≫ f) := by
  have e : V ≤ V ⊔ W := le_sup_left
  have e' : W ≤ V ⊔ W := le_sup_right
  let j := X.homOfLE e
  let k := X.homOfLE e'
  have pair : OpenPair (pullback.fst j k) (pullback.snd j k) (X.homOfLE e) (X.homOfLE e') := by
    refine ⟨.of_hasPullback _ _, inferInstance, inferInstance, ?_⟩
    intro z
    change z ∈ (X.homOfLE e).opensRange ∨ z ∈ (X.homOfLE e').opensRange
    rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE]
    exact z.2
  have := hv.compactSpace
  have := hw.compactSpace
  have := quasiSeparatedSpace_of_quasiSeparated (V ⊔ W).ι
  have := QuasiCompact.compactSpace_of_compactSpace
    (pullback.fst (X.homOfLE e) (X.homOfLE e'))
  exact descendsWith_glue pair
    (by rw [Scheme.homOfLE_ι_assoc]; exact hv)
    (by rw [Scheme.homOfLE_ι_assoc]; exact hw)

/-- Local criterion using the preimages of affine opens under a map. -/
lemma descendsWith_of_affineCover [QuasiSeparatedSpace X] [CompactSpace W]
    (f : X ⟶ S.obj ⊤) (g : X ⟶ W)
    (h : ∀ V : W.Opens, IsAffineOpen V → S.DescendsWith ⊤ ((g ⁻¹ᵁ V).ι ≫ f)) :
    S.DescendsWith ⊤ f := by
  have claim (V : W.Opens) (hc : IsCompact (V : Set W)) :
      S.DescendsWith ⊤ ((g ⁻¹ᵁ V).ι ≫ f) := by
    refine compact_open_induction_on V hc (h _ (isAffineOpen_bot _)) ?_
    intro U _ A hu
    rw [Scheme.Hom.preimage_sup]
    exact descendsWith_sup _ _ _ hu (h A A.2)
  have ht := claim ⊤ isCompact_univ
  rw [Scheme.Hom.preimage_top] at ht
  -- transfer along iso
  let i := X.topIso.hom
  have := ht.compactSpace
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (inv i)
  exact (IsIso.inv_hom_id_assoc i f) ▸ ht.precomp_open (inv i)

lemma descendsWith_affine_target [IsAffine (S.obj ⊤)]
    (f : X ⟶ S.obj ⊤) [IsFP f] : S.DescendsWith ⊤ f := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := quasiSeparatedSpace_of_quasiSeparated f
  apply descendsWith_of_affineCover f (𝟙 X)
  intro V hv
  have : IsAffine V := hv
  exact fixedModel_descendsWith (fixedModel_top_affine (V.ι ≫ f))

lemma descendsWith_factor [IsAffine Y] (a : X ⟶ Y) [IsFP a]
    {f : Y ⟶ S.obj ⊤} (hf : S.DescendsWith ⊤ f) :
    S.DescendsWith ⊤ (a ≫ f) := by
  obtain ⟨i, hi, hi'⟩ := hf.family.exists_stage
  obtain ⟨T, g, hg, hl, -, rfl, e⟩ := hi' hi
  cases e
  have := hg.good hl
  exact (DescendsWith.iff_after hi).mpr ((descendsWith_affine_target a).comp_cartesian hg hl)

/-- Any finitely presented morphism up top descends. -/
lemma descendsWith_fp (f : X ⟶ S.obj ⊤) [IsFP f] :
    S.DescendsWith ⊤ f := by
  have := quasiSeparatedSpace_of_quasiSeparated f
  apply descendsWith_of_affineCover f f
  intro V hv
  have : IsAffine V := hv
  have : IsFP (f ∣_ V) := IsZariskiLocalAtTarget.restrict (P := @IsFP) inferInstance _
  rw [← (isPullback_morphismRestrict f V).w]
  exact descendsWith_factor _ ((descendsWith_open _).weaken (fun _ _ _ => trivial))

end Tower

theorem Approximation.assemblyStep : Approximation.{u} where
  descends := by
    intro _ _ _ _ _ _ _ f _
    exact (Tower.descendsWith_fp f).mono fun _ ⟨_, _, _, h, sq, _⟩ => ⟨_, _, _, h, sq⟩

@[instance] theorem BasicFacts.assemblyStep : BasicFacts.{u} :=
  @Tower.basicFacts_of_approximation Approximation.assemblyStep

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Limit_SNC
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spreading out ideal sheaves and SNC

* Boolean logic of compatible constructible predicates on schemes
  in a tower; validity at the apex implies eventual validity.
* Approximation of finite type ideal sheaves, via approximation of
  finitely presented schemes.
* `Cartesian.spread_snc`: spread the relative strict normal crossings
  property by looking at closed strata.
* `SnPairSpread`.
-/

section
noncomputable section
open Filter CategoryTheory Limits AlgebraicGeometry Topology

namespace OAI.NumberTheory.Transcendence.Spread.Tower
universe u
variable {I : Type u} [Preorder I] {X Y : Tower I} {f : ∀ i, X.obj i ⟶ Y.obj i}

/-! ## Constructible logic -/

/-! ## Ideals -/
open Scheme.IdealSheafData

variable [OrderTop I] [Stages I]

lemma descendsWith_of_spreads [X.Good] (P : MorphismProperty Scheme.{u}) [Spreads P]
    {A : Scheme.{u}} {f : A ⟶ X.obj ⊤} [IsFP f] (hp : P f) :
    X.DescendsWith P f := by
  obtain ⟨i, hi, hi'⟩ := (descendsWith_fp f).family.exists_stage
  obtain ⟨T, g, hg, hl, -, rfl, e⟩ := hi' hi
  cases e
  have := hg.good hl
  exact (DescendsWith.iff_after hi).mpr
    ((hg.spread P (fun _ => inferInstance) hp).mono
      fun _ h => ⟨_, _, _, hl _, hg le_top, h⟩)

/-! ## SNC -/

end OAI.NumberTheory.Transcendence.Spread.Tower

/-! ## Use on scopes -/
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_ModSh_Fallback
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low-priority fallback instances for sheaf constructors

Typeclass synthesis may (for instance) fail to find the instance for
`CommRing (RingSh.stalk ?R p)` on `ModSh.stalk (RingSh.self R) p`, even
though the latter reduces to the former with the evident `?R = R`. This
can arise when `R` is an `implicit_reducible` definition and reduces to
a constructor during unification at instance transparency. The low-priority
fallbacks here re-register instances with syntactic variants of the
projection paths, so that unification gets a chance to learn the structure
parameters before reducing projections.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {S : Site}

namespace RingSh.ProjectionFallback

variable (R : RingSh S)

@[reducible]
instance (priority := 10) instCommRingStalkSelf (p : S.pt) : CommRing (R.self.stalk p) := R.instCommRing p
instance (priority := 10) instAdditiveStalkSelfSheets : R.self.sheets.Additive := inferInstance
instance (priority := 10) instHasMulStalkSelfSheets : R.self.sheets.HasMul := inferInstance

end RingSh.ProjectionFallback

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Clean
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clean coordinate flags

Apply the tangent criterion and coordinate exchange to build
coordinates compatible with any clean flag.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P : Place k} {H C : Ideal P.A} {c d : ℕ}
  {ι κ : Type} {z : ι → P.A}

lemma Clean.coord [Finite ι] (h : Clean H c) (ne : H ≠ ⊤)
    (eq : gen z = H) (card : Nat.card ι = c) :
    P.Coord z := by
  obtain ⟨w, hw, rfl⟩ := h ne
  exact AlgebraicGeometry.Scheme.Hom.Coord.of_same_span hw ne eq (by rw [card, Nat.card_fin])

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Geom
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Blowup moves

Produce moves from geometric blowups, at any point over
a smooth point where the center is neat.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData AffineSpace

variable {X Y : Scheme.{0}} {π : X ⟶ Sp k} {p : Y ⟶ X}
  {I : X.IdealSheafData} {y : Y}

lemma site_scalar (hx : π.SmoothAt (p y)) (hy : (p ≫ π).SmoothAt y) :
    (p.mapOs y).comp (site hx).scalar = (site hy).scalar := by
  rw [Place.scalar_eq, Place.scalar_eq]
  simp only [site, Hom.comp_mapOs]
  rfl

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Scene
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scenes and steps

A scene is a smooth qc scheme over the ground field
equipped with a border, given by wall ideal sheaves.
A step between scenes is a blowup with a center suited
to the border, appending a new label.
It induces moves between places and preserves dimension.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

structure Scene (k : Type) [Field k] [CharZero k] where
  X : Scheme.{0}
  π : X ⟶ Sp k
  [smooth : Smooth π]
  [compact : CompactSpace X]
  n : ℕ
  wall : ℕ → X.IdealSheafData
  past : ∀ x i, n ≤ i → (wall i).stalk x = ⊤
  clean : ∀ (x : X) (T : Finset ℕ),
    Clean (P := site (π.smoothAt x)) (T.sup fun i => (wall i).stalk x) T.card

attribute [instance] Scene.smooth Scene.compact

variable {X Y : Scene k} {A : Finset ℕ} {C : X.X.IdealSheafData}

namespace Scene

variable (X)

instance instIsLocallyNoetherianX : IsLocallyNoetherian X.X :=
  LocallyOfFiniteType.isLocallyNoetherian X.π

def place (x : X.X) : Place k := site (X.π.smoothAt x)

def border (x : X.X) : Border (X.place x) :=
  ⟨X.n, fun i => (X.wall i).stalk x, X.past x, X.clean x⟩

def labels : Finset ℕ := Finset.range X.n

def Center (A : Finset ℕ) (C : X.X.IdealSheafData) : Prop :=
  ∀ x, (X.border x).Center A (C.stalk x)

/-- New wall sheaves after a blowup. -/
def newWall (A : Finset ℕ) (C : X.X.IdealSheafData) {Z : Scheme.{0}} (f : Z ⟶ X.X)
    (i : ℕ) : Z.IdealSheafData :=
  if i = X.n then C.comap f
  else if i ∈ A then ((X.wall i).comap f).quotBy (C.comap f)
  else (X.wall i).comap f

variable {X}

lemma smoothIdeal_of_neat
    (h : ∀ x, Neat (P := X.place x) (C.stalk x)) : X.π.SmoothIdeal C := by
  refine ⟨C.fg, fun x hx => ?_⟩
  obtain ⟨c,hc⟩ := h x
  obtain ⟨z,hz,e⟩ := hc ((mem_support_iff_stalk_ne_top _).mp hx)
  exact ⟨Fin c,inferInstance,z,hz,e.symm⟩

lemma Center.smoothIdeal (h : X.Center A C) : X.π.SmoothIdeal C :=
  smoothIdeal_of_neat fun x => (h x).neat

end Scene

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Spread
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spreading ideal families

Ideal families occurring in coherent problems are locally generated
by finite systems of functions. We prove preservation by jets,
and openness of cleanness and of meeting a border.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}

abbrev Terms (X : Scene k) := ∀ x, (X.place x).A
abbrev Ideals (X : Scene k) := ∀ x, Ideal (X.place x).A

def Spread (x : X.X) (I : Ideals X) : Prop := FGAt x I

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Family
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Families of similar problems

On each scene we work with a family, a collection of local problems
at each point. For validity we require similarity, and only a mild
coherence condition: at every point, some problem of the family
extends in a neighborhood. This makes it easy to enlarge families
when passing to auxiliary problems.

Similarity will ensure the centers we choose only depend on the
family and not on the particular local member used to construct them.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

abbrev Sys (X : Scene k) (m : ℕ+) := ∀ x, Problem (X.place x) m

structure RegularSys (x : X.X) (p : Sys X m) : Prop where
  space : Spread x (fun y => (p y).H)
  ideal : Spread x (fun y => (p y).I)

structure Family (X : Scene k) (m : ℕ+) where
  has : ∀ x, Problem (X.place x) m → Prop

namespace Family

variable (L : Family X m)

def Nearby (x : X.X) (p : Sys X m) : Prop := ∀ᶠ y in 𝓝 x, L.has y (p y)

structure Valid (F : Finset ℕ) (c : ℕ) : Prop where
  labels : F ⊆ X.labels
  fit : ∀ {x p}, L.has x p → Fits (X.border x) F p.H c
  similar : ∀ {x p q}, L.has x p → L.has x q → Similar (X.border x) p q
  localize : ∀ x, ∃ p, L.Nearby x p ∧ RegularSys x p

def Done (gentle : Prop) : Prop :=
  ∀ x p, L.has x p → ¬ p.Bad (X.border x) gentle

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Simple
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Solving a simple family

Inductively suppose we can solve all families in codimension c+1.
On this basis we solve a simple family in codimension c.

With full contact, descend directly to coefficient problems,
solving simultaneously for all choices. To achieve full contact,
count the number of nonfrozen labels we exclude from the
transversality requirement. To exclude one fewer, solve a
wall-coefficient problem for such a label: afterwards we are good
wherever it is active, so the exclusion is no longer needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

namespace Family

variable {L : Family X m} {R : Finset ℕ}

def Simple (L : Family X m) : Prop :=
  ∀ x p, L.has x p → p.Simple

def Contact (L : Family X m) (R : Finset ℕ) (c : ℕ) : Prop :=
  ∀ x p, L.has x p → p.Contact (X.border x) R c

def descent (L : Family X m) (F : Finset ℕ) (c : ℕ) : Family X (big m) where
  has x q := Fits (X.border x) F q.H (c+1) ∧
    ∃ p, L.has x p ∧ p.Expands q

def wall (L : Family X m) (i : ℕ) : Family X (big m) where
  has x q := ∃ p, L.has x p ∧ p.Wall (X.border x) i q

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Bounded
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Solving a family of bounded problems

We finish the inductions for a bounded family, assuming the
result for higher codimension.

* Main induction on the bound r, solving companions
  (a simple family) to lower the bound.
* At the stopping bound we strip heavy strata until
  there are none. The family then becomes simple.
  Stripping terminates: if no hot strata at threshold t+1,
  one can strip hotspots at threshold t without creating
  new ones.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

namespace Family

variable {L : Family X m} {w : ℕ → ℕ} {t r : ℕ} {T : Finset ℕ}

def Bounded (L : Family X m) (F : Finset ℕ) (c : ℕ)
    (w : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ x p, L.has x p → p.Bound (X.border x) F c w r

def Cold (L : Family X m) (F : Finset ℕ) (w : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ x p, L.has x p → ∀ T, ¬ p.Hot (X.border x) F w t T

def companion (L : Family X m) (w : ℕ → ℕ) (r : ℕ+) : Family X (m*r) where
  has x q := ∃ p, L.has x p ∧ p.companion (X.border x) w r = q

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Run
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Principalization and its gentle variant

Existence of a finite sequence of smooth blowups principalizing a
given ideal sheaf compatibly with a border, over any characteristic
zero field. Each step divides the controlled ideal by the exceptional
ideal once; the end condition says that only exceptional factors remain.

In the gentle variant we leave points alone wherever one element of
the ideal would already give a smooth divisor transverse to the border;
at the end this holds everywhere.

The centers have an auxiliary property in either variant. Away
from the border, if the algorithm hits a point where the ideal
already defines a smooth subscheme, the center must agree with
this subscheme there.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {X Y : Scene k} {gentle : Prop} {I : X.X.IdealSheafData}

/-- Point where no more steps are necessary. -/
def Scene.Good (X : Scene k) (gentle : Prop) (I : X.X.IdealSheafData) (x : X.X) : Prop :=
  I.stalk x = ⊤ ∨
    (gentle ∧ ∃ t : (X.place x).A, t ∈ I.stalk x ∧ Meets (X.border x) ∅ (van t) 1)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_SceneBorder
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bridge from scenes to strict normal crossings
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

section

variable {X Y : Scheme.{0}} {f : X ⟶ Sp k} {i : Y ⟶ X} {y : Y} {c d : ℕ}

abbrev CleanAt {x : X} (hx : f.SmoothAt x) (I : Ideal (X.Os x)) (c : ℕ) :=
  Clean (P := site hx) I c

lemma clean_closed [IsClosedImmersion i] [LocallyOfFinitePresentation i]
    {hx : f.SmoothAt (i y)} {hy : (i ≫ f).SmoothAt y}
    {I : Ideal (X.Os (i y))} (ne : i.ker.stalk (i y) ≠ ⊤)
    (hc : CleanAt hx (i.ker.stalk (i y)) c)
    (h : CleanAt hx I d)
    (ht : CleanAt hx (i.ker.stalk (i y) ⊔ I) (c+d)) :
    CleanAt hy (I.map (i.mapOs y)) d := by
  by_cases e : I = ⊤
  · rw [e, Ideal.map_top]; exact clean_top
  obtain ⟨z,_,hz⟩ := hc ne
  obtain ⟨w,_,hw⟩ := h e
  have hz' := ht.coord (sup_proper ne e) (z := Sum.elim z w)
    (by rw [gen_elim, hz, hw]; rfl) (by simp)
  have hu : f.Coord (i y) (Sum.elim z w) := hz'
  have hv : (site hy).Coord (i.mapOs y ∘ w) :=
    hu.closed_sum (i.fpAt y) hz.symm
  change gen (R := X.Os (i y)) w = I at hw
  erw [← hw, map_gen]
  exact hv.clean_fin

end

namespace Scene

variable {X : Scene k} {ι : Type}

lemma cleanAt (X : Scene k) (x : X.X) (T : Finset ℕ) :
    CleanAt (X.π.smoothAt x) (T.sup fun i => (X.wall i).stalk x) T.card :=
  X.clean x T

variable {C : X.X.IdealSheafData}

/-- The condition for adding a new label. -/
def CanAdd (X : Scene k) (K : X.X.IdealSheafData) : Prop :=
  ∀ x, Meets (X.border x) ∅ (K.stalk x) 1

def more (X : Scene k) (K : X.X.IdealSheafData) (i : ℕ) : X.X.IdealSheafData :=
  if i = X.n then K else X.wall i

variable {K : X.X.IdealSheafData}

lemma CanAdd.clean (h : X.CanAdd K) (x : X.X) (T : Finset ℕ) :
    CleanAt (X.π.smoothAt x) (T.sup fun i => (X.more K i).stalk x) T.card := by
  have eq {T : Finset ℕ} (hn : X.n ∉ T) :
      (T.sup fun i => (X.more K i).stalk x) = T.sup fun i => (X.wall i).stalk x :=
    Finset.sup_congr rfl fun i hi => by
      rw [more, ite_eq_right (show i ≠ X.n from fun e => hn (e ▸ hi))]
  by_cases hn : X.n ∈ T
  · rw [← Finset.insert_erase hn, Finset.sup_insert, eq (Finset.notMem_erase _ _),
      Finset.card_insert_of_notMem (Finset.notMem_erase _ _), add_comm _ 1, more, ite_eq_left rfl]
    exact h x _ (by simp)
  · rw [eq hn]; exact X.cleanAt x T

def CanAdd.scene (h : X.CanAdd K) : Scene k where
  X := X.X
  π := X.π
  n := X.n + 1
  wall := X.more K
  past x i hi := by rw [more, ite_eq_right (by omega)]; exact X.past x i (by omega)
  clean x T := h.clean x T

def trivialBorder {B : Scheme.{0}} [CompactSpace B] (f : B ⟶ Sp k) [Smooth f] :
    Scene k where
  X := B
  π := f
  n := 0
  wall _ := ⊤
  past _ _ _ := stalk_top _
  clean x T := by
    change CleanAt (f.smoothAt x)
      (T.sup fun _ => (⊤ : B.IdealSheafData).stalk x) _
    rcases T.eq_empty_or_nonempty with rfl|hne
    · exact clean_bot
    · rw [Finset.sup_const hne, stalk_top]
      exact clean_top

end Scene

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Journey
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Keeping track of the interior
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

/-- A projective model in progress over a base `B`, with interior `U` via
the specified map `g`. The interior is the full preimage of `V`. -/
structure Journey (f : B ⟶ Sp k) (V : Set B) (g : U ⟶ B) (X : Scene k) where
  p : X.X ⟶ B
  [proj : IsProjective p]
  «over» : p ≫ f = X.π
  j : U ⟶ X.X
  [op : IsOpenImmersion j]
  comm : j ≫ p = g
  interior : Set.range j = p ⁻¹' V
  ample : AmpleUnit V → AmpleUnit (Set.range j)

attribute [instance] Journey.proj Journey.op

/-- Off all the walls except possibly those in `H`. -/
def Scene.Free (X : Scene k) (H : Set ℕ) (x : X.X) : Prop :=
  ∀ i, i ∉ H → (X.wall i).stalk x = ⊤

namespace Journey

variable (T : Journey f V g X) {H : Set ℕ}

def Complete (H : Set ℕ) : Prop :=
  ∀ x, X.Free H x ↔ x ∈ Set.range T.j

end Journey

/-- Goal before adding horizontal labels. -/
def Vertical (f : B ⟶ Sp k) (V : Set B) (g : U ⟶ B) : Prop :=
  ∃ (X : Scene k) (T : Journey f V g X), T.Complete ∅

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Horizontal
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding horizontal labels
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

variable {ι : Type} {D : ι → U.IdealSheafData} {S : Set ι} {e : ι → ℕ} {b : ι}
  {T : Journey f V g X} {I : X.X.IdealSheafData}

namespace Journey

structure Labels (T : Journey f V g X) (D : ι → U.IdealSheafData)
    (S : Set ι) (e : ι → ℕ) : Prop where
  inj : S.InjOn e
  lt : ∀ i ∈ S, e i < X.n
  label : ∀ i ∈ S, (X.wall (e i)).comap T.j = D i
  complete : T.Complete (e '' S)

open Filter Topology

end Journey

def Horizontal (f : B ⟶ Sp k) (V : Set B) (g : U ⟶ B)
    (D : ι → U.IdealSheafData) (S : Set ι) : Prop :=
  ∃ (X : Scene k) (T : Journey f V g X) (e : ι → ℕ), T.Labels D S e

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Spec
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.instIsQuasiProjectiveOverSchemeAffineSpaceInferInstanceOverClassOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resolution of singularities: interface

For smooth `U` immersed (e.g., open) in quasi-projective `X` over a field
of characteristic zero, we can construct a projective morphism `Y → X`
restricting to an isomorphism over `U`, with `Y` smooth and the complement
of `U` a **strict** normal crossings boundary. We can also accommodate an
existing SNC divisor on `U`.

Variants include SNC projective compactification of smooth affine `U`
with boundary supporting an ample divisor (here stated by requiring the
boundary be the set-theoretic intersection with a hyperplane).
-/

section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace Resolution

variable {U X : Scheme.{0}} {k : Type} [Field k]

/-- A smooth quasi-projective model with strict normal crossings boundary. -/
structure Model (u : U ⟶ Sp k) where
  Y : Scheme.{0}
  π : Y ⟶ Sp k
  [quasiProjective : IsQuasiProjective π]
  j : U ⟶ Y
  [openImm : IsOpenImmersion j]
  «over» : j ≫ π = u
  dense : DenseRange j
  n : ℕ
  V : Fin n → Y.IdealSheafData
  snc : π.SNC V
  irreducible (i : Fin n) : IsIrreducible ((V i).support : Set Y)
  range (y : Y) : y ∈ Set.range j ↔ ∀ i, y ∉ (V i).support

attribute [instance] Model.quasiProjective Model.openImm

namespace Model

variable {u : U ⟶ Sp k} (M : Model u)

instance instSmoothπ : Smooth M.π := M.snc.smooth

/-- A projective map to `X` is an isomorphism over `U` via the specified map `M.j`. -/
structure Resolves (g : U ⟶ X) (f : X ⟶ Sp k) (p : M.Y ⟶ X) : Prop where
  projective : IsProjective p
  projective_comp : IsProjective f → IsProjective M.π
  «over» : p ≫ f = M.π
  comm : M.j ≫ p = g
  preimage : p ⁻¹' Set.range g = Set.range M.j
  isPullback : IsPullback M.j (𝟙 U) p g

/-- Existing boundary components can be extended so that horizontal
and vertical divisors together have strict normal crossings. -/
def Extends {ι : Type} (D : ι → U.IdealSheafData) : Prop :=
  ∃ H : ι → M.Y.IdealSheafData,
    (∀ i, (H i).comap M.j = D i) ∧ M.π.SNC (Sum.elim H M.V)

/-- The boundary is set-theoretically a hyperplane section for some embedding. -/
def Hyperplane : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (g : M.Y ⟶ PSpace ι) (i : ι),
    IsClosedImmersion (Limits.prod.lift M.π g) ∧
    ∀ y : M.Y, g y ∈ PSpace.chart i ↔ y ∈ Set.range M.j

end Model

end Resolution

open Resolution

/-- Assembly interface for resolution and SNC compactification. -/
class Resolution : Prop where
  resolve {k : Type} [Field k] [CharZero k] {U X : Scheme.{0}}
    (g : U ⟶ X) [IsImmersion g] (f : X ⟶ Sp k) [IsQuasiProjective f]
    (h : Smooth (g ≫ f)) :
    ∃ (M : Model (g ≫ f)) (p : M.Y ⟶ X), M.Resolves g f p
  compactify {k : Type} [Field k] [CharZero k] {U : Scheme.{0}}
    (u : U ⟶ Sp k) [IsQuasiProjective u]
    (h : Smooth u) :
    ∃ M : Model u, IsProjective M.π
  compactifyAffine {k : Type} [Field k] [CharZero k] {U : Scheme.{0}}
    (u : U ⟶ Sp k) [IsAffine U]
    (h : Smooth u) :
    ∃ M : Model u, IsProjective M.π ∧ M.Hyperplane
  resolveExt {k : Type} [Field k] [CharZero k] {U X : Scheme.{0}}
    (g : U ⟶ X) [IsImmersion g] (f : X ⟶ Sp k) [IsQuasiProjective f]
    {ι : Type} (D : ι → U.IdealSheafData) (h : (g ≫ f).SNC D) :
    ∃ (M : Model (g ≫ f)) (p : M.Y ⟶ X), M.Resolves g f p ∧ M.Extends D
  compactifyExt {k : Type} [Field k] [CharZero k] {U : Scheme.{0}}
    (u : U ⟶ Sp k) [IsQuasiProjective u]
    {ι : Type} (D : ι → U.IdealSheafData) (h : u.SNC D) :
    ∃ M : Model u, IsProjective M.π ∧ M.Extends D
  compactifyAffineExt {k : Type} [Field k] [CharZero k] {U : Scheme.{0}}
    (u : U ⟶ Sp k) [IsAffine U]
    {ι : Type} (D : ι → U.IdealSheafData) (h : u.SNC D) :
    ∃ M : Model u, IsProjective M.π ∧ M.Hyperplane ∧ M.Extends D

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_PeriodRelations_Nagata_Ideal
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extending ideals

Some lemmas for compactification. We extend finite-type ideals on
quasi-compact opens by shrinking an ambient ideal, inductively enlarging
the region of finite generation one affine at a time.
-/

section

open AlgebraicGeometry CategoryTheory Limits Filter Topology
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

noncomputable section

variable {X Y Z T : Scheme.{0}}

/-! ## Cartier lemmas -/

open scoped nonZeroDivisors

/-! ## A two-open cover after blow-up -/

lemma chart_cover {I J : X.IdealSheafData} {p : Y ⟶ X} (b : (I ⊔ J).IsBlowup p) :
    b.chart le_sup_left ⊔ b.chart le_sup_right = ⊤ := by
  refine top_unique fun y _ => ?_
  change y ∈ b.chart le_sup_left ∨ y ∈ b.chart le_sup_right
  rw [b.mem_chart, b.mem_chart]
  have h := b.isCartier.principal y
  rw [IdealSheafData.comap_sup, stalk_sup] at h ⊢
  by_contra! e
  exact h.not_le_maximal_mul (sup_le (h.le_maximal_mul le_sup_left e.1)
    (h.le_maximal_mul le_sup_right e.2))

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_PeriodRelations_Nagata_Denominators
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Opening up a morphism: affine denominator lemma

Let f : Y → X between affines, finite type, with f an open immersion over
a qc open U. We build a blowing-up ideal on X (unit over U) such that after
principalizing it, one can lift locally to Y wherever there is a point on
the strict transform. This uses denominators d cutting out opens over which
f is an isomorphism, along with numerators expressing generators of Γ(Y).
-/

section

open AlgebraicGeometry CategoryTheory Limits Filter Topology
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

noncomputable section

variable {X Y Z T : Scheme.{0}}

lemma pick_factor {F : Type} {I : X.IdealSheafData} (J : F → X.IdealSheafData)
    (le : ∀ g, J g ≤ I) (v : Z ⟶ X) (h : I.IsCartier) (h' : (I.comap v).IsCartier)
    (he : I.comap v = ⨆ g, (J g).comap v) (z : Z) :
    ∃ g, (J g).stalk (v z) = I.stalk (v z) := by
  obtain ⟨g,hg⟩ := (h'.principal z).le_of_iSup
    (fun g => ((J g).comap v).stalk z) (by rw [he, stalk_iSup])
  have l := stalk_mono (le g) (v z)
  refine ⟨g, l.antisymm (((h.principal (v z)).le_iff_map l (v.mapOs z)
    (by rw [← stalk_comap]; exact h'.principal z)).mpr ?_)⟩
  rwa [← stalk_comap, ← stalk_comap]

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_PeriodRelations_Nagata_Compactification
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Nagata compactification

Gluing compactifications reduces the theorem to the affine case by induction on quasi-compact opens.
-/

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations
namespace Nagata.Gluing

variable {X S : Scheme.{0}} [IsAffine S]

lemma hasCompactification_affine [IsAffine X] (f : X ⟶ S) [LocallyOfFiniteType f] : HasCompactification f := by
  have := IsQuasiProjective.of_affine f
  obtain ⟨ι,_,g,_⟩ := IsQuasiProjective.embedding (f := f)
  let p : S ⨯ PSpace ι ⟶ S := prod.fst
  have := sep p
  let i := prod.lift f g
  exact ⟨_,i.toImage, i.imageι ≫ p, inferInstance,inferInstance, by
    rw [Hom.toImage_imageι_assoc]; exact prod.lift_fst ..⟩

end Nagata.Gluing

end OAI.NumberTheory.Transcendence.PeriodRelations
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Layout_Restrictions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restrictions

Pure tensors are closed under local pullback, pointwise multiplication, and
contraction (summing out variables of a product layout). These give a
calculus of restrictions on finite formats.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}

section Monoid
variable [CommMonoid K]

theorem pure_tpi {A : I → Type} [Fintype I] {D : ∀ i, Layout S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (D i).Pure (T i)) : (pi D).Pure (tpi T) :=
  pure_prod (fun i _ => (h i).pull (local_eval D i))

end Monoid

variable [CommSemiring K]

/-! ## Restriction calculus -/

theorem res_mul [Finite X] (T : X → K) (h : L.Pure T') :
    L.Res T L (fun x => T x * T' x) :=
  res_pull_mul T L.local_id h

theorem Res.map (h : L.Res T M U) (f : S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩

/-! ## Multiplexing restrictions -/

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor-price profiles

We need the full family of ordinary flat prices for transfer in
EP (e and π). As an intermediate object, we use profiles that
needn't pay full price for wires. They transparently allow compactness
arguments.

Here we prove scaling and spectral-type addition laws: on any fixed
finite set `s` of sites, there is a sharp overhead per summation bit;
and if positive we get exact direct sum additivity in an appropriate
normalization. As in `Price/Sums` we expand a powered sum and group
by word type, relying on the weak sum hypothesis only once, to combine
type classes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Topology
open scoped Classical

namespace Profile

variable (v : Profile) {s : Finset Plane}

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}

lemma pull {f : Y → X} (hf : M.Local L f) (h : ∀ y, U y = T (f y)) : v.ρ M U ≤ v.ρ L T := by
  rw [funext h]
  exact v.mono (Layout.res_pull _ hf)

lemma equiv (e : Y ≃ X) (hf : M.Local L e) (h : ∀ y, U y = T (e y)) : v.ρ M U = v.ρ L T :=
  le_antisymm (v.pull hf h) (v.pull hf.symm (fun x => by rw [h, e.apply_symm_apply]))

lemma mul (L : Layout Plane X) (M : Layout Plane Y) (T U) :
    v.ρ (L.prod M) (tmul T U) = v.ρ L T * v.ρ M U := by
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec M L i
  let t (i : Bool) : A i → ℂ := Bool.rec U T i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun a => (a true, a false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  rw [← v.equiv e (M := Layout.pi l) (U := tpi t), v.prod]

  · rw [Fintype.prod_bool]
  · exact fun _ _ _ h => ⟨h true, h false⟩
  · intro; rw [tpi_apply, Fintype.prod_bool]; rfl

lemma pow (L : Layout Plane X) (T) (n : ℕ) :
    v.ρ (L.pow n) (tpow T n) = v.ρ L T ^ n :=
  (v.prod _ _).trans (by simp)

lemma pure_le (h : M.Pure U) (hne : T ≠ 0) : v.ρ M U ≤ v.ρ L T := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun h => hne (funext h))
  simpa only [← mul_assoc, mul_inv_cancel₀ hx, one_mul] using
    v.mono (Layout.res_pull_mul T (M.local_const L x) ((M.pure_const (T x)⁻¹).mul h))

lemma one_le (L : Layout Plane X) (h : T ≠ 0) : 1 ≤ v.ρ L T := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  exact v.pure_le (((L.pow 0).pure_const 1).congr (fun x => by simp)) h

lemma le_one (h : L.Pure T) : v.ρ L T ≤ 1 := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  apply v.pure_le h
  intro hz
  simpa using congrFun hz (Classical.arbitrary _)

lemma log_nn (L : Layout Plane X) (T : X → ℂ) : 0 ≤ v.log L T := by
  by_cases h : T = 0
  · simp [log, h, v.zero]
  exact Real.logb_nonneg (by norm_num) (v.one_le L h)

lemma rpow_log (L : Layout Plane X) (h : T ≠ 0) : (2:ℝ) ^ v.log L T = v.ρ L T :=
  Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le (v.one_le L h))

/-! ### Selector scaling -/

def shPrice (s : Finset Plane) (I : Type) := v.log (sh s I) (shared _ _ ℂ)

def overhead (s : Finset Plane) := v.shPrice s Bool

lemma overhead_nn (s : Finset Plane) : 0 ≤ v.overhead s := v.log_nn ..

lemma sh_pow (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] (n : ℕ) :
    v.shPrice s (Fin n → I) = n * v.shPrice s I := by
  unfold shPrice log
  rw [← Real.logb_pow, ← v.pow]
  refine congrArg _ (v.equiv (Equiv.piComm _) (fun _ _ _ h i j t => congrFun (h j t) i) ?_)
  intro y
  simp [shared, Finset.prod_boole, funext_iff]

  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl

lemma sh_mono (s : Finset Plane) (h : bits X ≤ bits Y) :
    v.shPrice s X ≤ v.shPrice s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _)))
    (v.pull (f := fun a i => e (a i)) (fun _ _ _ h i t => congrArg e (h i t)) ?_)
  simp [shared]

lemma sh_eq (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.shPrice s I = v.overhead s * bits I := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt (v.overhead s / |v.shPrice s I - v.overhead s * bits I|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits I⌋₊
  have lo : (m:ℝ) ≤ n * bits I :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits I ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * v.overhead s ≤ n * v.shPrice s I := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]

  have h2 : n * v.shPrice s I ≤ ↑(m + 1 : ℕ) * v.overhead s := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (v.overhead_nn s),
    mul_le_mul_of_nonneg_right hi (v.overhead_nn s)]

lemma sh_eq_exp (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (sh s I) (shared _ _ ℂ) = 2 ^ (v.overhead s * bits I) := by
  rw [← v.sh_eq]
  exact (v.rpow_log _ (shared_ne _ _)).symm

/-! ### Sharp sum bounds -/

variable {I : Type} [Fintype I] {n : ℕ}

def weight (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) (f : Fin n → I) :=
  v.ρ (L.pow n) (word t f) * 2 ^ (v.overhead s * bits (fiber f))

omit [Finite X] [Nonempty X] in
lemma pow_words (t : I → X → ℂ) (n : ℕ) :
    tpow (∑ i, t i) n = ∑ f, word t f := by
  funext x
  simp [word, Fintype.prod_sum]

lemma le_of_weight (hL : L.supp ⊆ s) (t : I → X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n (f : Fin n → I), v.weight s L t f ≤ B ^ n) :
    v.ρ L (∑ i, t i) ≤ B := by
  obtain ⟨c, hc, weak⟩ := v.weak s
  refine le_of_slow I hB hc fun n => ?_
  rw [← v.pow, pow_words, ← Fintype.sum_fiberwise wordType]
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨a, ha⟩ := weak _ hL' (fun a => ∑ f : {f // wordType f = a}, word t f.val)
  refine ha.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|hne
  · simpa only [Fintype.sum_empty, v.zero] using pow_nonneg hB n
  obtain ⟨⟨f, rfl⟩⟩ := hne
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  refine le_trans ?_ (h n f)
  rw [weight, ← v.sh_eq_exp, ← v.mul]
  apply v.mono
  simpa only [← Finset.sum_apply] using Layout.res_sum_shared s hL' hL'
    (fun g : fiber f => res_of_wordType_eq g.property.symm L t)

lemma sum [Nonempty I] (hL : L.supp ⊆ s) (t : I → X → ℂ) :
    ∃ i, v.ρ L (∑ i, t i) ≤ v.ρ L (t i) * 2 ^ (v.overhead s * bits I) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => v.ρ L (t i))
    Finset.univ_nonempty
  refine ⟨i, v.le_of_weight hL t (mul_nonneg (v.nonneg ..) (by positivity)) (fun n f => ?_)⟩
  rw [weight, mul_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (pow_nonneg (v.nonneg ..) _)
  · refine (v.prod _ _).trans_le ((Finset.prod_le_prod
      (fun _ _ => v.nonneg ..) (fun j _ => hi (f j) (Finset.mem_univ _))).trans_eq ?_)
    simp
  · rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ (v.overhead_nn s)
    have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
    have h : bits (fiber f) ≤ bits (Fin n → I) := by
      rw [bits_le_iff, rpow_bits, Nat.cast_le]
      exact Fintype.card_subtype_le _
    simpa [bits_fun, mul_comm] using h

/-! ### Direct sum -/

end Profile

/-! ### Dropping labels -/

namespace Profile

variable (v : Profile) {s t : Finset Plane}

/-! ### TP upper bound -/

/-- Paying the cost of wires. -/
def Tight : Prop := ∀ a b, v.overhead {a, b} = dist a b

/-! ### FlatTest : exactly the tight profiles -/

end Profile

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_PeriodRelations_Score_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cold score extension of a plane price

Towards Schanuel, following MH §B7 “Scored tensors and the cold wire”.
Here we extend the Tensor.Flat.Profile API for scores.

Scores on a tensor format are just a function of the index. We
particularly want scores that are sums of per-leg contributions
(`IsScore`). For flexibility some definitions don't require `IsScore`.

Main prices:

* `rate`: exponential units, like Profile's `ρ`. Pairing be much less
  than one even on nonzero tensors (negative scores).
* `fee`: evaluated on **nonzero** tensors, the natural logarithm,
  i.e. MH's H⁎.

Scores are in nats. Beware `Profile.log` in bits.
`Profile.overhead` on a finite set of sites is the temperature/width
parameter, i.e. price in bits of one shared bit. So sharp (direct) sum
rules should use exponent inverse-overhead on exponential prices;
coarse sum incurs fee increment at most overhead × log (term count).

We formulate the sector supremum using all pure masks (and score lower
bounds on the mask's support) for simplicity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-! ### Scores -/

namespace IsScore

open Multiplicative
variable {L : Layout S X} {M : Layout S Y} {s : X → ℝ}

theorem const (L : Layout S X) (c : ℝ) : IsScore L (fun _ => c) :=
  L.pure_const _

theorem zero (L : Layout S X) : IsScore L 0 := const L 0

theorem add (hs : IsScore L s) {t} (ht : IsScore L t) :
    IsScore L (fun x => s x + t x) :=
  Layout.Pure.mul hs ht

theorem mul (hs : IsScore L s) (c : ℝ) : IsScore L (fun x => c * s x) :=
  Layout.Pure.hom hs
    (⟨⟨fun x => ofAdd (c * x.toAdd), by simp⟩, by simp [mul_add]⟩ :
      Multiplicative ℝ →* Multiplicative ℝ)

theorem factor (hs : IsScore L s) (A : Finset S) (hA : L.supp ⊆ A) :
    ∃ c : ℝ, ∃ f : S → X → ℝ, (∀ a, L.At a (f a)) ∧
      ∀ x, s x = c + ∑ a ∈ A, f a x := by
  obtain ⟨c, f, hf, he⟩ := Layout.Pure.factor hs A hA
  refine ⟨c.toAdd, fun a x => (f a x).toAdd, hf, fun x => ?_⟩
  simpa using congrArg toAdd (he x)

end IsScore

/-! ### Rates -/

/-- Organization of lower bounds on `rate`. -/
def Bid (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ)
    (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ n : ℕ, 0 < n ∧ Hit v (L.pow n) (tpow T n) (total s n) (r ^ n)

/-- Exponential-unit cold price with scores. -/
def rate (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  sSup {r | Bid v L T s r}

/-- Cold price with scores, for use on **nonzero** tensors.
In natural logarithmic units. -/
def fee (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  Real.log (rate v L T s)

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {v : Profile} {L : Layout Plane X} {T : X → ℂ} {s : X → ℝ} {r : ℝ}

lemma Hit.bound (h : Hit v L T s r) {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    r ≤ v.ρ L T * Real.exp b := by
  obtain ⟨M, c, hM, hc, rfl⟩ := h
  by_cases hz : T * M = 0
  · rw [hz, v.zero, zero_mul]
    exact mul_nonneg (v.nonneg ..) (Real.exp_pos _).le
  obtain ⟨x, hx⟩ : ∃ x, (T * M) x ≠ 0 :=
    not_forall.mp fun e => hz (funext e)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  exact mul_le_mul (v.mono (Layout.res_mul _ hM))
    (Real.exp_le_exp.mpr ((hc x h2).trans (hb x h1)))
    (Real.exp_pos _).le (v.nonneg ..)

lemma Bid.bound (h : Bid v L T s r) {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    r ≤ v.ρ L T * Real.exp b := by
  obtain ⟨hr,n,hn,hb'⟩ := h
  apply (pow_le_pow_iff_left₀ hr (mul_nonneg (v.nonneg ..) (Real.exp_pos _).le) hn.ne').mp
  rw [mul_pow, ← v.pow, ← Real.exp_nat_mul]
  apply hb'.bound
  intro x hx
  simpa using (Finset.sum_le_sum fun i hi => hb _ (Finset.prod_ne_zero_iff.mp hx i hi))

lemma Hit.pi {I : Type} [Fintype I] {A : I → Type}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {D : ∀ i, Layout Plane (A i)} {U : ∀ i, A i → ℂ} {t : ∀ i, A i → ℝ} {b : I → ℝ}
    (h : ∀ i, Hit v (D i) (U i) (t i) (b i)) :
    Hit v (Layout.pi D) (tpi U) (fun x => ∑ i, t i (x i)) (∏ i, b i) := by
  choose M c hM hc he using h
  refine ⟨tpi M, ∑ i, c i, Layout.pure_tpi hM, fun x hx => ?_, ?_⟩
  · exact Finset.sum_le_sum fun i hi => hc i _ (Finset.prod_ne_zero_iff.mp hx i hi)
  · have hh : tpi U * tpi M = tpi (fun i => U i * M i) := by
      ext x; simp [Finset.prod_mul_distrib]
    rw [hh, v.prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp only [he]

lemma Hit.pow (h : Hit v L T s r) (n : ℕ) :
    Hit v (L.pow n) (tpow T n) (total s n) (r ^ n) := by
  simpa using Hit.pi fun (_ : Fin n) => h

lemma Hit.bid (h : Hit v L T s r) : Bid v L T s r :=
  ⟨h.nonneg, 1, by simp, h.pow _⟩

lemma Bid.le (h : Bid v L T s r) : r ≤ rate v L T s := by
  obtain ⟨x,hx⟩ := Finite.exists_max s
  exact le_csSup ⟨_, fun _ hr => Bid.bound hr (fun y _ => hx y)⟩ h

lemma Hit.le (h : Hit v L T s r) : r ≤ rate v L T s := h.bid.le

lemma Bid.zero : Bid v L T s 0 :=
  Hit.bid ⟨0, 0, L.pure_const _, fun _ h => (h rfl).elim, by rw [mul_zero, v.zero, zero_mul]⟩

lemma rate_le (h : ∀ a, Bid v L T s a → a ≤ r) : rate v L T s ≤ r :=
  csSup_le ⟨_, Bid.zero⟩ h

variable (v L T s)

lemma rate_nonneg : 0 ≤ rate v L T s := Bid.zero.le

lemma rate_le_of_bound {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    rate v L T s ≤ v.ρ L T * Real.exp b :=
  rate_le fun _ hr => hr.bound hb

lemma mask_le_rate {M : X → ℂ} {c} (hM : L.Pure M) (hc : ∀ x, M x ≠ 0 → c ≤ s x) :
    v.ρ L (T * M) * Real.exp c ≤ rate v L T s :=
  Hit.le ⟨M, c, hM, hc, rfl⟩

lemma le_rate {b} (hb : ∀ x, b ≤ s x) : v.ρ L T * Real.exp b ≤ rate v L T s := by
  simpa using mask_le_rate v L T s (M := 1) (L.pure_const _) (fun x _ => hb x)

lemma entry_le_rate (x) (hx : T x ≠ 0) : Real.exp (s x) ≤ rate v L T s := by
  let M : X → ℂ := fun y => if y = x then 1 else 0
  have hM : L.Pure M := Layout.pure_eq L.local_id (L.local_const L x)
  refine le_trans ?_ (mask_le_rate v L T s (c := s x) hM ?_)
  · refine le_mul_of_one_le_left (Real.exp_pos _).le (v.one_le L ?_)
    intro h
    exact hx (by simpa [M] using congrFun h x)
  · simp [M]

lemma rate_const (c : ℝ) : rate v L T (fun _ => c) = v.ρ L T * Real.exp c :=
  le_antisymm (rate_le_of_bound v L T _ (fun _ _ => le_rfl)) (le_rate v L T _ (fun _ => le_rfl))

lemma rate_plain : rate v L T 0 = v.ρ L T :=
  (rate_const v L T 0).trans (by simp)

@[simp] lemma rate_zero : rate v L 0 s = 0 := by
  apply le_antisymm _ (rate_nonneg ..)
  exact (rate_le_of_bound v L 0 s (b := 0) (by simp)).trans (by rw [v.zero, zero_mul])

variable {T}
lemma rate_pos (h : T ≠ 0) : 0 < rate v L T s := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun e => h (funext e))
  exact (Real.exp_pos _).trans_le (entry_le_rate v L T s x hx)

@[simp] lemma rate_eq_zero : rate v L T s = 0 ↔ T = 0 :=
  ⟨fun he => by_contra fun h => (rate_pos v L s h).ne' he, fun he => he ▸ rate_zero ..⟩

lemma exp_fee (h : T ≠ 0) : Real.exp (fee v L T s) = rate v L T s :=
  Real.exp_log (rate_pos v L s h)

variable {v L s} {M : Layout Plane Y} {U : Y → ℂ} {t : Y → ℝ}

lemma Hit.equiv (h : Hit v L T s r)
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    Hit v M U t r := by
  obtain ⟨m,c,hm,hc,rfl⟩ := h
  refine ⟨_, c, hm.pull he, fun y hy => (ht y).symm ▸ hc _ hy, ?_⟩
  symm
  congr 1
  exact v.equiv e he (fun y => by simp [hU])

lemma Hit.equiv_iff
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    Hit v M U t r ↔ Hit v L T s r :=
  ⟨fun h => h.equiv e.symm he.symm (by simp [hU]) (by simp [ht]),
    fun h => h.equiv e he hU ht⟩

lemma hit_pow_mul (m n : ℕ) :
    Hit v (L.pow (m*n)) (tpow T (m*n)) (total s (m*n)) r ↔
    Hit v ((L.pow n).pow m) (tpow (tpow T n) m) (total (total s n) m) r := by
  refine Hit.equiv_iff ((finProdFinEquiv.symm.arrowCongr (.refl _)).trans
    (Equiv.curry ..)) (fun _ _ _ h i j => h _) (fun x => ?_) (fun x => ?_)
  · simpa only [Fintype.prod_prod_type] using!
      (finProdFinEquiv.prod_comp (fun i => T (x i))).symm
  · simpa only [Fintype.sum_prod_type] using!
      (finProdFinEquiv.sum_comp (fun i => s (x i))).symm

lemma Hit.repeat {n : ℕ} (h : Hit v (L.pow n) (tpow T n) (total s n) (r ^ n))
    {m : ℕ} (hm : n ∣ m) :
    Hit v (L.pow m) (tpow T m) (total s m) (r ^ m) := by
  obtain ⟨k,rfl⟩ := hm
  rw [mul_comm n, hit_pow_mul, pow_mul']
  exact h.pow k

open Filter Topology

lemma rate_limit (v : Profile) (L : Layout Plane X) (T s) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (rate v L T s)) ∧ ∀ n, Bid v L T s (a n) := by
  obtain ⟨a, -, ht, ha⟩ := exists_seq_tendsto_sSup (S := {r | Bid v L T s r})
    ⟨_,Bid.zero⟩ ⟨_,fun _ => Bid.le⟩
  exact ⟨a,ht,ha⟩

section Product
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
variable {D : ∀ i, Layout Plane (A i)} {V : ∀ i, A i → ℂ} {u : ∀ i, A i → ℝ}

lemma hit_transpose (n : ℕ) :
    Hit v ((Layout.pi D).pow n) (tpow (tpi V) n) (total (fun x => ∑ i, u i (x i)) n) r ↔
    Hit v (Layout.pi fun i => (D i).pow n) (tpi fun i => tpow (V i) n)
      (fun x => ∑ i, total (u i) n (x i)) r :=
  Hit.equiv_iff (Equiv.piComm _) (fun _ _ _ h i j => h j i)
   (fun _ => Finset.prod_comm) (fun _ => Finset.sum_comm)

lemma Bid.pi {b : I → ℝ} (h : ∀ i, Bid v (D i) (V i) (u i) (b i)) :
    Bid v (Layout.pi D) (tpi V) (fun x => ∑ i, u i (x i)) (∏ i, b i) := by
  choose n hn he using fun i => (h i).2
  refine ⟨Finset.prod_nonneg (fun i _ => (h i).1), ∏ i, n i,
    Finset.prod_pos (fun i _ => hn i), ?_⟩
  rw [hit_transpose, ← Finset.prod_pow]
  exact Hit.pi fun i => (he i).repeat (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

variable (v D V u)
lemma le_rate_pi :
    ∏ i, rate v (D i) (V i) (u i) ≤
    rate v (Layout.pi D) (tpi V) (fun x => ∑ i, u i (x i)) := by
  choose a ht ha using fun i => rate_limit v (D i) (V i) (u i)
  exact le_of_tendsto (tendsto_finsetProd _ (fun i _ => ht i))
    (Eventually.of_forall fun n => (Bid.pi fun i => ha i n).le)

end Product

lemma rate_pow (v : Profile) (L : Layout Plane X) (T s) (n : ℕ) :
    rate v (L.pow n) (tpow T n) (total s n) = rate v L T s ^ n := by
  apply le_antisymm
  · rcases eq_or_ne n 0 with rfl | hn
    · apply le_trans (rate_le_of_bound v _ _ _ (b := 0) (by simp [total]))
      simp [v.pow]
    refine rate_le fun r ⟨hr,m,hm,he⟩ => ?_
    let a := r ^ (n : ℝ)⁻¹
    have ha : a ^ n = r := Real.rpow_inv_natCast_pow hr hn
    rw [← ha]
    refine pow_le_pow_left₀ (Real.rpow_nonneg hr _) (Bid.le ?_) _
    refine ⟨Real.rpow_nonneg hr _, m*n, mul_pos hm (Nat.pos_of_ne_zero hn), ?_⟩
    rw [hit_pow_mul, pow_mul', ha]; exact he
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      using! le_rate_pi v (fun _ : Fin n => L) (fun _ => T) (fun _ => s)

section Sum
variable {I : Type} [Fintype I] {B : Finset Plane}

/-- Coarse sum estimate from word bounds. -/
lemma sum_words (hL : L.supp ⊆ B) (w : I → X → ℂ) (hr : 0 ≤ r)
    (h : ∀ n (f : Fin n → I),
      rate v (L.pow n) (Profile.word w f) (total s n) ≤ r ^ n) :
    rate v L (∑ i, w i) s ≤ r * 2 ^ (v.overhead B * bits I) := by
  cases isEmpty_or_nonempty I
  · rw [Finset.univ_eq_empty, Finset.sum_empty, rate_zero]; positivity
  refine rate_le fun a ⟨_,n,hn,M,c,hM,hc,he⟩ => ?_
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ?_
  rw [he, Profile.pow_words, Finset.sum_mul, mul_pow,
    ← Real.rpow_mul_natCast (by norm_num), mul_assoc]
  obtain ⟨f,hf⟩ := v.sum ((L.supp_pow n).trans hL) (fun f => Profile.word w f * M)
  apply le_trans (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
  rw [mul_right_comm, bits_fun, Nat.card_fin, mul_comm (n : ℝ)]
  gcongr
  exact (mask_le_rate _ _ _ _ hM hc).trans (h n f)

/-- Coarse upper estimate from a decomposition. No score additivity assumptions. -/
lemma rate_le_ticket (hL : L.supp ⊆ B) (w : I → X → ℂ) (hr : 0 ≤ r)
    (hw : ∑ i, w i = T)
    (h : ∀ i, ∃ c, (∀ x, w i x ≠ 0 → s x ≤ c) ∧ v.ρ L (w i) * Real.exp c ≤ r) :
    rate v L T s ≤ r * 2 ^ (v.overhead B * bits I) := by
  rw [← hw]
  choose c hc hp using h
  apply sum_words hL w hr
  intro n f
  refine le_trans (rate_le_of_bound _ _ _ _ (b := ∑ j, c (f j)) ?_) ?_
  · intro x hx
    exact Finset.sum_le_sum fun j hj => hc _ _ (Finset.prod_ne_zero_iff.mp hx j hj)
  · rw [Profile.word, Layout.pow, v.prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    simpa using Finset.prod_le_prod (s := Finset.univ)
      (fun _ _ => mul_nonneg (v.nonneg ..) (Real.exp_pos _).le)
      (fun j _ => hp (f j))

end Sum
end OAI.NumberTheory.Transcendence.PeriodRelations.Score
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_PeriodRelations_Score_Sectors
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sector formula and price comparison

Universal sector decomposition, compatible with all additive scores.
A word has a local type at each site, hence an overall marginal type
`sect` in an index set `Sector` (polynomial size for fixed tensor format).
Each sector gives a pure mask, usable not only at the original
layout but with the sites arbitrarily repositioned.

For additive scores, `rate` is precisely given by MH §B7's sector formula
(version with basis multiplicities), in the sense of
`rate_le_iff_sector`. The lower bound is immediate from the definition;
the upper bound is done via decomposition. This formula allows us,
for instance, to transfer convexity properties from plain prices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-- Alphabet on which we count occurrences: site and local leg index. -/
structure Keys (L : Layout S X) where
  site : L.supp
  idx : L.Leg site.1

noncomputable instance instFintypeKeysOfFinite [Finite X] (L : Layout S X) : Fintype (Keys L) := by
  haveI : Finite L.supp := L.finite_supp
  haveI : Finite (Keys L) := Finite.of_surjective
    (fun k : Σ a : L.supp, L.Leg a.1 => (⟨k.1,k.2⟩ : Keys L)) (fun k => ⟨⟨k.1,k.2⟩, rfl⟩)
  exact Fintype.ofFinite _

/-- Sector index (including possibly empty sectors). -/
abbrev Sector (L : Layout S X) (n : ℕ) := Keys L → Fin (n+1)

variable {n : ℕ}

/-- Fine sector decomposition by local types. -/
def sect (L : Layout S X) (x : Fin n → X) : Sector L n :=
  fun k => wordType (fun i => L.coord k.1.1 (x i)) k.2

variable {L : Layout S X}

lemma sect_at (k : Keys L) :
    (L.pow n).At k.1.1 (fun x => sect L x k) := by
  intro x y h
  unfold sect
  beta_reduce
  rw [show (fun i => L.coord k.1.1 (x i)) =
      (fun i => L.coord k.1.1 (y i)) from funext fun i => L.at_coord _ _ _ (h i)]

variable [Finite X]

lemma IsScore.total_eq {s} (hs : IsScore L s) {x y : Fin n → X}
    (h : sect L x = sect L y) : total s n x = total s n y := by
  obtain ⟨c, f, hf, he⟩ := hs.factor L.finite_supp.toFinset (by simp)
  unfold total
  simp only [he, Finset.sum_add_distrib]
  congr 1
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have happ : wordType (fun i => L.coord a (x i)) = wordType (fun i => L.coord a (y i)) :=
    funext fun σ => congrFun h ⟨⟨a,by simpa using ha⟩,σ⟩
  obtain ⟨e,hperm⟩ := perm_of_wordType_eq happ
  exact Fintype.sum_equiv e _ _ fun i => hf a _ _ ((L.coord_eq_iff ..).mp (hperm i).symm)

def mask (K : Type) [Zero K] [One K] (q : Sector L n) (x : Fin n → X) : K :=
  if sect L x = q then 1 else 0

/-- Representative of a sector (if nonempty). -/
def sample [Nonempty X] (q : Sector L n) : Fin n → X := Function.invFun (sect L) q

lemma total_mask [Nonempty X] {s} (hs : IsScore L s)
    {K : Type} [Zero K] [One K] {q : Sector L n} {x}
    (hx : mask K q x ≠ 0) : total s n x = total s n (sample q) := by
  have he : sect L x = q := by_contra fun h => hx (ite_eq_right h)
  exact hs.total_eq (he.trans (Function.invFun_eq ⟨x,he⟩).symm)

section
variable {K : Type} [CommSemiring K]

theorem sum_mask (U : (Fin n → X) → K) :
    ∑ q : Sector L n, U * mask K q = U := by
  ext x
  simp [mask]

/-- Sector of a power. -/
def piece (q : Sector L n) (T : X → K) := tpow T n * mask K q

theorem sum_piece (L : Layout S X) (T : X → K) (n : ℕ) :
    ∑ q : Sector L n, piece q T = tpow T n := sum_mask _

lemma total_piece [Nonempty X] {s} (hs : IsScore L s)
    {q : Sector L n} {T : X → K} {x} (hx : piece q T x ≠ 0) :
    total s n x = total s n (sample q) :=
  total_mask hs (right_ne_zero_of_mul hx)

end

/-! ### Sector formula -/

variable [Nonempty X]
variable {v : Profile} {T : X → ℂ} {s : X → ℝ} {b : ℝ}

/-- Asymptotic sector decomposition estimate, also useful with custom
decompositions. -/
lemma rate_le_of_tickets {A : Layout Plane X} (hb : 0 ≤ b) (I : Type) [Finite I]
    (h : ∀ n : ℕ, 0 < n → ∃ (J : Type) (_ : Fintype J) (w : J → (Fin n → X) → ℂ),
      bits J ≤ bits (I → Fin (n+1)) ∧ (∑ i, w i) = tpow T n ∧
      ∀ i, ∃ c, (∀ x, w i x ≠ 0 → total s n x ≤ c) ∧
        v.ρ (A.pow n) (w i) * Real.exp c ≤ b ^ n) :
    rate v A T s ≤ b := by
  let B := A.finite_supp.toFinset
  refine Profile.le_of_slow I hb (v.overhead_nn B) (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, pow_zero, one_mul]
    exact Real.one_le_rpow (by norm_num) (mul_nonneg (v.overhead_nn B) (bits_nonneg _))
  rw [← rate_pow]
  obtain ⟨J, _, w, hJ, hw, he⟩ := h n hn
  have hB : (A.pow n).supp ⊆ B := (A.supp_pow n).trans (by simp [B])
  refine (rate_le_ticket hB w (pow_nonneg hb n) hw he).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hJ (v.overhead_nn B))) (pow_nonneg hb n)

lemma rate_le_of_sector {A : Layout Plane X} (hs : IsScore L s)
    (hb : 0 ≤ b)
    (h : ∀ n, 0 < n → ∀ q : Sector L n,
      v.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n) :
    rate v A T s ≤ b :=
  rate_le_of_tickets hb (Keys L) fun n hn =>
    ⟨Sector L n, inferInstance, fun q => piece q T, le_rfl, sum_piece ..,
     fun q => ⟨_, fun _ hx => (total_piece hs hx).le, h n hn q⟩⟩

variable {A : Layout Plane X}

/-! ### Convex geometry -/

/-- Conic convexity of a profile (unscored). All layouts are abstract,
positioned by maps into the plane. Includes positive homogeneity:
decomposing `a • p` semi-trivially gives one direction, then writing
`p` in terms of `a • p` gives the reverse. -/
def Conic (v : Profile) : Prop :=
  ∀ {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (T : X → ℂ)
  (p q : S → Plane) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    v.log (L.map fun i => a • p i + b • q i) T ≤
      a * v.log (L.map p) T + b * v.log (L.map q) T

lemma fee_plain (v : Profile) (A : Layout Plane X) (T : X → ℂ) :
    fee v A T 0 = Real.log (v.ρ A T) := by rw [fee, rate_plain]

@[simp] lemma fee_zero (v : Profile) (A : Layout Plane X) (s) : fee v A 0 s = 0 := by
  rw [fee, rate_zero, Real.log_zero]

omit [Finite X] [Nonempty X] in
lemma logρ_eq (v : Profile) (A : Layout Plane X) (T) :
    Real.log (v.ρ A T) = v.log A T * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne').symm

lemma logρ_const (v : Profile) (L : Layout S X) (z : Plane) (T : X → ℂ) :
    Real.log (v.ρ (L.map fun _ => z) T) = 0 := by
  by_cases h : T = 0
  · rw [h, v.zero, Real.log_zero]
  have ha : (L.map fun _ => z).At z T := fun _ _ e =>
    congrArg T (L.separate fun i => e i rfl)
  rw [le_antisymm (v.le_one ha.pure) (v.one_le _ h), Real.log_one]

end OAI.NumberTheory.Transcendence.PeriodRelations.Score
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_PeriodRelations_TotalSpace
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Total space of line bundles

`Tot L` is a choice of total space of a family of line bundles (tuples of vectors).
Its coordinate functions live in pulled-back lines. This file develops construction and API
from universal properties and identifies total spaces as affine space where all lines have
frames. See `TotalSpaceExists` for availability when the family is finite.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.PeriodRelations

variable {ι : Type} {X Y Z : Scheme.{0}}

/-- A total space of the family `L`. -/
structure Tot (L : ι → X.Line) where
  space : Scheme.{0}
  π : space ⟶ X
  coord (i : ι) : space.Raw
  reg (i : ι) : (π.lineMap (L i)).Reg (coord i)
  universal {Y : Scheme.{0}} (f : Y ⟶ X) (s : ι → Y.Raw)
      (hs : ∀ i, (f.lineMap (L i)).Reg (s i)) :
    ∃ g : Y ⟶ space, g ≫ π = f ∧ ∀ i, g.rawMap (coord i) = s i
  hom_ext {Y : Scheme.{0}} {f g : Y ⟶ space}
      (hπ : f ≫ π = g ≫ π) (hc : ∀ i, f.rawMap (coord i) = g.rawMap (coord i)) : f = g

def TotalSpaceExists : Prop :=
  ∀ {ι : Type} [Finite ι] {X : Scheme.{0}} (L : ι → X.Line), Nonempty (Tot L)

namespace Tot

variable {L : ι → X.Line} (T : Tot L)

section
variable (f : Y ⟶ X) (s : ι → Y.Raw) (hs : ∀ i, (f.lineMap (L i)).Reg (s i))

def lift (hs : ∀ i, (f.lineMap (L i)).Reg (s i)) : Y ⟶ T.space :=
  (T.universal f s hs).choose

@[reassoc (attr := simp)]
theorem lift_π : T.lift f s hs ≫ T.π = f :=
  (T.universal f s hs).choose_spec.1

@[simp] theorem lift_coord (i : ι) : (T.lift f s hs).rawMap (T.coord i) = s i :=
  (T.universal f s hs).choose_spec.2 i

end

/-- Pullback. -/
abbrev pullOfSquare (f : Y ⟶ X) (p : Z ⟶ Y) (q : Z ⟶ T.space)
    (h : IsPullback p q f T.π) : Tot (fun i => f.lineMap (L i)) where
  space := Z
  π := p
  coord i := q.rawMap (T.coord i)
  reg i := by
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, h.w]
    simpa using (T.reg i).pull q
  universal g s hs := by
    obtain ⟨l, hl, hl'⟩ := T.universal (g ≫ f) s fun i => by simpa using hs i
    refine ⟨h.lift g l hl.symm, h.lift_fst .., fun i => ?_⟩
    rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, h.lift_snd, hl']
  hom_ext {W a b} hp hc := by
    apply h.hom_ext hp
    apply T.hom_ext
    · rw [Category.assoc, Category.assoc, ← h.w, ← Category.assoc, hp, Category.assoc]
    · simpa using hc

abbrev pull (f : Y ⟶ X) : Tot (fun i => f.lineMap (L i)) :=
  T.pullOfSquare f _ _ (.of_hasPullback _ _)

/-- Canonical isomorphism. -/
def iso (U : Tot L) : T.space ≅ U.space where
  hom := U.lift T.π T.coord T.reg
  inv := T.lift U.π U.coord U.reg
  hom_inv_id := T.hom_ext (by simp) (by simp)
  inv_hom_id := U.hom_ext (by simp) (by simp)

@[reassoc (attr := simp)]
theorem iso_hom_π (U : Tot L) : (T.iso U).hom ≫ U.π = T.π :=
  U.lift_π _ _ T.reg

@[reassoc (attr := simp)]
theorem iso_inv_π (U : Tot L) : (T.iso U).inv ≫ T.π = U.π :=
  T.lift_π _ _ U.reg

@[simp]
theorem iso_hom_coord (U : Tot L) (i : ι) :
    (T.iso U).hom.rawMap (U.coord i) = T.coord i :=
  U.lift_coord _ _ T.reg i

@[simp]
theorem iso_inv_coord (U : Tot L) (i : ι) :
    (T.iso U).inv.rawMap (T.coord i) = U.coord i :=
  T.lift_coord _ _ U.reg i

end Tot
end OAI.NumberTheory.Transcendence.PeriodRelations
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_QC_Presentations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generators and presentations are categorical

For comparison with Mathlib. We show that the concrete notions on an
open set (generators, presentations) admit categorical interpretations
on the subspace. Category instances are scoped.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC.Bridge

open CategoryTheory Limits

open ModSh

universe u
variable {X : Type} [TopologicalSpace X] {R : RingSh.{0,u} (TopSite X)}

scoped instance instCategoryModSh : Category (ModSh.{0,u,u} R) where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp := Hom.comp_id
  comp_id := Hom.id_comp
  assoc _ _ _ := (Hom.comp_assoc ..).symm

/-! ## The restricted free module represents a coproduct -/

end QC.Bridge
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorPrice_Tensor
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

variable {K S S' S'' I X Y : Type} [Field K]

variable {r s t : Raw K S}

/-! ### Commutative monoid -/

namespace Raw

/-! ### Mapping sites -/

lemma map_map (f : S → S') (g : S' → S'') (r : Raw K S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L r.val) (Layout.map_comp ..).symm

lemma map_id (r : Raw K S) : r.map id = r :=
  congrArg (fun L => of L r.val) (Layout.map_id _)

end Raw

lemma Raw.exists_ne (h : r.obj ≠ 0) : ∃ i, r.val i ≠ 0 := by
  by_contra! g
  exact h (obj_zero.mpr (funext g))

lemma Raw.iso_of (h : r.obj = s.obj) (z : r.obj ≠ 0) : r.Iso s :=
  (obj_eq.mp h).resolve_right fun hz => z (obj_zero.mpr hz.1)

instance instNontrivialObj : Nontrivial (Obj K S) :=
  ⟨1, 0, fun h => one_ne_zero (congrFun ((Raw.obj_zero (r := .one K S)).mp h) ())⟩

lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj K S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)

lemma Obj.map_id (x : Obj K S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)

instance instNoZeroDivisorsObj : NoZeroDivisors (Obj K S) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj,Raw.obj_zero] at h
    by_contra! g
    obtain ⟨i,hi⟩ := Raw.exists_ne g.1
    obtain ⟨j,hj⟩ := Raw.exists_ne g.2
    exact mul_ne_zero hi hj (congrFun h (i,j))

/-! ### Restriction -/

namespace Obj

variable {x y z a b : Obj K S}

lemma Res.zero (x : Obj K S) : x.Res 0 := by
  induction x using Obj.induct
  rw [← Raw.zero_obj,res_obj]
  exact Raw.res_zero _ rfl

lemma Res.mul (h : x.Res y) (g : a.Res b) : (x * a).Res (y * b) := by
  induction x using Obj.induct; induction y using Obj.induct
  induction a using Obj.induct; induction b using Obj.induct
  rw [← Raw.prod_obj, ← Raw.prod_obj,res_obj]
  exact (res_obj.mp h).tmul (res_obj.mp g)

lemma Res.ne (h : x.Res y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  obtain ⟨r,rfl⟩ := y.exists_rep
  rw [← Raw.zero_obj,res_obj] at h
  obtain ⟨_,_,e⟩ := h
  exact hy (Raw.obj_zero.mpr (funext fun i => by rw [e]; simp [Raw.zero,Raw.of]))

lemma Res.pure (hx : x ≠ 0) (h : r.lay.Pure r.val) : x.Res r.obj := by
  obtain ⟨s,rfl⟩ := x.exists_rep
  obtain ⟨i,hi⟩ := Raw.exists_ne hx
  rw [res_obj]
  have eq : r.val = fun j => s.val i * ((s.val i)⁻¹ * r.val j) := by
    funext j; rw [mul_inv_cancel_left₀ hi]
  rw [eq]
  exact Layout.res_pull_mul (f := fun _ => i) s.val (fun k _ _ _ => s.lay.refl k i)
    ((r.lay.pure_const _).mul h)

lemma Res.map (h : x.Res y) (f : S → S') : (Obj.map f x).Res (Obj.map f y) := by
  induction x using Obj.induct; induction y using Obj.induct
  rw [← Raw.map_obj, ← Raw.map_obj,res_obj]
  exact (res_obj.mp h).map f

lemma Res.pow (h : x.Res y) (n : ℕ) : (x^n).Res (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

/-! ### Supports -/

lemma supp_obj (hr : r.obj ≠ 0) : r.obj.supp = r.lay.supp := by
  rw [supp, ite_eq_right hr]
  obtain ⟨e,he,_⟩ := Raw.iso_of (Quotient.out_eq r.obj).symm hr
  apply Set.Subset.antisymm
  · rintro i ⟨x,y,h⟩
    refine ⟨e.symm x, e.symm y, fun g => h ?_⟩
    simpa using he i g
  · rintro i ⟨x,y,h⟩
    refine ⟨e x, e y, fun g => h ?_⟩
    simpa using he.symm i g

lemma supp_obj_le (r : Raw K S) : r.obj.supp ⊆ r.lay.supp := by
  by_cases h : r.obj = 0
  · simp [h]
  · exact Set.Subset.rfl.trans (supp_obj h).subset

lemma finite_supp (x : Obj K S) : x.supp.Finite := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact r.lay.finite_supp.subset (supp_obj_le _)

lemma map_congr {f g : S → S'} (h : Set.EqOn f g x.supp) : map f x = map g x := by
  by_cases z : x = 0
  · simp [z]
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [supp_obj z] at h
  exact congrArg (fun L => (Raw.of L r.val).obj) (r.lay.map_congr h)

end Obj

/-! ### Wires and labels -/

namespace Raw

variable (K)

variable (a b : S) [Finite X]

lemma map_edge (f : S → S') : (edge K a b X).map f = edge K (f a) (f b) X := by
  refine congrArg (fun L => of L (wire X K))
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]

variable [Finite I]

lemma label_pow (f : I → S) (n : ℕ) :
    (label K f X).obj ^ n = (label K f (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine .inl ⟨Equiv.piComm (fun _ _ => X),
    fun _ _ _ h i g => funext (fun j => h j i g), ?_⟩
  intro p
  change ∏ j, shared I X K (p j) = shared I _ K (fun i j => p j i)
  simp [shared, Finset.prod_boole, funext_iff]
  exact if_congr (forall_comm.trans (forall_congr' fun _ => forall_comm)) rfl rfl

end Raw

/-! ### Base change -/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorPrice_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

variable {K S S' S'' I X Y : Type} [Field K]

open Filter Topology
open scoped Pointwise

/-- A dual ticketing of `t` by objects in `A`: choose at most
`2^b` terms, realized in the same layout, such that any short dual
vector annihilating them annihilates the target. -/
def Tests (A : Set (Obj K S)) (c b : ℝ)
    [Fintype X] (L : Layout S X) (t : X → K) : Prop :=
  ∃ W : Finset (X → K), (W.card : ℝ) ≤ 2 ^ b ∧
    (∀ w ∈ W, (Raw.of L w).obj ∈ A) ∧
    ∀ f : X → K, (∀ x, ShortEntry c (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0

/-- Dual ticket. Test in any representative (equivalent, test
in some representative). -/
def DualBound (A : Set (Obj K S)) (c b : ℝ) (x : Obj K S) : Prop :=
  ∀ (X) [Fintype X] (L : Layout S X) (t : X → K),
    (Raw.of L t).obj = x → Tests A c b L t

/-- Alphabet of packets, tagged by length. -/
abbrev Alpha (K S : Type) [Field K] := Set (ℕ × Obj K S)

/-- Words of total length n using positive-length packets. -/
def Words (A : Alpha K S) (n : ℕ) : Set (Obj K S) :=
  {x | ∃ (I : Type) (_ : Fintype I) (l : I → ℕ) (w : I → Obj K S),
    (∀ i, 0 < l i) ∧ (∀ i, (l i, w i) ∈ A) ∧ ∑ i, l i = n ∧ ∏ i, w i = x}

/-- Primitive packets. -/
def Packets (U : Set (Obj K S)) : Alpha K S :=
  {p | ∃ y ∈ U ^ p.1, y.Res p.2}

/-- Purchase of singular `x` from a menu `U`. -/
def AsymptoticSpan (x : Obj K S) (U : Set (Obj K S)) : Prop :=
  ∀ c : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ A : Alpha K S, A.Finite ∧ A ⊆ Packets U ∧
      ∀ᶠ n in atTop, DualBound (Words A n) (c*n) (ε*n) (x^n)

/-- Asymptotic transaction. Includes closure under spectators,
restrictions and site maps as part of the test. -/
def AsymptoticOrder (U V : Set (Obj K S)) : Prop :=
  ∀ (T) [Finite T] [Nonempty T] (f : S → T) (m : ℕ) x,
    x ∈ (Obj.map f '' U)^m → ∀ s z : Obj K T, (s * x).Res z →
    AsymptoticSpan z ({s} * (Obj.map f '' V)^m)

/-- Live menu (can include zero harmlessly). -/
def Live (U : Set (Obj K S)) := ∃ x ∈ U, x ≠ 0

/-- Predicate for log price (in bits; by convention log price of zero
is assigned 0, as a dummy value). -/
structure IsPrice (p : Obj K S → ℝ) : Prop where
  zero : p 0 = 0
  nonneg (x) : 0 ≤ p x
  mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y
  res {x y} : x.Res y → p y ≤ p x
  tx {x V} : V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V, p x ≤ p y

/-- Log prices, as subtype. -/
def Price (K S : Type) [Field K] := {p : Obj K S → ℝ // IsPrice p}

instance instCoeFunPriceForallObjReal : CoeFun (Price K S) fun _ => Obj K S → ℝ := ⟨Subtype.val⟩
instance instTopologicalSpacePrice : TopologicalSpace (Price K S) := by unfold Price; infer_instance

namespace Price

variable (p : Price K S)

@[ext]
lemma ext {p q : Price K S} (h : ∀ x, p x = q x) : p = q := Subtype.ext (funext h)

lemma spec : IsPrice (p : Obj K S → ℝ) := p.2

@[simp] lemma zero : p 0 = 0 := p.spec.zero

lemma nonneg (x) : 0 ≤ p x := p.spec.nonneg x

lemma mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y := p.spec.mul

lemma res {x y} : x.Res y → p y ≤ p x := p.spec.res

lemma tx {x V} : V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V, p x ≤ p y := p.spec.tx

@[simp] lemma one : p 1 = 0 := by
  have := p.mul (x := 1) (y := 1) one_ne_zero one_ne_zero
  rwa [one_mul, eq_comm, add_eq_left] at this

lemma mul_le (x y) : p (x*y) ≤ p x + p y := by
  by_cases hx : x = 0
  · simpa [hx] using p.nonneg y
  by_cases hy : y = 0
  · simpa [hy] using p.nonneg x
  exact (p.mul hx hy).le

@[simp] lemma pow (x) (n : ℕ) : p (x^n) = n * p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ, p.mul (pow_ne_zero _ h) h, ih, Nat.cast_succ, add_mul, one_mul]

/-- Wire distance. -/
def d (a b : S) := p (Raw.edge K a b (Fin 2)).obj

/-- Width. -/
def width [Finite I] (g : I → S) := p (Raw.label K g (Fin 2)).obj

/-- Exponential units. -/
def ρ (x : Obj K S) : ℝ := if x = 0 then 0 else 2 ^ p x

@[simp] lemma ρ_zero : p.ρ 0 = 0 := by simp [ρ]

@[simp] lemma ρ_one : p.ρ 1 = 1 := by simp [ρ]

end Price

/-! ### Changing the sites and scale -/

lemma AsymptoticOrder.map {U V : Set (Obj K S)} (h : AsymptoticOrder U V) (f : S → S') :
    AsymptoticOrder (Obj.map f '' U) (Obj.map f '' V) := by
  intro T _ _ g m
  rw [Set.image_image, Set.image_image]
  have eq : _ := funext (Obj.map_map (K := K) f g)
  simp_rw [eq]
  exact h T _ m

lemma Live.map {U : Set (Obj K S)} (h : Live U) (f : S → S') : Live (Obj.map f '' U) :=
  let ⟨x,hx,z⟩ := h
  ⟨Obj.map f x, ⟨_,hx,rfl⟩, by simpa using z⟩

def Price.pull (p : Price K S') (f : S → S') : Price K S :=
  ⟨fun x => p (Obj.map f x), {
    zero := by simp
    nonneg := fun _ => p.nonneg _
    mul := by
      intro x y hx hy
      rw [map_mul]
      exact p.mul (by simpa using hx) (by simpa using hy)
    res := fun h => p.res (h.map _)
    tx := by
      intro x V hf hl h
      obtain ⟨_, ⟨y,hy,rfl⟩,g⟩ := p.tx (hf.image _) (hl.map f)
        (x := Obj.map f x) (by simpa using h.map f)
      exact ⟨_,hy,g⟩
  }⟩

@[simp] lemma Price.pull_apply (p : Price K S') (f : S → S') (x) :
    p.pull f x = p (Obj.map f x) := rfl

lemma Price.pull_comp (p : Price K S'') (f : S → S') (g : S' → S'') :
    p.pull (g ∘ f) = (p.pull g).pull f := by
  ext x
  simp [Obj.map_map]

namespace Price

variable (p : Price K S)

@[simp] lemma d_pull (f : S' → S) (a b) : (p.pull f).d a b = p.d (f a) (f b) := by
  simp only [d,pull_apply]
  rw [← Raw.map_obj,Raw.map_edge]

def scale (c : ℝ) (h : 0 ≤ c) : Price K S :=
  ⟨fun x => c * p x, {
    zero := by simp
    nonneg := fun _ => mul_nonneg h (p.nonneg _)
    mul := by intro x y hx hy; rw [p.mul hx hy, mul_add]
    res := fun g => mul_le_mul_of_nonneg_left (p.res g) h
    tx := by
      intro x V hf hl t
      obtain ⟨y,hy,g⟩ := p.tx hf hl t
      exact ⟨_,hy,mul_le_mul_of_nonneg_left g h⟩
  }⟩

@[simp] lemma scale_apply (c h x) : p.scale c h x = c * p x := rfl

@[simp] lemma d_scale (c h a b) : (p.scale c h).d a b = c * p.d a b := rfl

@[simp] lemma width_scale [Finite I] (c h) (g : I → S) :
    (p.scale c h).width g = c * p.width g := rfl

instance instZero : Zero (Price K S) := ⟨⟨fun _ => 0, {
  zero := rfl
  nonneg := fun _ => le_rfl
  mul := by intros; simp
  res := fun _ => le_rfl
  tx := by
    rintro x V _ ⟨y,h,_⟩ _
    exact ⟨y,h,le_rfl⟩
}⟩⟩

@[simp] lemma zero_apply (x) : (0 : Price K S) x = 0 := rfl

instance instNonempty : Nonempty (Price K S) := ⟨0⟩

/-! ### Pointwise topology -/

lemma continuous_val : Continuous (fun p : Price K S => (p : Obj K S → ℝ)) :=
  continuous_subtype_val

lemma continuous_eval (x) : Continuous (fun p : Price K S => p x) :=
  (continuous_apply x).comp continuous_val

lemma continuous_d (a b : S) : Continuous (fun p : Price K S => p.d a b) :=
  continuous_eval _

instance instT2Space : T2Space (Price K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsPrice p})

lemma closed : IsClosed {p : Obj K S → ℝ | IsPrice p} := by
  rw [← closure_subset_iff_isClosed]
  intro q h
  let D := {p : Obj K S → ℝ | IsPrice p}
  have aux (E : Set _) (hc : IsClosed E) (hs : D ⊆ E) : q ∈ E :=
    closure_minimal hs hc h
  have e (x) : Continuous (fun p : Obj K S → ℝ => p x) := continuous_apply x
  exact {
    zero := aux {p | p 0 = 0} (isClosed_eq (continuous_apply _) continuous_const)
      (fun _ g => g.zero)
    nonneg := fun x =>
      aux {p | 0 ≤ p x} (isClosed_le continuous_const (continuous_apply _))
        (fun _ g => g.nonneg _)
    mul := fun {x y} hx hy =>
      aux {p | p (x*y) = p x + p y}
        (isClosed_eq (continuous_apply _) ((e x).add (e y)))
        (fun _ g => g.mul hx hy)
    res := fun {x y} hxy =>
      aux {p | p y ≤ p x}
        (isClosed_le (continuous_apply _) (continuous_apply _)) (fun _ g => g.res hxy)
    tx := fun {x V} hf hl t =>
      aux {p | ∃ y ∈ V, p x ≤ p y} (by
        have eq : {p : Obj K S → ℝ | ∃ y ∈ V, p x ≤ p y} =
            ⋃ y ∈ V, {p | p x ≤ p y} := by ext; simp
        rw [eq]
        exact hf.isClosed_biUnion fun y _ => isClosed_le (e x) (e y))
        (fun _ g => g.tx hf hl t)
  }

end Price

/-! ### Main interface -/

/--
Auxiliary law package for the Schanuel proof. Absolute,
including existence crucial to the argument (wire metric is the
Euclidean plane on some dual price).
-/
class Laws : Prop where

  /-- General purchase introduction. To prove a purchase:
  at each accuracy it suffices to ticket at sufficiently large
  multiples of some fixed block size. Even packets known to be
  purchasable suffice. -/
  splice {K S : Type} [Field K] (x : Obj K S) (V : Set (Obj K S)) (hl : Live V)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ (J : ℕ), 0 < J ∧
        ∃ (A : Alpha K S), A.Finite ∧
        (∀ m y, (m,y) ∈ A → 0 < m → AsymptoticSpan y (V^m)) ∧
        ∀ᶠ n in atTop,
          DualBound (Words A (J*n)) (c * (J*n : ℕ)) (ε * (J*n : ℕ)) (x^(J*n))) :
    AsymptoticSpan x V

  /-- Tropical separation implies transactions, including all spectators. -/
  compare {K S : Type} [Field K] [Finite S] [Nonempty S]
    (U V : Set (Obj K S)) (hu : U.Finite) (hu' : Live U)
    (hv : V.Finite) (hv' : Live V)
    (h : ∀ (p : Price K S) x, x ∈ U → ∃ y ∈ V, p x ≤ p y) :
    AsymptoticOrder U V

  /-- Wire geometry, also on infinite site sets. -/
  wirelaws {K S : Type} [Field K] (σ : K →+* ℂ) (p : Price K S) :
    WireGeometry.WireLaws p.d

  /-- Add fresh sites; impose convexity constraints along a pair of
  retractions. This is simultaneous, with no loss in accuracy.
  In particular one can insert metric segments. -/
  stretch {K S T : Type} [Field K]
    [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)

  /-- Planar prices exist despite dual obstruction tests only asking about
  small functionals. -/
  plane (K : Type) [Field K] [NumberField K] : ∃ p : Price K Plane, p.d = dist

  compact {K S : Type} [Field K] (D : S → S → ℝ) :
    IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b}

  /-- Extend exactly on complex tensors. Fit to ordinary profile
  formalism (for Plane) below. -/
  lift {K S : Type} [Field K] (σ : K →+* ℂ) (p : Price K S) :
    ∃ q : Price ℂ S, ∀ x, q (Obj.base σ x) = p x
  profile (p : Price ℂ Plane) :
    ∃ v : Flat.Profile, ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) t,
      v.ρ L t = p.ρ (Raw.of L t).obj

  /-- Sharp sum cost at the actual site set. -/
  summation {K S : Type} [Field K] (p : Price K S)
    {X I J : Type} [Finite X] [Finite I] [Fintype J] [Nonempty J]
    (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J

  wire {K S : Type} [Field K] (p : Price K S)
    (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p (Raw.edge K a b X).obj = p.d a b * bits X

  label {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Finite I] (g : I → S)
    (X : Type) [Finite X] [Nonempty X] :
    p (Raw.label K g X).obj = p.width g * bits X

  width_mono {K S : Type} [Field K] (p : Price K S)
    {I J : Type} [Finite I] [Finite J] (f : I → S) (g : J → S)
    (h : Set.range f ⊆ Set.range g) :
    p.width f ≤ p.width g

  d_width {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Finite I] (g : I → S) (i j : I) :
    p.d (g i) (g j) ≤ p.width g

  width_star {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Fintype I] (g : I → S) (a : S) :
    p.width g ≤ ∑ i, p.d a (g i)

  /-- Format bound via width. -/
  cost {K S : Type} [Field K] (p : Price K S)
    (r : Raw K S) {I : Type} [Finite I] (g : I → S) (h : r.lay.supp ⊆ Set.range g) :
    p r.obj ≤ p.width g * bits r.X

  colocate {K S T : Type} [Field K] (p : Price K T)
    (x : Obj K S) (a : T) : p (Obj.map (fun _ => a) x) = 0

  move {K S T : Type} [Field K] (p : Price K T)
    (r : Raw K S) (s : Finset S) (hs : r.lay.supp ⊆ s) (f g : S → T) :
    p (Obj.map f r.obj) ≤ p (Obj.map g r.obj) + (∑ i ∈ s, p.d (f i) (g i)) * bits r.X

/-! ### High-level API -/

variable [Laws]

namespace Price

variable (p : Price K S)

omit [Laws] in
lemma d_nonneg (a b) : 0 ≤ p.d a b := p.nonneg _

omit [Laws] in
lemma width_nonneg [Finite I] (g : I → S) : 0 ≤ p.width g := p.nonneg _

end Price

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_Cube_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor
open TensorPrice
open Filter Topology
open scoped Classical BigOperators

variable {K S : Type} [Field K]

/--
Coarse data for amplification. Boundary sites mapped to the plane,
and a neighborhood for prices on them; β the reference scaffold
expense and C a budget for scaffold size.
-/
structure Outline (H : Price K Plane) where
  B : Type
  [fintype : Fintype B]
  [nonempty : Nonempty B]
  b : B → Plane
  unit : ∃ i j, dist (b i) (b j) = 1
  U : Set (Price K B)
  nhds : U ∈ 𝓝 (H.pull b)
  β : ℝ
  nonneg : 0 ≤ β
  C : ℕ

attribute [instance] Outline.fintype Outline.nonempty

/--
The fine device. For a boundary B. Some hidden sites, tiles placed on
hidden sites and a scaffold tensor.
-/
structure Device (K S B : Type) [Field K] where
  N : ℕ
  J : ℕ
  Npos : 0 < N
  Jpos : 0 < J
  Tile : Type
  [tiles : Fintype Tile]
  card : Fintype.card Tile = N*J
  X : Type
  [hidden : Fintype X]
  tile : Tile → S → X
  scaffold : Raw K (B ⊕ X)
  live : scaffold.obj ≠ 0
  indicator : ∀ x, scaffold.val x = 0 ∨ scaffold.val x = 1

attribute [instance] Device.tiles Device.hidden

def Device.place {B : Type} (d : Device K S B) (i : d.Tile) :
    Obj K S →*₀ Obj K (B ⊕ d.X) :=
  Obj.map (Sum.inr ∘ d.tile i)

/--
Behavior contracts:
* Sparse scaffold.
* Lower price over T (plus scaffold) on all extensions;
* Matching (up to small costs) upper price over a finite menu L on
  some extension; even with extra boundary sites and reindexing B.
  The error allowances are local, per-tile, and their average is at most 1.
* Rough upper price away from U.
-/
structure Good {H : Price K Plane} (w : Outline H) (s : S → Plane) (T : Obj K S)
    (L : Finset (Obj K S)) (d : Device K S w.B) : Prop where
  sparse : (Function.support d.scaffold.val).ncard ≤ 2 ^ (w.C * d.J)
  lower (q : Price K (w.B ⊕ d.X)) : q.pull Sum.inl ∈ w.U →
    d.J * (w.β + H.pull s T - 1) ≤
      q d.scaffold.obj + ∑ i, q (d.place i T)
  upper {B' : Type} [Finite B'] (f : w.B → B') (p : Price K B') : p.pull f ∈ w.U →
    ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ d.J * (w.β + 1) ∧
      ∃ e : d.Tile → ℝ, (∀ i, 0 ≤ e i) ∧ (∑ i, e i) ≤ (d.N:ℝ)*d.J ∧
        ∀ i, ∀ W ∈ L, d.N * q (d.place i W) ≤ H.pull s W + e i
  rough {B' : Type} (f : w.B → B') (p : Price K B') :
    ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ (w.C:ℝ)*d.J*p.width f ∧
        ∀ i W, q (d.place i W) = 0

/--
Square-style amplification ability for a price on the plane.
For any testing placement, object and menu, obtain a boundary
then arbitrarily fine good devices.
-/
def Square (H : Price K Plane) : Prop :=
  ∀ {S : Type} [Finite S] [Nonempty S] (s : S → Plane)
    (T : Obj K S) (L : Finset (Obj K S)),
    ∃ w : Outline H, ∀ t : ℕ, ∃ d : Device K S w.B, t ≤ d.N ∧ Good w s T L d

def Amplification : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ),
    ∃ H : Price K Plane, H.d = dist ∧ Square H ∧
      ∃ v : Flat.Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧
        ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → K),
          v.ρ L (σ ∘ T) = H.ρ (Raw.of L T).obj

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_Cube_Geodesic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

open Tensor Tensor.WireGeometry TensorPrice Set Filter Topology
open scoped Classical unitInterval

variable {K S T : Type} [Field K]

/-- A subset of the laws for a fixed field. -/
class Geometry (K : Type) [Field K] : Prop where
  wirelaws {S : Type} (p : Price K S) : WireLaws p.d
  compact {S : Type} (D : S → S → ℝ) :
    IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b}
  stretch {S T : Type} [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)

lemma pull_id (p : Price K S) : p.pull id = p := by
  ext; rw [Price.pull_apply, Obj.map_id]

lemma dist_pull (p : Price K T) (f : S → T) :
    (p.pull f).d = Distance.pull p.d f :=
  funext fun a => funext fun b => Price.d_pull _ _ a b

lemma lift_obj {A : Type} [Nonempty A] (x : Obj K S) (e : A → S)
    (h : x.supp ⊆ range e) : ∃ y : Obj K A, Obj.map e y = x := by
  use Obj.map (Function.invFun e) x
  rw [Obj.map_map, Obj.map_congr (f := e ∘ Function.invFun e) (g := id)
      (fun _ hi => Function.invFun_eq (h hi)), Obj.map_id]

lemma finite_source [Nonempty S] (x : Obj K S) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (e : A → S) (y : Obj K A), Obj.map e y = x := by
  let a := Classical.arbitrary S
  let s := insert a x.supp
  have : Nonempty s := ⟨⟨a, mem_insert ..⟩⟩
  exact ⟨s, x.finite_supp.insert _, this, Subtype.val,
    lift_obj x _ (fun _ hi => ⟨⟨_, Or.inr hi⟩, rfl⟩)⟩

variable [Geometry K]

/-- The distance matrix depends properly on price, even on infinite site sets. -/
theorem proper [Nonempty S] : IsProperMap (Price.d : Price K S → Distance S) := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr
    ⟨continuous_pi fun _ => continuous_pi fun _ => Price.continuous_d .., ?_⟩
  intro F d hd
  have lim (x : Obj K S) : ∃ r, Tendsto (fun p : Price K S => p x) F (𝓝 r) := by
    obtain ⟨A, _, _, e, y, rfl⟩ := finite_source x
    let P (p : Price K S) := p.pull e
    have bound : ∀ᶠ p in F, ∀ a b, (P p).d a b ≤ d (e a) (e b) + 1 := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      unfold P; simp only [Price.d_pull]
      exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd (e a)) (e b) (ge_mem_nhds (lt_add_one _))
    obtain ⟨q, _, h⟩ := (Geometry.compact (K := K) fun a b => d (e a) (e b) + 1)
      |>.ultrafilter_le_nhds (F.map P) (le_principal_iff.mpr bound)
    exact ⟨_, ((Price.continuous_eval y).tendsto q).comp (show Tendsto P F (𝓝 q) from h)⟩
  choose p hp using lim
  exact ⟨⟨p, Price.closed.mem_of_tendsto (tendsto_pi_nhds.mpr hp) (Eventually.of_forall Price.spec)⟩,
    tendsto_id'.mp (IsInducing.subtypeVal.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hp))⟩

/-- Stretch, with incidence conclusion. -/
theorem stretch [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      (∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)) ∧
      ∀ z, Between q.d (i (f z)) (i (g z)) z t := by
  obtain ⟨q, eq, h⟩ := Geometry.stretch p i f g hf hg t ht
  refine ⟨q, eq, h, fun z => ?_⟩
  have d (x y) : q.d x y ≤ (1-t)*p.d (f x) (f y) + t*p.d (g x) (g y) := by
    rw [← Price.d_pull, ← Price.d_pull]
    exact h _
  have a := d (i (f z)) z
  have b := d z (i (g z))
  have e : q.d (i (f z)) (i (g z)) = p.d (f z) (g z) := by rw [← Price.d_pull, eq]
  rw [hf, hg, (Geometry.wirelaws p).self] at a b
  have c := (Geometry.wirelaws q).triangle (i (f z)) z (i (g z))
  unfold Between
  rw [e] at c ⊢
  constructor <;> linarith only [a, b, c]

theorem addSite [Finite S] [Nonempty S] (p : Price K S) (a b : S)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ q : Price K (Option S), q.pull some = p ∧ Between q.d (some a) (some b) none t :=
  let ⟨q, e, _, h⟩ := stretch p some (·.getD a) (·.getD b) (fun _ => rfl) (fun _ => rfl) ht
  ⟨q, e, h none⟩

def family (K : Type) [Field K] [Geometry K] : Family where
  good {S} _ _ d := ∃ p : Price K S, p.d = d
  closed _ _ _ := proper.isClosed_range
  pull := by
    rintro _ _ _ _ _ _ _ ⟨p, rfl⟩ f; exact ⟨_, dist_pull p f⟩
  smul := by
    rintro _ _ _ _ ⟨p, rfl⟩ s hs; exact ⟨p.scale s hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨p, rfl⟩ a b t ht
    obtain ⟨q, e, h⟩ := addSite p a b ht
    exact ⟨q.d, ⟨q, rfl⟩, by rw [← dist_pull, e], h⟩
  laws := by
    rintro _ _ _ _ ⟨p, rfl⟩; exact Geometry.wirelaws p

/-! ### Compactness construction of geodesic hulls
Variation of the construction in WireGeometry.Realize, keeping prices.
-/

open Term

def request (K : Type) [Field K] : Term S → Set (Price K (Term S))
  | .leaf _ => univ
  | .join a b t => {q | Between q.d a b (join a b t) t}

variable [Laws]

omit [Geometry K] in
lemma pull_le (p : Price K T) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0)
    (x : Obj K S) : p.pull f x ≤ p.pull g x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  simpa [h] using Laws.move p r (r.lay.finite_supp.toFinset) (by simp) f g

lemma pull_eq (p : Price K T) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0) :
    p.pull f = p.pull g :=
  Price.ext fun x => (pull_le p f g h x).antisymm (pull_le _ _ _
    (fun i => ((Geometry.wirelaws p).comm ..).trans (h i)) _)

/-! ### Joint convexity of price -/

lemma joint_finite [Finite S] [Finite T] [Nonempty T]
    (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  obtain ⟨q, rfl, h, h'⟩ := stretch p Sum.inl (Sum.elim id a) (Sum.elim id b)
    (fun _ => rfl) (fun _ => rfl) ht
  have laws := Geometry.wirelaws q
  have eq : q.pull (Sum.inl ∘ c) = q.pull Sum.inr := by
    apply pull_eq
    intro i
    have bet : Between q.d (.inl (a i)) (.inl (b i)) (.inl (c i)) t := by
      simpa only [Between, Price.d_pull] using hb i
    have bet' : Between q.d (.inl (a i)) (.inl (b i)) (.inr i) t := h' (.inr i)
    exact le_antisymm
      ((laws.convex _ _ _ _ _ _ _ ht bet bet').trans (by simp [laws.self]))
      (q.d_nonneg ..)
  rw [← Price.pull_comp, eq]
  specialize h (Obj.map Sum.inr x)
  rw [Obj.map_map, Obj.map_map] at h
  exact h

theorem joint (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  rcases isEmpty_or_nonempty S with he|hne
  · rw [Subsingleton.elim a c, Subsingleton.elim b c]
    exact le_of_eq (by ring)
  obtain ⟨A, _, _, e, y, rfl⟩ := finite_source x
  let f := Sum.elim (a ∘ e) (Sum.elim (b ∘ e) (c ∘ e))
  have h := joint_finite (p.pull f) Sum.inl (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
    ht (fun i => by simp only [Between, Price.d_pull]; exact hb (e i)) y
  simp only [Price.pull_apply, Obj.map_map] at h ⊢
  exact h

end OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_Cube_Plane
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice Set Filter Topology
open Geodesic (Geometry)
open scoped Classical

variable {K S : Type} [Field K]

/-- Planar and minimal among such. -/
structure Base (H : Price K Plane) : Prop where
  dist : H.d = dist
  minimal (p : Price K Plane) : p.d = Dist.dist → (∀ x, p x ≤ H x) → p = H

/-- Positive homogeneity. -/
def Homog (p : Price K Plane) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ x, p.pull (t • ·) x = t * p x

lemma Homog.place {p : Price K Plane} (h : Homog p) {t : ℝ} (ht : 0 ≤ t)
    (v : S → Plane) (x) : p.pull (fun i => t • v i) x = t * p.pull v x := by
  rw [show (fun i => t • v i) = (t • ·) ∘ v from rfl, Price.pull_comp]
  exact h _ ht (Obj.map v x)

def zoom (p : Price K Plane) {t : ℝ} (ht : 0 < t) :=
  (p.pull (t • ·)).scale t⁻¹ (by positivity)

lemma zoom_d {p : Price K Plane} (h : p.d = dist) {t : ℝ} (ht : 0 < t) :
    (zoom p ht).d = dist := by
  funext x y
  rw [zoom, Price.d_scale, Price.d_pull, h, dist_smul₀, Real.norm_of_nonneg ht.le,
    inv_mul_cancel_left₀ ht.ne']

section
variable [Laws] [Geometry K] {p : Price K Plane}

lemma convex (h : p.d = dist) (f g : S → Plane)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x) :
    p.pull (fun i => (1-t) • f i + t • g i) x ≤
      (1-t) * p.pull f x + t * p.pull g x := by
  refine Geodesic.joint p f g _ ht (fun i => ?_) x
  rw [h, ← AffineMap.lineMap_apply_module]
  constructor
  · rw [dist_left_lineMap, Real.norm_of_nonneg ht.1]
  · rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

lemma zoom_le (h : p.d = dist) {t : ℝ} (ht : 0 < t) (hle : t ≤ 1)
    (x) : zoom p ht x ≤ p x := by
  rw [zoom, Price.scale_apply, inv_mul_le_iff₀ ht]
  have g := convex h (fun _ => 0) id ⟨ht.le, hle⟩ x
  rw [Geodesic.pull_id, show p.pull (fun _ => 0) x = 0 from Laws.colocate ..] at g
  simpa only [mul_zero, smul_zero, zero_add, id_eq] using g

omit [Geometry K] in
lemma homogeneous (h : ∀ {t : ℝ} (ht : 0 < t), t ≤ 1 → zoom p ht = p) : Homog p := by
  have small (t : ℝ) (ht : 0 < t) (hle : t ≤ 1) (x) :
      p.pull (t • ·) x = t * p x := by
    rw [← inv_mul_eq_iff_eq_mul₀ ht.ne']
    exact congrArg (fun q : Price K Plane => q x) (h ht hle)
  intro t ht x
  rcases ht.eq_or_lt with rfl|ht
  · simp only [zero_smul, zero_mul]; exact Laws.colocate ..
  rcases le_total t 1 with le|le
  · exact small t ht le x
  have g := small t⁻¹ (by positivity) (inv_le_one_of_one_le₀ le) (Obj.map (t • ·) x)
  rw [Price.pull_apply, Obj.map_map, show ((t⁻¹ • ·) ∘ (t • ·)) = id from
    funext fun _ => inv_smul_smul₀ ht.ne' _, Obj.map_id] at g
  exact (inv_mul_eq_iff_eq_mul₀ ht.ne').mp g.symm

lemma Base.homog (h : Base p) : Homog p :=
  homogeneous fun ht hle => h.minimal _ (zoom_d h.dist ht) (zoom_le h.dist ht hle)

end

/-! ### Conic profile -/

/-! ### Finite test for minimality -/

/-- Placement already large enough to certify the needed lower bound,
using a finite test list. -/
def Certified (H : Price K Plane) (v : S → Plane) (T : Obj K S)
    (L : Finset (Obj K S)) (η : ℝ) : Prop :=
  ∀ q : Price K S,
    (∀ i j, |q.d i j - dist (v i) (v j)| ≤ η) →
    (∀ x ∈ L, q x ≤ H.pull v x + η) →
    H.pull v T - 1/8 ≤ q T

/-! ### Reduction to certified placement -/

variable {ι B : Type}

abbrev Device.reindex (d : Device K ι B) (k : S → ι) : Device K S B :=
  { d with tile := fun i => d.tile i ∘ k }

/-- Data after enlarging placement. -/
structure Challenge (K ι : Type) [Field K] where
  H : Price K Plane
  base : Base H
  v : ι → Plane
  T : Obj K ι
  L : Finset (Obj K ι)
  target : T ∈ L
  η : ℝ
  pos : 0 < η
  le : η ≤ 1/4
  cert : Certified H v T L η

def Challenge.Won (c : Challenge K ι) : Prop :=
  ∃ w : Outline c.H, ∀ t : ℕ, ∃ d : Device K ι w.B, t ≤ d.N ∧ Good w c.v c.T c.L d

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_Cube_Scaffold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Scaffold

Labels per bin, covering boundary pins as well as hidden sites,
repeated. On top of the expense of pin-only labels (β, or close),
an extension can spend some excess; but if the excess is moderate then
every hidden site is close to its bin's pin. This is the role of the
repetition.

Also here: preparation of the neighborhood and device.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] (r b : Batch)

variable (K ι)

abbrev scaffold : Raw K (Sites ι r b) :=
  Raw.pi fun s : Slots ι r b => Raw.label K (span b s.1) (Fin 2)

lemma support (x : (scaffold K ι r b).X) (h : (scaffold K ι r b).val x ≠ 0) :
    (scaffold K ι r b).val x = 1 ∧
      ∃ f : Slots ι r b → Fin 2, x = fun s _ => f s := by
  change (∏ s, shared _ _ K (x s)) ≠ 0 at h
  have k (s) : ∀ i j, x s i = x s j := by
    by_contra e
    exact prod_ne_zero_iff.mp h s (mem_univ _) (ite_eq_right e)
  constructor
  · apply prod_eq_one
    intro s _
    exact ite_eq_left (k s)
  · exact ⟨fun s => x s (.inl boxZero), funext fun s => funext fun _ => k ..⟩

abbrev device [Nonempty ι] : Device K ι (Boundary ι r) where
  N := N r b
  J := J ι r b
  Npos := N_pos ..
  Jpos := J_pos ..
  Tile := Tile ι r b
  card := tiles ..
  X := Hidden ι r b
  tile := place
  scaffold := scaffold K ι r b
  live := by
    unfold scaffold
    rw [Raw.pi_obj]
    exact prod_ne_zero_iff.mpr fun _ _ => Raw.label_ne _ _ _
  indicator x := or_iff_not_imp_left.mpr fun h => (support _ _ _ _ x h).1

variable {K ι r b}

/-- Baseline expense from corners (divided by J). -/
def baseline (p : Price K (Boundary ι r)) : ℝ :=
  r.side * ∑ c, p.width (pins c)

lemma baseline_nonneg (p : Price K (Boundary ι r)) : 0 ≤ baseline p :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => p.width_nonneg _)

lemma continuous_baseline : Continuous (baseline : Price K (Boundary ι r) → _) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => Price.continuous_eval _)

namespace Challenge

variable (c : Challenge K ι)

def price : Price K ι := c.H.pull c.v

def ref (r) := c.H.pull (refPos r c.v)

/-- Boundary price close to reference tests. -/
structure Near (p : Price K (Boundary ι r)) : Prop where
  pairs (i j) : |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3
  estimate : |baseline p - baseline (c.ref r)| ≤ 1/8
  remote (W) : W ∈ c.L → r.h * p.pull (far r) W ≤ c.price W + c.η

lemma ref_remote [Laws] [Geometry K] (r) (W) :
    r.h * (c.ref r).pull (far r) W = c.price W := by
  rw [ref, ← Price.pull_comp]
  have e : refPos r c.v ∘ far r = fun i => (r.n:ℝ) • c.v i := rfl
  rw [e, c.base.homog.place r.pos_real.le, ← mul_assoc, mul_comm r.h,
    r.n_mul_h, one_mul, price]

lemma nhds [Laws] [Geometry K] (r) : ∀ᶠ p in 𝓝 (c.ref r), c.Near p := by
  have hp : ∀ᶠ p in 𝓝 (c.ref r), ∀ i j,
      |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rw [← c.base.dist, ← Price.d_pull]
    exact eventually_abs _ (Price.continuous_d i j) (pow_pos r.hpos _)
  have h : ∀ᶠ p in 𝓝 (c.ref r), ∀ W ∈ c.L, r.h * p.pull (far r) W ≤ c.price W + c.η := by
    refine (eventually_all_finset _).mpr fun W _ => ?_
    have cont : Continuous (fun p : Price K (Boundary ι r) => r.h * p.pull (far r) W) :=
      continuous_const.mul (Price.continuous_eval _)
    exact (cont.tendsto _).eventually (ge_mem_nhds (by rw [c.ref_remote]; exact lt_add_of_pos_right _ c.pos))
  filter_upwards [hp, eventually_abs (c.ref r) continuous_baseline (ε := 1/8) (by norm_num), h]
    with p hp' hb h'
  exact ⟨hp', hb, h'⟩

abbrev outline [Laws] [Geometry K] (r : Batch) : Outline c.H where
  B := Boundary ι r
  b := refPos r c.v
  unit := ⟨_, _, ref_unit ..⟩
  U := {p | c.Near p}
  nhds := c.nhds r
  β := baseline (c.ref r)
  nonneg := baseline_nonneg _
  C := budget ι r

/-- Coefficient of allowed distance to designated anchor, in bin units. -/
def allowance : ℝ :=
  Fintype.card (Corner ι) * (extent c.v + 1) + c.price c.T

end Challenge

/-! ### Smoothing controls prices -/

open CAT

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_Cube_Amplification
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice CAT Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical BigOperators

namespace Challenge

variable {K ι : Type} [Field K] [Fintype ι]

/-- Requirements on coefficient A and coarse grid r. -/
structure Ready (c : Challenge K ι) (A : ℝ) (r : Batch) : Prop where
  nn : 0 ≤ A
  motion {X : Type} (p : Price K X) (f g : ι → X) {W} :
    W ∈ c.L → p.pull f W ≤ p.pull g W + (∑ i, p.d (f i) (g i)) * A
  pay : c.price c.T ≤ c.η ^ 2 * A
  small : Frame.billBound c.v (tol c.v c.allowance r.h) * A ≤ 1/4
  core :
    c.price c.T - 3/4 ≤ (1 - r.h) ^ Fintype.card ι * (c.price c.T - 1/2)

end Challenge

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorPrice_Duality
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dual bounds for words of tensors
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

section DualBound

variable {A B : Set (Obj K S)} {c b c' b' : ℝ}
variable {x : Obj K S}

lemma DualBound.tests (h : DualBound A c b x) (r : Raw K S) [Fintype r.X]
    (he : r.obj = x) : Tests A c b r.lay r.val :=
  h _ _ _ he

lemma Tests.zero (A : Set (Obj K S)) (c b : ℝ) [Fintype X] (L : Layout S X) :
    Tests A c b L (0 : X → K) :=
  ⟨∅,by simpa using Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) b,by simp,by simp⟩

lemma DualBound.zero (A : Set (Obj K S)) (c b : ℝ) : DualBound A c b 0 := by
  intro X _ L t e
  have : t = 0 := Raw.obj_zero.mp e
  rw [this]
  exact Tests.zero ..

lemma Tests.of_family {J : Type*} [Fintype X] {L : Layout S X} {t : X → K}
    (u : Finset J) (w : J → X → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (hw : ∀ i ∈ u, (Raw.of L (w i)).obj ∈ A)
    (h : ∀ f : X → K, (∀ x, ShortEntry c (f x)) →
      (∀ i ∈ u, ∑ x, f x * w i x = 0) → ∑ x, f x * t x = 0) :
    Tests A c b L t := by
  refine ⟨u.image w,(Nat.cast_le.mpr Finset.card_image_le).trans hb,
    ?_,fun f ht g => h f ht fun _ hi => g _ (Finset.mem_image_of_mem _ hi)⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact hw _ hi

lemma Tests.ticket [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) : DualBound A c b (Raw.of L t).obj := by
  intro Y fy M s he
  by_cases z : (Raw.of M s).obj = 0
  · exact DualBound.zero A c b _ M s z
  obtain ⟨e,hl,hv⟩ := Raw.iso_of he z
  change Y ≃ X at e
  change M.Local L e at hl
  change ∀ y, s y = t (e y) at hv
  obtain ⟨W,hb,hw,h⟩ := h
  refine Tests.of_family W (fun w y => w (e y)) hb ?_ ?_
  · intro w hwi
    have eq : (Raw.of M (fun y => w (e y))).obj = (Raw.of L w).obj :=
      Raw.obj_eq.mpr (.inl ⟨e,hl,fun _ => rfl⟩)
    rw [eq]
    exact hw _ hwi
  · intro f ht g
    simp_rw [hv]
    rw [← e.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    refine h _ (fun _ => ht _) ?_
    intro w hwi
    rw [← e.sum_comp]
    simpa using g _ hwi

lemma DualBound.refl (h : x ∈ A) (c : ℝ) : DualBound A c 0 x :=
  fun _ _ _ t e => ⟨{t},by simp,by simpa [e],fun _ _ g => g _ (by simp)⟩

lemma DualBound.mono (h : DualBound A c b x)
    (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    DualBound B c' b' x := by
  intro X _ L t e
  obtain ⟨W,hw,hA,g⟩ := h _ _ _ e
  exact ⟨W,hw.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb),
    fun _ hw => hab (hA _ hw), fun f ht => g f (fun x => (ht x).mono hc)⟩

lemma Tests.trans [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t)
    (g : ∀ w, (Raw.of L w).obj ∈ A → Tests B c b' L w) :
    Tests B c (b+b') L t := by
  obtain ⟨W,hw,hA,h⟩ := h
  choose W' hw' hB hg using fun w : W => g w (hA w w.prop)
  refine ⟨Finset.univ.biUnion W',?_, ?_,fun f ht r => h f ht ?_⟩
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun w _ => hw' w)).trans ?_
    simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hw
      (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) b')
  · intro z hz
    obtain ⟨w,_,h⟩ := Finset.mem_biUnion.mp hz
    exact hB w _ h
  · intro w hm
    exact hg ⟨w,hm⟩ f ht fun z hz => r z (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hz⟩)

lemma DualBound.trans (h : DualBound A c b x)
    (g : ∀ y ∈ A, DualBound B c b' y) :
    DualBound B c (b+b') x := by
  intro X _ L t e
  exact (h _ _ _ e).trans fun _ hw => g _ hw _ _ _ rfl

lemma Tests.of_sum {I : Type*} [Fintype X] (L : Layout S X) (t : X → K)
    (u : Finset I) (w : I → X → K) (d : I → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (e : ∀ i, t i = ∑ j ∈ u, d j * w j i)
    (h : ∀ j ∈ u, (Raw.of L (w j)).obj ∈ A) :
    Tests A c b L t := by
  refine Tests.of_family u w hb h ?_
  intro f _ g
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  simp_rw [mul_left_comm (f _) (d j)]
  rw [← Finset.mul_sum,g _ hj,mul_zero]

end DualBound

/-! ### Alphabet combinatorics -/

section

variable {A B : Alpha K S} {x y : Obj K S} {m n : ℕ}

lemma word_single (h : (m,x) ∈ A) (hm : 0 < m) : x ∈ Words A m :=
  ⟨Unit, inferInstance, fun _ => m, fun _ => x, fun _ => hm, fun _ => h, by simp, by simp⟩

lemma word_mul (h : x ∈ Words A m) (g : y ∈ Words A n) :
    x*y ∈ Words A (m+n) := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  obtain ⟨J,_,l',w',hl',hw',rfl,rfl⟩ := g
  exact ⟨I ⊕ J,inferInstance,Sum.elim l l',Sum.elim w w',
    Sum.rec hl hl',Sum.rec hw hw',by simp,by simp⟩

lemma word_one : (1 : Obj K S) ∈ Words A 0 :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,fun i => i.elim,by simp,by simp⟩

lemma words_mul (A : Alpha K S) (m n : ℕ) :
    Words A m * Words A n ⊆ Words A (m+n) := by
  rintro _ ⟨_,h,_,g,rfl⟩; exact word_mul h g

lemma words_mono (h : A ⊆ B) : Words A n ⊆ Words B n :=
  fun _ ⟨I,_,l,w,hl,hw,h1,h2⟩ =>
    ⟨I,inferInstance,l,w,hl,fun i => h (hw i),h1,h2⟩

@[elab_as_elim]
lemma word_induction {p : ℕ → Obj K S → Prop} (h : x ∈ Words A n)
    (one : p 0 1)
    (atom : ∀ m x, 0 < m → (m,x) ∈ A → p m x)
    (mul : ∀ m x n y, p m x → p n y → p (m+n) (x*y)) : p n x := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact mul _ _ _ _ (atom _ _ (hl i) (hw i)) ih

/-- The positive part as generators for the word monoid. -/
def Alpha.generators (A : Alpha K S) : Set (Multiplicative ℕ × Obj K S) :=
  (fun p => (Multiplicative.ofAdd p.1,p.2)) '' (A ∩ {p | 0 < p.1})

end

/-! ### Product of tickets -/

section

/-- Our weight bound. For the zero object any weight works. -/
def Raw.Light (r : Raw K S) (c : ℝ) : Prop :=
  ∃ d : K, d ≠ 0 ∧ ∀ i, ShortEntry (c - bits r.X) (d * r.val i)

def Obj.Light (x : Obj K S) (c : ℝ) : Prop :=
  ∃ r : Raw K S, r.obj = x ∧ r.Light c

variable {x y : Obj K S} {a b c : ℝ}

lemma Obj.light_obj {r : Raw K S} : r.obj.Light c ↔ r.Light c := by
  refine ⟨?_,fun h => ⟨r,rfl,h⟩⟩
  rintro ⟨s,e,d,hd,h⟩
  refine ⟨d,hd,fun i => ?_⟩
  rcases Raw.obj_eq.mp e.symm with ⟨f,_,hv⟩|⟨z,_⟩
  · rw [bits_congr f,hv]
    exact h _
  · rw [z,Pi.zero_apply,mul_zero]
    exact ShortEntry.zero _

lemma Obj.Light.mono (h : x.Light a) (hab : a ≤ b) : x.Light b :=
  let ⟨r,e,d,hd,g⟩ := h
  ⟨r,e,d,hd,fun i => (g i).mono (by gcongr)⟩

lemma Obj.Light.one : (1 : Obj K S).Light 0 :=
  ⟨Raw.one K S,rfl,1,one_ne_zero,fun _ => by
    change ShortEntry (0 - bits Unit) (1 * (1 : K))
    rw [bits_subsingleton,sub_zero,one_mul]
    exact ShortEntry.one⟩

lemma Obj.Light.mul (h : x.Light a) (g : y.Light b) : (x*y).Light (a+b) := by
  obtain ⟨r,rfl,d,hd,u⟩ := h
  obtain ⟨s,rfl,e,he,v⟩ := g
  refine ⟨r.prod s,rfl,d*e,mul_ne_zero hd he,?_⟩
  rintro ⟨i,j⟩
  have : Nonempty r.X := ⟨i⟩
  have : Nonempty s.X := ⟨j⟩
  change ShortEntry (a+b - bits (r.X × s.X)) ((d*e)*(r.val i * s.val j))
  rw [bits_prod, add_sub_add_comm, mul_mul_mul_comm]
  exact (u i).mul (v j)

lemma Obj.Light.pow (h : x.Light a) (n : ℕ) : (x^n).Light (a*n) := by
  induction n with
  | zero => simpa using (Obj.Light.one (K:=K) (S:=S))
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

open NumberField in
lemma Obj.exists_light (x : Obj K S) : ∃ a : ℝ, 0 ≤ a ∧ x.Light a := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases k : NumberField K
  swap
  · exact ⟨0,le_rfl,r,rfl,1,one_ne_zero,fun _ h => (k h).elim⟩
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) r.val
  let D := algebraMap (𝓞 K) K d.val
  have hd : D ≠ 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).not.mpr (nonZeroDivisors.ne_zero d.prop)
  obtain ⟨C,hC⟩ := (Set.finite_range
    (fun j : r.X × (K →+* ℂ) => ‖j.2 (D * r.val j.1)‖)).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ)<2)
  refine ⟨n + bits r.X, add_nonneg (by positivity) (bits_nonneg _), r, rfl, D, hd, ?_⟩
  intro i
  rw [add_sub_cancel_right]
  refine fun _ => ⟨?_,fun σ => ?_⟩
  · obtain ⟨z,hz⟩ := h i
    rw [Algebra.smul_def] at hz
    exact hz ▸ z.prop
  · rw [Real.rpow_natCast]
    exact (hC (Set.mem_range_self (i,σ))).trans hn.le

lemma pierce [Fintype X] (t : X → K) (W : Finset (X → K))
    (h : ∀ f : X → K, (∀ x, ShortEntry (c+a) (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0)
    (r : Raw K S) [Fintype r.X] (hr : r.obj.Light a)
    (f : X → r.X → K) (hf : ∀ i j, ShortEntry c (f i j))
    (hw : ∀ w ∈ W, ∑ i, ∑ j, f i j * (w i * r.val j) = 0) :
    ∑ i, ∑ j, f i j * (t i * r.val j) = 0 := by
  obtain ⟨d,hd,g⟩ := Obj.light_obj.mp hr
  let F i := ∑ j, f i j * (d * r.val j)
  have eq (w : X → K) : ∑ i, F i * w i =
      d * ∑ i, ∑ j, f i j * (w i * r.val j) := by
    simp only [F,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
  rw [← eq]
  refine h F (fun i => ?_) (fun w hm => by rw [eq,hw _ hm,mul_zero])
  exact (ShortEntry.sum _ (fun j => (hf i j).mul (g j))).mono (by linarith)

lemma DualBound.mul {A B : Set (Obj K S)} {p q : ℝ}
    (h : DualBound A (c+a) p x) (g : DualBound B (c+b) q y)
    (ha : y.Light a) (hb : ∀ z ∈ A, z.Light b) :
    DualBound (A*B) c (p+q) (x*y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨U,hu,hm,H⟩ := h.tests r rfl
  obtain ⟨V,hv,hn,G⟩ := g.tests s rfl
  change DualBound _ _ _ (Raw.of (r.lay.prod s.lay) (tmul r.val s.val)).obj
  refine Tests.ticket (Tests.of_family (U ×ˢ V) (fun w => tmul w.1 w.2) ?_ ?_ ?_)
  · rw [Finset.card_product,Nat.cast_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hu hv (by positivity) (by positivity)
  · rintro ⟨u,v⟩ e
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp e
    exact Set.mul_mem_mul (hm _ hu) (hn _ hv)
  · intro f hf hw
    rw [Fintype.sum_prod_type]
    refine pierce _ _ H s ha (fun i j => f (i,j)) (fun _ _ => hf _) ?_
    intro u hu
    rw [Finset.sum_comm]
    simp_rw [mul_comm (u _) (s.val _)]
    refine pierce _ _ G (Raw.of r.lay u) (hb _ (hm _ hu))
      (fun j i => f (i,j)) (fun _ _ => hf _) ?_
    intro v hv
    have eq := hw (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩)
    rw [Fintype.sum_prod_type] at eq
    rw [Finset.sum_comm]
    simp_rw [mul_comm (v _) _]
    exact eq

lemma words_light {A : Alpha K S} (h : A.Finite) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n, ∀ x ∈ Words A n, x.Light (R*n) := by
  choose a _ ha using Obj.exists_light (K:=K) (S:=S)
  obtain ⟨C,hC⟩ := (h.image (fun p => a p.2)).bddAbove
  let R := max 0 C
  have hR : 0 ≤ R := le_max_left ..
  refine ⟨R,hR,fun n x g => ?_⟩
  refine word_induction g ?_ ?_ ?_
  · simpa using (Obj.Light.one (K:=K) (S:=S))
  · intro m x hm hx
    exact (ha x).mono (((hC ⟨(m,x),hx,rfl⟩).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hR (by exact_mod_cast hm)))
  · intro _ _ _ _ a b
    rw [Nat.cast_add,mul_add]
    exact a.mul b

end

/-! ### Exact-cost tickets -/

/-- DualBound at length m from a fixed finite subalphabet, passing at
every precision (for instance via an exact linear span). -/
def Single (A : Alpha K S) (m : ℕ) (x : Obj K S) (p : ℝ) : Prop :=
  ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧ ∀ c, DualBound (Words D m) c p x

/-- Exact fallback. -/
def Complete (A : Alpha K S) : Prop :=
  ∀ m, 0 < m → ∀ x, ∃ p, 0 ≤ p ∧ Single A m x p

namespace Single

variable {A B : Alpha K S} {m n : ℕ} {x y : Obj K S} {p q : ℝ}

lemma mono (h : Single A m x p) (g : A ⊆ B) (l : p ≤ q) : Single B m x q :=
  let ⟨D,f,s,t⟩ := h
  ⟨D,f,s.trans g,fun c => (t c).mono (by rfl) le_rfl l⟩

lemma zero (A : Alpha K S) (m : ℕ) (p : ℝ) : Single A m 0 p :=
  ⟨∅,Set.finite_empty,Set.empty_subset _, fun _ => DualBound.zero _ _ _⟩

lemma atom (h : (m,x) ∈ A) (hm : 0 < m) : Single A m x 0 :=
  ⟨{(m,x)},Set.finite_singleton _,Set.singleton_subset_iff.mpr h,
    DualBound.refl (word_single rfl hm)⟩

lemma powers (h : Single A m x p) :
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ n c, DualBound (Words D (m*n)) c (p*n) (x^n) := by
  obtain ⟨D,f,s,t⟩ := h
  obtain ⟨_,_,ha⟩ := x.exists_light
  obtain ⟨_,_,hb⟩ := words_light f
  refine ⟨D,f,s,?_⟩
  intro n
  induction n with
  | zero =>
    rw [pow_zero,mul_zero,Nat.cast_zero,mul_zero]
    exact DualBound.refl word_one
  | succ n ih =>
    intro c
    rw [pow_succ,Nat.mul_succ,Nat.cast_succ,mul_add,mul_one]
    exact ((ih _).mul (t _) ha (hb _)).mono (words_mul ..) le_rfl le_rfl

lemma of_finite {U : Set (Obj K S)}
    (hf : U.Finite) (h : ∀ c, DualBound U c p x)
    (g : ∀ z ∈ U, Single A m z q) :
    Single A m x (p+q) := by
  choose D f s t using fun i : U => g i i.prop
  let : Finite U := hf
  refine ⟨⋃ i, D i, Set.finite_iUnion f, Set.iUnion_subset s,fun c =>
    (h c).trans fun z hz =>
      (t ⟨z,hz⟩ c).mono (words_mono (Set.subset_iUnion _ _)) le_rfl le_rfl⟩

lemma of_sum [Finite X] (L : Layout S X) (t : X → K)
    [Fintype I] (w : I → X → K) (d : I → K)
    (e : ∀ i, t i = ∑ j, d j * w j i)
    (h : ∀ j, Single A m (Raw.of L (w j)).obj q) :
    Single A m (Raw.of L t).obj (bits I + q) := by
  let := Fintype.ofFinite X
  exact of_finite (Set.finite_range (fun j => (Raw.of L (w j)).obj)) (fun c =>
    Tests.ticket (Tests.of_sum L t Finset.univ w d (by simpa using card_le_rpow_bits I)
      e (fun j _ => Set.mem_range_self j))) (by rintro _ ⟨j,rfl⟩; exact h j)

end Single

lemma complete_of_basis {A : Alpha K S}
    (h : ∀ m, 0 < m → ∀ {X} [Finite X] (L : Layout S X) i,
      ∃ d : K, d ≠ 0 ∧ (m, (Raw.of L (fun j => if j = i then d else 0)).obj) ∈ A) :
    Complete A := by
  intro m hm x
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  choose d hd hmem using h m hm r.lay
  refine ⟨bits r.X + 0,add_nonneg (bits_nonneg _) le_rfl,
    Single.of_sum r.lay r.val _ (fun i => r.val i / d i) ?_
      (fun i => Single.atom (hmem i) hm)⟩
  intro i
  simp [hd]

lemma Live.complete {V : Set (Obj K S)} (h : Live V) :
    Complete (Packets V) := by
  obtain ⟨x,hx,z⟩ := h
  refine complete_of_basis ?_
  intro m _ X _ L i
  exact ⟨1,one_ne_zero,x^m,Set.pow_mem_pow hx,
    Obj.Res.pure (pow_ne_zero _ z)
      (Layout.pure_eq (M := L) L.local_id (fun _ _ _ _ => L.refl _ _))⟩

/-! ### Descending support on positive words -/

def Alpha.pre (A : Alpha K S') (f : S → S') : Alpha K S :=
  {p | (p.1,Obj.map f p.2) ∈ A}

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorPrice_Composition
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: amortized splicing and transactions

This file proves the part of the interface called `Laws.splice`,
and develops properties of transactions preparing for separation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {A B C : Alpha K S} {r : ℝ} {m : ℕ} {x : Obj K S}

def Rate (A : Alpha K S) (m : ℕ) (x : Obj K S) (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ᶠ n in atTop,
        DualBound (Words D (m*n)) (c * (m*n : ℕ)) ((r+ε) * (m*n : ℕ)) (x^n)

/-- Replace all words in B: charge r per copy, plus slack, with
precision budget permitted to increase on short words. -/
def Elastic (A B : Alpha K S) (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, ∀ x ∈ Words B n,
        DualBound (Words D n) (c*N) (r*n + ε*N) x

lemma rate_multiples (hc : Complete A) (hm : 0 < m)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
        ∀ᶠ n in atTop,
          DualBound (Words D (m*(J*n))) (c * (m*(J*n) : ℕ)) (ε * (m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,v⟩ := u.powers
  obtain ⟨a,ha,la⟩ := x.exists_light
  intro c hc ε he
  obtain ⟨J,hJ,D,fd,sd,t⟩ := h (2*c+a) (by positivity) (ε/2) (by positivity)
  obtain ⟨b,_,lb⟩ := words_light fd
  obtain ⟨n₀,t'⟩ := eventually_atTop.1 t
  obtain ⟨M,hM⟩ := exists_nat_gt ((p*J)/(ε/2))
  rw [div_lt_iff₀ (by positivity : 0 < ε/2), mul_comm _ (ε/2)] at hM
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (n₀*J),eventually_ge_atTop J,eventually_ge_atTop M]
    with N hn hn' hm'
  obtain ⟨n,i,hni,hi,hmin,hpos⟩ :
      ∃ n i, N = J*n + i ∧ i < J ∧ n₀ ≤ n ∧ 0 < n :=
    ⟨N/J,N%J,(Nat.div_add_mod _ _).symm,Nat.mod_lt _ hJ,
      (Nat.le_div_iff_mul_le hJ).mpr hn, Nat.div_pos hn' hJ⟩
  subst N
  let L := m * (J*n+i)
  have bound : i ≤ J*n := le_trans hi.le (Nat.le_mul_of_pos_right _ hpos)
  rw [pow_add,zero_add]
  have prec :
      c * L + a * i ≤ (2*c+a) * (m * (J*n) : ℕ) := by
    rw [add_mul]
    apply add_le_add
    · have g : L ≤ 2 * (m * (J*n)) := by
        rw [two_mul, ← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_left bound _)
      rw [mul_comm 2 c,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact_mod_cast g
    · exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (bound.trans (Nat.le_mul_of_pos_left _ hm))) ha
  refine (((t' n hmin).mono Set.Subset.rfl prec le_rfl).mul (v i _)
    (la.pow i) (lb _)).mono ?_ le_rfl ?_
  · rw [Nat.mul_add]
    rintro _ ⟨_,g,_,k,rfl⟩
    exact word_mul (words_mono Set.subset_union_left g)
      (words_mono Set.subset_union_right k)
  · calc
      _ ≤ ε/2 * L + ε/2 * L := by
        apply add_le_add
        · unfold L
          gcongr; omega
        · refine le_trans (b := p*J) (by gcongr) (hM.le.trans ?_)
          have : M ≤ L := hm'.trans (Nat.le_mul_of_pos_left _ hm)
          gcongr
      _ = ε * L := by ring

lemma Single.rate (h : Single A m x (r*m)) : Rate A m x r := by
  intro c _ ε he
  obtain ⟨D,fd,sd,t⟩ := h.powers
  refine ⟨D,fd,sd,Eventually.of_forall fun n =>
    (t _ _).mono Set.Subset.rfl le_rfl ?_⟩
  rw [mul_assoc,Nat.cast_mul]
  gcongr
  linarith

lemma rate_zero (A : Alpha K S) (m : ℕ) : Rate A m 0 0 :=
  (Single.zero _ _ _).rate

lemma rate_of_exact (hc : Complete A) (hm : 0 < m)
    (h : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 0 < J ∧
      Single A (m*J) (x^J) (ε * (m*J : ℕ))) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c _ ε he
  obtain ⟨J,hJ,g⟩ := h ε he
  obtain ⟨D,fd,sd,t⟩ := g.powers
  refine ⟨J,hJ,D,fd,sd,Eventually.of_forall fun n => ?_⟩
  rw [← Nat.mul_assoc, pow_mul]
  exact (t _ _).mono Set.Subset.rfl le_rfl (by rw [mul_assoc, ← Nat.cast_mul])

variable {U V W : Set (Obj K S)}

lemma buy_iff : AsymptoticSpan x V ↔ Rate (Packets V) 1 x 0 := by
  constructor
  · intro h c _ ε he
    simpa only [one_mul,zero_add] using h c ε he
  · intro h c ε he
    obtain ⟨D,fd,sd,t⟩ := h (max 1 c) (lt_of_lt_of_le one_pos (le_max_left ..)) ε he
    simp only [one_mul,zero_add] at t
    refine ⟨D,fd,sd,t.mono fun _ tn => tn.mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) le_rfl⟩

lemma AsymptoticSpan.zero (V : Set (Obj K S)) : AsymptoticSpan 0 V := buy_iff.mpr (rate_zero _ _)

/-- Scale lengths in an alphabet. -/
def pad (k : ℕ) (A : Alpha K S) : Alpha K S :=
  (fun p => (k*p.1,p.2)) '' A

/-! ### Transactions -/

lemma Live.mono (h : Live U) (g : U ⊆ V) : Live V :=
  let ⟨_,a,b⟩ := h; ⟨_,g a,b⟩

lemma Live.singleton (h : x ≠ 0) : Live ({x} : Set (Obj K S)) := ⟨_,rfl,h⟩

lemma Live.mul (h : Live U) (g : Live V) : Live (U*V) :=
  let ⟨_,a,b⟩ := h; let ⟨_,c,d⟩ := g; ⟨_,Set.mul_mem_mul a c,mul_ne_zero b d⟩

lemma Live.pow (h : Live U) (n : ℕ) : Live (U^n) :=
  let ⟨_,a,b⟩ := h; ⟨_,Set.pow_mem_pow a,pow_ne_zero n b⟩

def Dominated (U V : Set (Obj K S)) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∃ y ∈ V, y.Res x

/-! ### Exact sum-of-restrictions tickets -/

/-- Express x as sum of restrictions, with controlled bit count. -/
def Supplied (x : Obj K S) (V : Set (Obj K S)) (p : ℝ) : Prop :=
  ∃ (r : Raw K S), r.obj = x ∧
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J), bits J ≤ p ∧
      ∃ t : J → r.X → K, (∀ i, r.val i = ∑ j, t j i) ∧
        ∀ j, ∃ y ∈ V, y.Res (Raw.of r.lay (t j)).obj

namespace Supplied

variable {p q : ℝ} {y : Obj K S}

lemma mono (h : Supplied x U p) (g : U ⊆ V) (l : p ≤ q) :
    Supplied x V q :=
  let ⟨r,e,J,f,n,b,t,j,z⟩ := h
  ⟨r,e,J,f,n,b.trans l,t,j,fun i =>
    let ⟨y,a,r⟩ := z i; ⟨y,g a,r⟩⟩

lemma of_mem (h : x ∈ U) : Supplied x U 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨r,rfl,Unit,inferInstance,inferInstance,(bits_subsingleton _).le,
    fun _ => r.val,by simp,fun _ => ⟨_,h,.refl _⟩⟩

lemma mul (h : Supplied x U p) (g : Supplied y V q) : Supplied (x*y) (U*V) (p+q) := by
  obtain ⟨r,rfl,I,_,_,a,t,e,f⟩ := h
  obtain ⟨s,rfl,J,_,_,b,w,d,g⟩ := g
  refine ⟨r.prod s,rfl,I×J,inferInstance,inferInstance,?_,
    fun ij => tmul (t ij.1) (w ij.2),?_,?_⟩
  · rw [bits_prod]; exact add_le_add a b
  · rintro ⟨i,j⟩
    change r.val i * s.val j = _
    rw [e,d,Fintype.sum_prod_type,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
  · rintro ⟨i,j⟩
    obtain ⟨_,h,r⟩ := f i
    obtain ⟨_,k,s⟩ := g j
    exact ⟨_,Set.mul_mem_mul h k,r.mul s⟩

lemma pow (h : Supplied x U p) (m : ℕ) : Supplied (x^m) (U^m) (p*m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,Nat.cast_zero,mul_zero]
    exact of_mem rfl
  | succ m ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

lemma map (h : Supplied x U p) (f : S → S') : Supplied (Obj.map f x) (Obj.map f '' U) p :=
  let ⟨r,e,I,i,n,b,t,d,g⟩ := h
  ⟨r.map f,congrArg (Obj.map f) e,I,i,n,b,t,d,fun j =>
    let ⟨_,m,z⟩ := g j; ⟨_,⟨_,m,rfl⟩,z.map f⟩⟩

lemma res (h : Supplied x U p) (z : x.Res y) : Supplied y U p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  rw [Obj.res_obj, Layout.res_iff] at z
  obtain ⟨a,ha,e⟩ := z
  refine ⟨s,rfl,I,inferInstance,inferInstance,b,
    fun j i => ∑ k, t j k * a (k,i),?_,?_⟩
  · intro i
    simp only [e,d,Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro j
    obtain ⟨_,h,z⟩ := g j
    exact ⟨_,h,z.trans (Obj.res_obj.mpr (Layout.res_kernel _ ha))⟩

lemma single (h : Supplied x (V^m) p) (hm : 0 < m) :
    Single (Packets V) m x p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  refine Single.mono
    (Single.of_sum r.lay r.val t (fun _ => 1) (by simpa using d)
      (fun j => Single.atom (A := Packets V) (g j) hm))
    Set.Subset.rfl ?_
  simpa using b

end Supplied

lemma tx_of_exact {x : Obj K S} (l : Live V)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ Supplied (x^n) (V^n) (ε*n)) :
    AsymptoticOrder {x} V := by
  intro T _ _ f m
  rw [Set.image_singleton,Set.singleton_pow]
  rintro _ rfl s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  rw [buy_iff]
  apply rate_of_exact ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul
    ((l.map f).pow m)).complete one_pos
  intro ε he
  obtain ⟨n,hn,a⟩ := h (ε/(m+1)) (by positivity)
  have b := (a.map f).pow m
  rw [Set.image_pow,map_pow,pow_right_comm _ n m,pow_right_comm _ n m] at b
  have c := (Supplied.of_mem (Set.pow_mem_pow (n := n)
    (show s ∈ ({s} : Set _) from rfl))).mul b
  rw [← mul_pow, ← mul_pow,zero_add] at c
  refine ⟨n,hn,?_⟩
  rw [one_mul]
  refine ((c.res (r.pow n)).single hn).mono Set.Subset.rfl ?_
  rw [mul_right_comm]
  have : ε / (m+1) * m ≤ ε := by
    field_simp
    linarith
  gcongr

/-! ### Clearing a catalyst -/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorPrice_Menu
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.Cube.boxPointNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: the menu semiring.

`Menu` is a bundled finite live set
of objects (zeros harmless; live = at least one nonzero).
We connect to the earlier tropical duality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

structure Menu (K S : Type) [Field K] where
  carrier : Set (Obj K S)
  finite' : carrier.Finite
  live' : Live carrier

namespace Menu

variable {x y : Obj K S}

instance instSetLikeObj : SetLike (Menu K S) (Obj K S) where
  coe := carrier
  coe_injective := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl

@[ext]
lemma ext {m n : Menu K S} (h : ∀ x, x ∈ m ↔ x ∈ n) : m = n :=
  SetLike.ext h

lemma finite (m : Menu K S) : (m : Set (Obj K S)).Finite := m.2

lemma live (m : Menu K S) : Live (m : Set (Obj K S)) := m.3

lemma nonempty (m : Menu K S) : (m : Set (Obj K S)).Nonempty :=
  let ⟨_,h,_⟩ := m.live; ⟨_,h⟩

instance instNonemptySubtypeObjMem (m : Menu K S) : Nonempty m := m.nonempty.to_subtype
instance instFintypeSubtypeObjMem (m : Menu K S) : Fintype m := m.finite.fintype

instance instPartialOrder : PartialOrder (Menu K S) := PartialOrder.lift _ SetLike.coe_injective
instance instMax : Max (Menu K S) :=
  ⟨fun m n => ⟨_, m.finite.union n.finite, m.live.mono Set.subset_union_left⟩⟩
instance instSemilatticeSup : SemilatticeSup (Menu K S) :=
  SetLike.coe_injective.semilatticeSup _ Iff.rfl Iff.rfl (fun _ _ => rfl)

@[simp]
lemma coe_sup (m n : Menu K S) : ↑(m ⊔ n) = (m : Set (Obj K S)) ∪ ↑n := rfl

@[simp]
lemma mem_sup {m n : Menu K S} : x ∈ m ⊔ n ↔ x ∈ m ∨ x ∈ n := Iff.rfl

def single (x : Obj K S) (h : x ≠ 0) : Menu K S :=
  ⟨{x},Set.finite_singleton _,Live.singleton h⟩

@[simp] lemma coe_single (hx : x ≠ 0) : (single x hx : Set (Obj K S)) = {x} := rfl

@[simp] lemma mem_single (hx : x ≠ 0) : y ∈ single x hx ↔ y = x := Iff.rfl

instance instOne : One (Menu K S) := ⟨single 1 one_ne_zero⟩
instance instMul : Mul (Menu K S) :=
  ⟨fun m n => ⟨_, m.finite.mul n.finite, m.live.mul n.live⟩⟩

instance instPowNat : Pow (Menu K S) ℕ :=
  ⟨fun m n => ⟨_, finite_pow m.finite n, m.live.pow n⟩⟩

instance instCommMonoid : CommMonoid (Menu K S) :=
  SetLike.coe_injective.commMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance instSupDistrib : Tropical.SupDistrib (Menu K S) :=
  ⟨fun _ _ _ => SetLike.coe_injective Set.union_mul⟩

@[simp] lemma coe_one : (↑(1 : Menu K S) : Set (Obj K S)) = 1 := rfl
@[simp] lemma mem_one : x ∈ (1 : Menu K S) ↔ x = 1 := Iff.rfl
@[simp] lemma coe_mul (m n : Menu K S) : ↑(m*n) = (m : Set (Obj K S)) * (n : Set (Obj K S)) := rfl
@[simp] lemma coe_pow (m : Menu K S) (n : ℕ) :
    (↑(m^n) : Set (Obj K S)) = (m : Set (Obj K S)) ^ n := rfl

/-- Site map, acting on menus. -/
def map (f : S → S') : Menu K S →* Menu K S' where
  toFun m := ⟨_, m.finite.image _, m.live.map f⟩
  map_one' := SetLike.coe_injective (by
    change _ '' (1 : Set (Obj K S)) = 1
    rw [Set.image_one, map_one]
    rfl)
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul _)

@[simp] lemma coe_map (f : S → S') (m : Menu K S) :
    (map f m : Set (Obj K S')) = Obj.map f '' (m : Set (Obj K S)) := rfl

/-- Bundled-menu transactions. -/
def R (m n : Menu K S) := AsymptoticOrder (m : Set (Obj K S)) n

end Menu

namespace Price

/-- Cost of a menu: maximum of the costs. -/
def pay (p : Price K S) (m : Menu K S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : m => p x)

variable (p : Price K S) {x : Obj K S}

lemma pay_le {m : Menu K S} {a : ℝ} : p.pay m ≤ a ↔ ∀ x ∈ m, p x ≤ a := by
  simp [pay]

lemma le_pay {m : Menu K S} (hx : x ∈ m) : p x ≤ p.pay m :=
  p.pay_le.mp le_rfl x hx

lemma pay_achieve (m : Menu K S) : ∃ x ∈ m, x ≠ 0 ∧ p.pay m = p x := by
  obtain ⟨⟨x,hx⟩,hx'⟩ := Finite.exists_max (fun i : m => p i)
  have b : p.pay m ≤ p x := p.pay_le.mpr (fun _ h => hx' ⟨_,h⟩)
  by_cases z : x = 0
  · obtain ⟨y,hy,zy⟩ := m.live
    rw [z,p.zero] at b
    exact ⟨_,hy,zy,le_antisymm (b.trans (p.nonneg y)) (p.le_pay hy)⟩
  · exact ⟨_,hx,z,le_antisymm b (p.le_pay hx)⟩

@[simp]
lemma pay_single (h : x ≠ 0) : p.pay (Menu.single x h) = p x :=
  let ⟨_,h',_,e⟩ := p.pay_achieve (Menu.single x h)
  e.trans (congrArg p h')

@[simp]
lemma pay_scale (c : ℝ) (hc : 0 ≤ c) (m : Menu K S) : (p.scale c hc).pay m = c * p.pay m := by
  apply le_antisymm
  · exact (p.scale c hc).pay_le.mpr
      (fun _ hx => mul_le_mul_of_nonneg_left (p.le_pay hx) hc)
  · obtain ⟨x,hx,_,e⟩ := p.pay_achieve m
    rw [e]
    exact (p.scale c hc).le_pay hx

@[simp]
lemma pay_zero (m : Menu K S) : (0 : Price K S).pay m = 0 :=
  let ⟨_,_,_,e⟩ := (0 : Price K S).pay_achieve m; e

end Price

/-! ### Unbundling tropical prices

A nonzero singleton sub-menu achieves the menu price: throw
away zero, then induct on the remaining possibilities.
-/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Boundary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Boundary coupons

We allow all three resources to be menus.
A penalty is obtained by a difference of pay functions,
zero at a reference price but arbitrarily high away from it
(on a normalized cross section outside a neighborhood).
Contrast also `Tensor/Flat/Compact` on probes.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open TensorPrice
open Filter Topology

set_option maxHeartbeats 50000

variable {K S : Type} [Field K]

variable [Finite S]

/-- Inner/outer alternative on a boundary price, in terms of
three menu resources (demand, credit, yield). -/
def BoundaryBound (U : Set (Price K S)) (γ R : ℝ) (D C Y : Menu K S) (q : Price K S) : Prop :=
  (∃ (t : ℝ) (ht : 0 < t), q.scale t ht.le ∈ U ∧
    t * q.pay D ≤ t * q.pay C + (γ - 1) ∧
    t * q.pay C + (γ - 10) ≤ t * q.pay Y)
    ∨ (q.pay D ≤ q.pay C ∧ q.pay C + R * q.width id ≤ q.pay Y)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Span
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local expansions and bounds on the span of tensors
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]

/-- Payout eligibility (on a tensor and an integer weight). -/
abbrev WeightTest (K S : Type) [Field K] := Obj K S → ℤ → Prop

/-- Local decompositions with mass at most `a` and at most `2^b` terms. -/
def LocalExpansion (L : Layout S X) (v : X → K) (a b : ℝ) (W : WeightTest K S) : Prop :=
  IntegralEntries v ∧ ∃ u : LocalIndex K → ℝ, tax u ≤ a ∧
  ∀ t, ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ (2:ℝ) ^ b ∧
    ∃ (w : I → X → K) (j : I → ℤ),
      (∀ x, v x = ∑ i, w i x) ∧
      ∀ i, LocalBound t (w i) (u t + j i) ∧
        ((Raw.of L (w i)).obj ≠ 0 → W (Raw.of L (w i)).obj (j i))

/-- The tensor is spanned by at most `2^b` tensors with local expansions.
The allowed mass increases by the logarithm of the dimension. -/
def SpanBound (L : Layout S X) (v : X → K) (a b : ℝ) (W : WeightTest K S) : Prop :=
  ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ (2:ℝ) ^ b ∧
    ∃ (c : I → K) (y : I → X → K),
      (∀ x, v x = ∑ i, c i * y i x) ∧
      ∀ i, LocalExpansion L (y i) (a + bits X) b W

/-- The span bound holds for every representative. -/
def HasSpanBound (r : Obj K S) (a b : ℝ) (W : WeightTest K S) : Prop :=
  ∀ ⦃X⦄ [Fintype X] (L : Layout S X) (v : X → K),
    (Raw.of L v).obj = r → SpanBound L v a b W

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Powers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Span bounds for restrictions of tensor powers
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]

variable {σ : K →+* ℂ}

variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {W : WeightTest K S}

/-! ### Bonds and their liquidity -/

universe u

/-- Prices on the working site set, with slopes. -/
structure WeightedPrices (K S : Type) [Field K] (I : Type u) where
  price : I → Price K S
  slope : I → ℝ
  nonneg : ∀ i, 0 ≤ slope i

variable {I : Type u}

/-- Price cut: allowable given a bill at each price. -/
def WeightedPrices.within (P : WeightedPrices K S I) (b : I → ℝ) : WeightTest K S :=
  fun x j => ∀ i, P.price i x + P.slope i * j ≤ b i

/-- A bond: if nonzero, comes by restriction from a tensor with vaults
for its powers, at mass per copy `a`, logarithmic overhead and bill
per copy `b`. -/
def PowerBound (P : WeightedPrices K S I) (x : Obj K S) (a : ℝ) (b : I → ℝ) : Prop :=
  x ≠ 0 →
  ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (v : X → K),
    Obj.Res (Raw.of L v).obj x ∧
    ∃ d, ∀ n : ℕ, LocalExpansion (L.pow n) (tpow v n) (n*a) (charge d n)
      (P.within (fun i => n * b i))

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Weights
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grouping words and restricting to nonnegative weights
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical
open Filter Multiplicative

set_option maxHeartbeats 50000

abbrev GradedTensor (K S : Type) [Field K] :=
  (Multiplicative ℕ × Obj K S) × Multiplicative ℤ

variable {K S : Type} [Field K] {I : Type*}

abbrev issue (n : ℕ) (x : Obj K S) (j : ℤ) : GradedTensor K S :=
  ((ofAdd n, x), ofAdd j)

/-- Tokens meeting the price cut; only unit object at zero length. -/
def WeightedPrices.bank (P : WeightedPrices K S I) (b : I → ℝ) : Submonoid (GradedTensor K S) where
  carrier := {t | P.within (fun i => toAdd t.1.1 * b i) t.1.2 (toAdd t.2) ∧
    (toAdd t.1.1 = 0 → t.1.2 = 1)}
  one_mem' := by
    refine ⟨fun i => ?_, fun _ => rfl⟩
    change P.price i 1 + _ ≤ _
    simp
  mul_mem' := by
    rintro ⟨⟨n, x⟩, j⟩ ⟨⟨m, y⟩, k⟩ ⟨h, hx⟩ ⟨g, hy⟩
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add, Nat.cast_add]
      linarith only [h i, g i, (P.price i).mul_le x y]
    · change toAdd (n*m) = 0 → x * y = 1
      rw [toAdd_mul]
      intro e
      rcases Nat.add_eq_zero_iff.mp e with ⟨a, b⟩
      exact (congrArg₂ (· * ·) (hx a) (hy b)).trans (one_mul _)

/-- Payouts from an inventory, at a given length. -/
def issues (M : Submonoid (GradedTensor K S)) (n : ℕ) : WeightTest K S :=
  fun x j => issue n x j ∈ M

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_UniformBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform bounds for powers of a family of tensors
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S T : Type} [Field K] [NumberField K] {I : Type*}

open Filter
open scoped Pointwise

/-- Bonds uniformly across a menu. -/
def UniformBound (P : WeightedPrices K S I) (U : Set (Obj K S)) (a : ℝ) (b : I → ℝ) : Prop :=
  ∀ x ∈ U, PowerBound P x a b

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Comparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Asymptotic order from price comparisons after arbitrary site maps
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Pointwise Classical

set_option maxHeartbeats 50000

variable {K S : Type} [Field K] [NumberField K]

/-- Finance a lower target via an upper budget at arbitrarily
negative mass, via an extended menu. -/
def PriceComparison (lo hi : Price K S → ℝ) : Prop :=
  ∀ a : ℝ,
    ∃ (J : ℕ) (_ : 0 < J),
    ∃ (T : Type) (_ : Finite T) (i : S → T) (_ : Function.Injective i),
    ∃ (P : WeightedPrices K T (Price K S)) (_ : ∀ p, (P.price p).pull i = p),
    ∃ U : Menu K T, UniformBound P U (J*a) (fun p => J * hi p) ∧
      ∀ q : Price K T, J * lo (q.pull i) ≤ q.pay U

def Finance (D Y : Menu K S) : Prop :=
  PriceComparison (fun p => p.pay D) (fun p => p.pay Y)

universe u

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Expansion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tile expansion

A bond criterion by splitting per column with two weights.
Products give an expansion indexed by words for each power; we
compress by their histograms, as in `Tensor/Price/Sums` (compare
also `splitPower` usage in `Tensor/Flat/Laws`).
Price width and one bit of column bound per factor pay for the
summation along each fiber; weights are consistent by histogram.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [Fintype X] [Fintype Y]

variable {t : LocalIndex K}

/-- Price bound, required only on nonzero tensors. -/
def AtMost (p : Price K S) (x : Obj K S) (b : ℝ) : Prop :=
  x ≠ 0 → p x ≤ b

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Defect
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price defects from local approximations
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]

/-- One tile paying a discounted bill. -/
structure PriceDefect (p : Price K S) where
  tile : Obj K S
  live : tile ≠ 0
  tests : Finset (Obj K S)
  slope : ℝ
  nonneg : 0 ≤ slope
  bond {T : Type} {I : Type 1}
      (f : S → T) (P : WeightedPrices K T I) (scale err : I → ℝ) :
    (∀ i, 0 ≤ scale i) →
    (∀ i, P.slope i = scale i * slope) →
    (∀ i, ∀ x ∈ tests, P.price i (Obj.map f x) ≤ scale i * p x + err i) →
    PowerBound P (Obj.map f tile) (-1)
      (fun i => scale i * (p tile - 20) + 2 * err i)

variable [Laws] [Finite S] {p : Price K S} {L : Layout S X} {v : X → K}

open Filter

/-- Height obstruction on a finite site set. -/
def FiniteObstruction (K S : Type) [Field K] [NumberField K] (p : Price K S) : Prop :=
  ∀ {X} [Fintype X] (L : Layout S X) (v : X → K),
    v ≠ 0 → IntegralEntries v →
    ∀ (a : LocalIndex K → ℝ), tax a < 0 → ∀ δ : ℝ, 0 < δ →
      ¬ ∀ᶠ n : ℕ in atTop, ∀ t, ∃ e, LocalBound t e (n * a t) ∧
        AtMost p (Raw.of (L.pow n) (tpow v n - e)).obj
          (n * (p (Raw.of L v).obj - δ))

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_ThermalPrice_Height
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Bridge theorem and its height input
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open scoped BigOperators

/-- Height input: simultaneous archimedean and dyadic obstruction,
with natural log rates. -/
def Height (K : Subfield ℂ) [NumberField K] (v : Profile) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (T : X → K), T ≠ 0 →
    (∀ i, IsIntegral ℤ (T i)) →
    ∀ (a : (K →+* ℂ) → ℝ) (b δ : ℝ), 0 < δ →
      ∑ σ, (a σ + b) < 0 →
      ¬ ∀ᶠ n : ℕ in atTop,
        let Cheap (E : (Fin n → X) → K) :=
          v.ρ (L.pow n) (K.subtype ∘ (tpow T n - E))
            ≤ Real.exp (n * (ice v L (K.subtype ∘ T) - δ))
        (∀ σ : K →+* ℂ, ∃ E, Cheap E ∧ eu (σ ∘ E) ≤ Real.exp (n * a σ)) ∧
          (∃ E, Cheap E ∧ DyadicNormBound E (Real.exp (n * b)))

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Obstruction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor Tensor.Flat

/-- A tight conic profile with the height obstruction. -/
def HeightObstruction : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∃ v : Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧ ThermalPrice.Height K v

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_WireGeometry_LogPrice
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometry interface: deriving the laws from prices -/

section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

/-- Log prices at finitely many sites. Values on zero tensors don't matter. -/
structure LogPrice (S : Type) where
  val : ∀ {X : Type} [Finite X], Layout S X → (X → ℂ) → ℝ
  d : Distance S
  penalty : ℝ
  penalty_nonneg : 0 ≤ penalty
  restriction : ∀ {X Y : Type} [Finite X] [Finite Y]
    {L : Layout S X} {T : X → ℂ} {M : Layout S Y} {U : Y → ℂ},
    U ≠ 0 → L.Res T M U → val M U ≤ val L T
  prod : ∀ {X Y : Type} [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T : X → ℂ} {U : Y → ℂ},
    T ≠ 0 → U ≠ 0 → val (L.prod M) (tmul T U) = val L T + val M U
  pow : ∀ {X : Type} [Finite X] (L : Layout S X) {T : X → ℂ},
    T ≠ 0 → ∀ n, val (L.pow n) (tpow T n) = n * val L T
  wire : ∀ (s t : S) (X : Type) [Finite X] [Nonempty X],
    val (Layout.wire s t X) (wire X ℂ) = d s t * bits X
  add : ∀ {X : Type} [Finite X] (L : Layout S X) {T U : X → ℂ},
    T ≠ 0 → U ≠ 0 → T + U ≠ 0 → val L (T + U) ≤ max (val L T) (val L U) + penalty

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorPrice_Labels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {Y J : Type}

section

variable [Finite I] [Finite J] [Finite X] [Finite Y]

namespace Raw
variable (K)

/-- Forgetting sites; as in Price.Width. -/
lemma label_drop {f : I → S} {g : J → S} (hs : Set.range g ⊆ Set.range f) [Nonempty X] :
    (label K f X).obj.Res (label K g X).obj := by
  rcases isEmpty_or_nonempty J with h|h
  · refine Obj.Res.pure (label_ne _ _ _) ?_
    exact ((Layout.shared g X).pure_const (1 : K)).congr (by
      intro x
      change _ = shared _ _ _ x
      simp [shared])
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply Obj.res_obj.mpr
  change (Layout.shared f X).Res (shared I X K) _ (shared J X K)
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : K) else 0)

lemma label_inj (f : I → S) (e : X ↪ Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  apply Obj.res_obj.mpr
  change (Layout.shared f Y).Res (shared I Y K) _ (shared I X K)
  have k : shared I X K = fun a => shared I Y K (fun i => e (a i)) := by
    ext; simp [shared]
  rw [k]
  exact Layout.res_pull _ hf

lemma label_le_bits (f : I → S) [Nonempty X] [Nonempty Y] (h : bits X ≤ bits Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact label_inj _ _ e

lemma edge_label (a b : S) :
    (edge K a b X).obj = (label K (fun i : Bool => if i then b else a) X).obj := by
  refine (obj_eq.mpr (.inl ⟨Equiv.boolArrowEquivProd X, ?_, ?_⟩)).symm
  · exact fun _ _ _ h => ⟨h false,h true⟩
  · intro x
    change shared Bool X K x = wire X K (x false,x true)
    simp [shared, wire, eq_comm]

end Raw
end

namespace Price

variable [Finite I] [Finite J] [Finite X] (p : Price K S)

/-- Width is price per bit (adapt Profile.sh_eq). -/
lemma label [Nonempty X] (g : I → S) :
    p (Raw.label K g X).obj = p.width g * bits X := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt
    (p.width g / |p (Raw.label K g X).obj - p.width g * bits X|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits X⌋₊
  have lo : (m:ℝ) ≤ n * bits X :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits X ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * p.width g ≤ n * p (Raw.label K g X).obj := by
    rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  have h2 : n * p (Raw.label K g X).obj ≤ ↑(m + 1 : ℕ) * p.width g := by
    rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (p.width_nonneg g),
    mul_le_mul_of_nonneg_right hi (p.width_nonneg g)]

lemma edge [Nonempty X] (a b : S) :
    p (Raw.edge K a b X).obj = p.d a b * bits X := by
  rw [d,Raw.edge_label,Raw.edge_label,p.label]
  rfl

end Price

/-! ### Shared selection -/

/-- Supply a sum by a common source and a shared label. -/
lemma Raw.select [Finite I] [Finite X] [Fintype J] [Nonempty J]
    (g : I → S) (r : Raw K S) (hr : r.lay.supp ⊆ Set.range g)
    (L : Layout S X) (hL : L.supp ⊆ Set.range g)
    (u : J → X → K) (hu : ∀ j, r.obj.Res (Raw.of L (u j)).obj) :
    (r.obj * (Raw.label K g J).obj).Res (Raw.of L (∑ j, u j)).obj := by
  let s := (Set.finite_range g).toFinset
  have e : (s : Set S) = Set.range g := Set.Finite.coe_toFinset _
  have sub : Set.range (fun i : s => (i : S)) ⊆ Set.range g := by
    rintro _ ⟨i,rfl⟩
    rw [← e]
    exact i.2
  refine ((Obj.Res.refl _).mul (Raw.label_drop _ sub)).trans ?_
  rw [← Raw.prod_obj, Obj.res_obj, show ∑ j, u j = fun x => ∑ j, u j x by ext; simp]
  exact Layout.res_sum_shared s (hr.trans (le_of_eq e.symm)) (hL.trans (le_of_eq e.symm))
    (fun j => Obj.res_obj.mp (hu j))

/-! ### The power unit and comparison -/

def coin (K S : Type) [Field K] [Finite S] : Obj K S :=
  (Raw.label K id (Fin 2)).obj

section Compare

variable [Finite S]

lemma coin_ne : coin K S ≠ 0 := Raw.label_ne _ _ _

end Compare

/-! ### Motion

Given separating functions that work concurrently as local
observables in the old and new layouts, ship all of them.
-/

/-! ### Sharp shared-label summation -/

section Sum
variable [Finite I] [Finite X] [Fintype J] [Nonempty J]

/-- A sum is transactionally attainable, paying a shared label. -/
lemma tx_sum (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g)
    (V : Set (Obj K S)) (hl : Live V)
    (hV : ∀ j, (Raw.of L (t j)).obj * (Raw.label K g J).obj ∈ V) :
    AsymptoticOrder {(Raw.of L (∑ j, t j)).obj} V := by
  apply tx_of_exact hl
  intro ε he
  obtain ⟨n,hn,hcard⟩ :=
    ((eventually_gt_atTop 0).and (eventually_bits_types J he)).exists
  let w (f : Fin n → J) := tpi (fun i => t (f i))
  have eq (f) : (Raw.of (L.pow n) (w f)).obj = ∏ i, (Raw.of L (t (f i))).obj :=
    Raw.pi_obj (fun i => Raw.of L (t (f i)))
  refine ⟨n,hn,(Raw.of L (∑ j, t j)).power n, Raw.power_obj ..,
    J → Fin (n+1), inferInstance, inferInstance, hcard,
    fun a => ∑ f, if wordType f = a then w f else 0, ?_, ?_⟩
  · intro x
    change ∏ i, (∑ j, t j) (x i) = ∑ _, _
    rw [show (∑ j, t j) = fun y => ∑ j, t j y by ext; simp, Fintype.prod_sum]
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [w,ite_apply]
  intro a
  obtain ⟨f,hf⟩ : ∃ f : Fin n → J, ∀ b, wordType b = a → wordType f = a := by
    by_cases k : ∃ f : Fin n → J, wordType f = a
    · exact ⟨_,fun _ _ => k.choose_spec⟩
    · exact ⟨Classical.ofNonempty,fun _ q => (k ⟨_,q⟩).elim⟩
  have hs := (L.supp_pow n).trans h
  refine ⟨_,?_,Raw.select g (Raw.of (L.pow n) (w f)) hs (L.pow n) hs _ (fun b => ?_)⟩
  · rw [eq, ← Raw.label_pow]
    exact Set.mem_pow_iff_prod.mpr
      ⟨fun i => (Raw.of L (t (f i))).obj * (Raw.label K g J).obj, fun i => hV _,
        by simp [Finset.prod_mul_distrib]⟩
  · dsimp only
    split
    next hb =>
      obtain ⟨e,he⟩ := perm_of_wordType_eq ((hf b hb).trans hb.symm)
      rw [eq,eq,Fintype.prod_equiv e _ (fun i => (Raw.of L (t (b i))).obj)
        (fun i => by simp only [he])]
    next =>
      rw [(Raw.obj_zero (r := Raw.of _ 0)).mpr rfl]
      exact Obj.Res.zero _

namespace Price
variable (p : Price K S)

lemma sum_hit (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g)
    (z : (Raw.of L (∑ j, t j)).obj ≠ 0) :
    ∃ j, (Raw.of L (t j)).obj ≠ 0 ∧
      p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J := by
  have hn : ∃ j, t j ≠ 0 := by
    by_contra! k
    exact Raw.obj_ne.mp z (show ∑ j, t j = _ from Finset.sum_eq_zero (fun _ _ => k _))
  obtain ⟨i,hi⟩ := hn
  let y (j) := (Raw.of L (t j)).obj * (Raw.label K g J).obj
  let V : Menu K S := ⟨Set.range y, Set.finite_range _,
    y i, Set.mem_range_self _, mul_ne_zero (Raw.obj_ne.mpr hi) (Raw.label_ne _ _ _)⟩
  obtain ⟨_,⟨j,rfl⟩,hz,e⟩ := p.pay_achieve V
  obtain ⟨_,hx,k⟩ := p.tx V.finite V.live
    (tx_sum L t g h _ V.live (fun _ => Set.mem_range_self _))
  rw [← p.label]
  exact ⟨j,(mul_ne_zero_iff.mp hz).1,
    k.trans ((p.le_pay hx).trans (e.le.trans (p.mul_le _ _)))⟩

lemma summation (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J := by
  by_cases z : (Raw.of L (∑ j, t j)).obj = 0
  · rw [z,p.zero]
    exact ⟨Classical.ofNonempty,
      add_nonneg (p.nonneg _) (mul_nonneg (p.width_nonneg _) (bits_nonneg _))⟩
  obtain ⟨_,_,b⟩ := p.sum_hit L t g h z
  exact ⟨_,b⟩

end Price

end Sum

/-! ### Wire laws in the complex case -/
open WireGeometry

def Price.logPrice [Finite S] (p : Price ℂ S) : LogPrice S where
  val L T := p (Raw.of L T).obj
  d := p.d
  penalty := p.width id
  penalty_nonneg := p.width_nonneg _
  restriction _ h := p.res (Obj.res_obj.mpr h)
  prod L M T U h k := p.mul (x := (Raw.of L T).obj) (y := (Raw.of M U).obj) (Raw.obj_ne.mpr h) (Raw.obj_ne.mpr k)
  pow L T _ n := by
    change p ((Raw.of L T).power n).obj = _
    rw [Raw.power_obj,p.pow]
  wire _ _ _ _ _ := p.edge _ _
  add {X} _ L {T U} _ _ _ := by
    obtain ⟨j,b⟩ := p.summation L (fun b : Bool => if b then T else U) id (by simp)
    simp only [bits_bool,mul_one,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] at b
    apply b.trans
    split
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorPrice_Mask
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: masking and field change.

In packet ticketing, the primitive restriction kernels
may be required to be masks (0/1). Thus field compatible.
Use to extend prices to complex tensors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {Y : Type}

/-- Mask restriction, given by a pure integer 0/1 kernel. -/
def Mask (r s : Raw K S) : Prop :=
  ∃ k : r.X × s.X → ℤ, (r.lay.prod s.lay).Pure k ∧
    (∀ p, k p = 0 ∨ k p = 1) ∧
    ∀ j, s.val j = ∑ᶠ i, r.val i * (k (i,j) : K)

/-- An alphabet that contains enough mask outputs.
For each primitive input word, choose a representative
such that masks on its powers contribute packets. -/
def Receives (A : Alpha K S) (V : Set (Obj K S)) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ x ∈ V^m, ∃ r : Raw K S, r.obj = x ∧
    ∀ (n : ℕ), 0 < n → ∀ s : Raw K S, Mask (r.power n) s → (m*n,s.obj) ∈ A

/-! ### Base change

Any embedding; the application only needs embedding into
complex numbers.
-/
variable {F : Type} [Field F] (σ : K →+* F)

variable {V : Set (Obj K S)}

def basePkt (p : ℕ × Obj K S) : ℕ × Obj F S := (p.1,Obj.base σ p.2)

lemma Live.base (h : Live V) : Live (Obj.base σ '' V) :=
  let ⟨_,hx,z⟩ := h
  ⟨_,⟨_,hx,rfl⟩,by simpa using z⟩

def Menu.base : Menu K S →* Menu F S where
  toFun m := ⟨_,m.finite.image _,m.live.base σ⟩
  map_one' := SetLike.coe_injective (by
    change _ '' (1 : Set (Obj K S)) = 1
    rw [Set.image_one,map_one]
    rfl)
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul _)

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorPrice_Square
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

open Tensor Tensor.WireGeometry
open scoped Classical

open Filter Topology
open scoped Pointwise

namespace Square

abbrev bridge (a b : S) := (Raw.edge ℚ a b (Fin 2)).obj
abbrev Side₁ := bridge 0 1 * bridge 2 3
abbrev Side₂ := bridge 0 3 * bridge 2 1
abbrev diagonal := (Raw.edge ℚ (0 : S) 2 (Fin 2)).prod (Raw.edge ℚ (1 : S) 3 (Fin 2))
abbrev cross := diagonal.obj

def stock : Set (Obj ℚ S) := {Side₁, Side₂}

abbrev Cheap (b : ℝ) (r : Raw ℚ S) :=
  TP (r.lay.map put) (fun i => (r.val i : ℂ)) b

/-- Objects cheap after square placement, also integral and tiny.
Here `f=1` to charge for format size before masking, `f=0` afterwards. -/
def Safe (f a b : ℝ) (x : Obj ℚ S) :=
  ∀ r : Raw ℚ S, r.obj = x →
    (∀ i, ShortEntry (a - f * bits r.X) (r.val i)) ∧ Cheap b r

variable {f a b a' b' : ℝ} {x y : Obj ℚ S}

def SafeAt (f : ℝ) (m : ℕ) (x : Obj ℚ S) :=
  Safe f (4*m) (8*m) x

def alphabet : Alpha ℚ S := {p | SafeAt 0 p.1 p.2}

abbrev X := diagonal.X
abbrev I (n : ℕ) := Fin n → X
abbrev layout : Layout Plane X := diagonal.lay.map put
abbrev Y : X → ℂ := tmul (wire (Fin 2) ℂ) (wire (Fin 2) ℂ)
abbrev Yn (n : ℕ) : I n → ℤ := tpow (tmul (wire (Fin 2) ℤ) (wire (Fin 2) ℤ)) n

variable {n : ℕ}

def GoodSpace (n : ℕ) (V : Submodule ℂ (I n → ℂ)) :=
  ∀ t ∈ V, TP (layout.pow n) t (9*n)

def gap (n : ℕ) (V : Submodule ℂ (I n → ℂ)) :=
  ¬ ∃ z d : I n → ℤ, (fun i => (z i : ℂ)) ∈ V ∧
      ∀ i, |(Yn n i : ℝ) - z i / (↑((2:ℤ)^(22*n)) : ℝ) - ↑((2:ℤ)^(400*n)) * d i| ≤
        (Fintype.card (I n) : ℝ)^2 / 2^(13*n)

end Square

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_Map
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Port maps

Basic API for the diagonal argument. A port map `G : Map V` is a multigraph on
`V`, with each vertex carrying four ports. Ports (`Port`) are numbered in cyclic
order 0–3 at each vertex. The datum of vertex plus port is a dart (`Dart V`).
The darts are paired by an involution `G.flip`, with the convention that a fixed
point denotes an unpaired port (stub).

All definitions here are combinatorial. Cf. the `PortGraph` API in
`OAI.LinearAlgebra.SpectralBooks`; we use fixed slots and no independent edge
type. Connectivity does not take into account the cyclic order.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {I V W α β : Type}

namespace Map

variable (G : Map V)

variable {G} {x y z : V}

theorem Adj.symm (h : G.Adj x y) : G.Adj y x := by
  rcases h with ⟨i, rfl⟩
  simpa using G.adj_flip (G.flip (x, i))

theorem Reach.symm (h : G.Reach x y) : G.Reach y x :=
  h.induct (P := (G.Reach · x)) (.refl _) fun v i hv => (G.adj_flip (v, i)).symm.reach.trans hv

end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DiskBasic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary disk calculus and joining port maps
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Signed area -/

/-! ## Flow identities -/

section Flow

variable {V A : Type} [AddCommGroup A] {G : Map V} {b : List (Dart V)} {u : Dart V → A}

variable [IsAddTorsionFree A]

theorem Flow.zero (h : G.Flow b u) (d : Dart V) (hd : d ∉ b) (hs : G.flip d = d) :
    u d = 0 :=
  neg_eq_self.mp (by simpa [hs] using (h.neg d hd).symm)

end Flow

/-! ## Change of names -/

/-! ## Join

Given a family of maps with marked stubs, and a wiring of those stubs (an
involution of the combined stub set, again with fixed points allowed), join
the maps to a single map by connecting as indicated. -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DSLGrid
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

namespace LoomGrid

variable {n m b : ℕ}

/-- Horizontal and vertical edges. -/
def turn : Dart (V n m) → Dart (V n m)
  | ((i,j),0) => Fin.cases ((0,j),0) (fun i => ((i.castSucc,j),2)) i
  | ((i,j),1) => Fin.lastCases ((i,Fin.last m),1) (fun j => ((i,j.succ),3)) j
  | ((i,j),2) => Fin.lastCases ((Fin.last n,j),2) (fun i => ((i.succ,j),0)) i
  | ((i,j),3) => Fin.cases ((i,0),3) (fun j => ((i,j.castSucc),1)) j

@[simp] theorem turn_up_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((0,j),0) = ((0,j),0) := by simp [turn]

@[simp] theorem turn_up (i : Fin n) (j : Fin (m+1)) :
    turn ((i.succ,j),0) = ((i.castSucc,j),2) := by simp [turn]

@[simp] theorem turn_right_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,Fin.last m),1) = ((i,Fin.last m),1) := by simp [turn]

@[simp] theorem turn_right (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.castSucc),1) = ((i,j.succ),3) := by simp [turn]

@[simp] theorem turn_down_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((Fin.last n,j),2) = ((Fin.last n,j),2) := by simp [turn]

@[simp] theorem turn_down (i : Fin n) (j : Fin (m+1)) :
    turn ((i.castSucc,j),2) = ((i.succ,j),0) := by simp [turn]

@[simp] theorem turn_left_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,0),3) = ((i,0),3) := by simp [turn]

@[simp] theorem turn_left (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.succ),3) = ((i,j.castSucc),1) := by simp [turn]

def grid (n m : ℕ) : Map (V n m) where
  flip := turn
  involutive := by
    rintro ⟨⟨i,j⟩,p⟩
    fin_cases p
    · cases i using Fin.cases <;> simp
    · cases j using Fin.lastCases <;> simp
    · cases i using Fin.lastCases <;> simp
    · cases j using Fin.cases <;> simp

@[simp] theorem flip : (grid n m).flip = turn := rfl

theorem connected : (grid n m).Preconn := by
  have h (i j) : (grid n m).Reach (0,0) (i,j) := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        apply ih.trans
        simpa using (grid n m).reach_flip ((0,j.castSucc),1)
    | succ i ih =>
      apply ih.trans
      simpa using (grid n m).reach_flip ((i.castSucc,j),2)
  exact fun (i,j) (i',j') => (h i j).symm.trans (h i' j')

/-! ### Disk calculation by sweeping rows -/

section

open Map

theorem cell_glue (u r d l : _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) (closed : u + r + d + l = 0)
    (X : List _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) (h : X.sum = r) :
    (u :: (X ++ [d])).sum + l = 0 ∧
    area [u,r,d,l] + area X = area (u :: (X ++ [d])) := by
  refine ⟨by simpa [h, ← add_assoc], ?_⟩
  change area ([u,r,d] ++ [l]) + _ = _
  rw [area_append_closed _ _ (by simpa [← add_assoc])]
  simp [area_cons, area_append, h, add_comm, add_left_comm]

theorem row_sweep (u r d l : Fin (m+1) → _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane)
    (closed : ∀ j, u j + r j + d j + l j = 0)
    (adjacent : ∀ j : Fin m, l j.succ = - r j.castSucc)
    (right : r (Fin.last m) = 0) :
    (List.ofFn u ++ (List.ofFn d).reverse).sum + l 0 = 0 ∧
    ∑ j, area [u j,r j,d j,l j] = area (List.ofFn u ++ (List.ofFn d).reverse) := by
  induction m with
  | zero =>
    simpa [List.ofFn_succ] using cell_glue _ _ _ _ (closed 0) [] right.symm
  | succ m ih =>
    obtain ⟨hs,ha⟩ := ih (u <| Fin.succ ·) (r <| Fin.succ ·) (d <| Fin.succ ·) (l <| Fin.succ ·)
      (fun j => closed _) (fun j => adjacent j.succ) right
    rw [adjacent, Fin.castSucc_zero, ← sub_eq_add_neg, sub_eq_zero] at hs
    rw [List.ofFn_succ, List.ofFn_succ (f:=d), List.reverse_cons, List.cons_append,
      ← List.append_assoc, Fin.sum_univ_succ, ha]
    exact cell_glue _ _ _ _ (closed 0) _ hs

theorem area_prefix {t : ℕ} (f : Fin t → _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) (hb : b ≤ t)
    (h : ∀ j, b ≤ j.val → f j = 0) :
    area (List.ofFn f) = area (List.ofFn (fun j => f (Fin.castLE hb j))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  have he : List.ofFn (fun j => f (Fin.natAdd b j)) = List.replicate k 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
    rintro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact h _ (Nat.le_add_right ..)
  rw [List.ofFn_add, he, area_append]
  simp

def start (hb : b ≤ m+1) (k : Fin b) : V n m :=
  (0, Fin.castLE hb k)

theorem disk (hb : b ≤ m+1) :
    (grid n m).Disk (List.ofFn fun k : Fin b => (start hb k,0)) := by
  intro u hu
  let A (i) (p) := area (List.ofFn fun j => u ((i,j),p))
  have off (i j) {p : Port} (hp : p ≠ 0) :
      ((i,j),p) ∉ List.ofFn (fun k => (start (n:=n) hb k,0)) := by
    simp [Ne.symm hp]
  have hrow (i) : ∑ j, vertexArea u (i,j) = A i 0 - A i 2 := by
    have left := hu.zero ((i,0),3) (off _ _ (by decide)) (by simp)
    have right := hu.zero ((i,Fin.last m),1) (off _ _ (by decide)) (by simp)
    obtain ⟨hs,ha⟩ := row_sweep
      (fun j => u ((i,j),0)) (fun j => u ((i,j),1))
      (fun j => u ((i,j),2)) (fun j => u ((i,j),3))
      (fun j => by simpa [Fin.sum_univ_four] using hu.sum (i,j))
      (fun j => by simpa using hu.neg ((i,j.castSucc),1) (off _ _ (by decide))) right
    rw [left, add_zero, List.sum_append] at hs
    rw [area_append_closed _ _ hs, area_reverse] at ha
    rw [sub_eq_add_neg]
    exact ha
  have hstep (i : Fin n) : A i.succ 0 = A i.castSucc 2 := by
    unfold A
    rw [← area_map_neg (List.ofFn fun j => u ((i.castSucc,j),2)), List.map_ofFn]
    exact congrArg (area ∘ List.ofFn) (funext (fun j => by
      simpa using hu.neg ((i.castSucc,j),2) (off _ _ (by decide))))
  have hlast : A (Fin.last n) 2 = 0 := by
    unfold A
    rw [area_prefix _ (Nat.zero_le _) (fun j _ =>
      hu.zero _ (off _ _ (by decide)) (by simp))]
    simp
  rw [totalArea_eq, Fintype.sum_prod_type, List.map_ofFn]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => A i 2), hlast, add_zero]
  simp_rw [hstep]
  rw [add_sub_cancel_right]
  apply area_prefix _ hb
  intro j hj
  apply hu.zero _ _ (by simp)
  intro he
  obtain ⟨k,he⟩ := List.mem_ofFn.mp he
  have hj' : Fin.castLE hb k = j := congrArg (fun x => x.1.2) he
  subst j
  exact Nat.not_lt_of_ge hj k.isLt

end

def terminal (b : ℕ) (v : V n m) : Option (Fin b) :=
  if h : v.1 = 0 ∧ v.2.val < b then some ⟨v.2,h.2⟩ else none

theorem terminal_iff (hb : b ≤ m+1) (v : V n m) (k : Fin b) :
    terminal b v = some k ↔ v = start hb k := by
  constructor
  · unfold terminal
    split
    · rintro h
      obtain rfl := Option.some.inj h
      exact Prod.ext (by rename_i h'; exact h'.1) rfl
    · simp
  · rintro rfl
    simp [terminal, start]

theorem panel (hb : b ≤ m+1) : (grid n m).Panel (terminal b) where
  preconn := connected
  each k := by simp [terminal_iff hb]
  stub := by
    rintro ⟨i,j⟩ h
    simp [terminal] at h
    simp [h.1]
  disk_of r hr := by
    rw [show r = start hb from funext (fun k => (terminal_iff hb _ _).mp (hr k))]
    exact disk hb

/-! ### Installing a loom -/

variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)

abbrev State (v : V n m) :=
  {q : Bool × L.Word // L.ok v.1 v.2 q.1 q.2}

/-- Carry column word on vertical edges, row bit on horizontal edges. -/
def label {v : V n m} (s : State L v) (p : Port) : ℕ :=
  if p = 0 ∨ p = 2 then name s.val.2 else name s.val.1

def rule (v : V n m) : LocalRule where
  state := State L v
  msg := fun s p => (label L s p, label L s p)
  wt := fun s => if v = (0,0) then L.score s.val.2 else 1

def slab : Slab b where
  V := V n m
  G := grid n m
  terminal := terminal b
  panel := panel L.le
  rule := rule L
  bit := fun _ s => L.bit s.val.2

def run (a : α) : ∀ v, State L v :=
  fun v => ⟨(L.row a v.1, L.col a v.2), L.valid a _ _⟩

def valid (u : ∀ v, State L v) : Prop :=
  (grid n m).Match (LocalRule.messages (rule L) u)

end LoomGrid

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DiskEuler
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler certificate of the disk identity

The cut faces are the orbits of the corner permutation, with breaks at
the boundary stubs. We show that for connected maps with nonempty boundary
the disk identity is characterized by:

* a dimension count on the space of cut-face potentials (Euler formula),
* an order condition on the cut faces running along the boundary.

This is a discrete Stokes argument using duality: disk is equivalent to
the possibility of integrating every flow into cut-face potentials
with prescribed boundary traces.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler

open Function Module
open scoped Classical

variable {V : Type}

def rot : Equiv.Perm (Dart V) :=
  (Equiv.refl V).prodCongr (Equiv.addRight 1)

structure Net (V : Type) (b : ℕ) where
  g : Map V
  t : Fin b → Dart V
  inj : Injective t
  fixed : ∀ i, g.flip (t i) = t i
  conn : g.Preconn

namespace Net

variable {b : ℕ} (n : Net V b)

def boundary : List (Dart V) := List.ofFn n.t

theorem mem (i : Fin b) : n.t i ∈ n.boundary := by simp [boundary]

theorem fixed_of_mem (d : Dart V) (hd : d ∈ n.boundary) : n.g.flip d = d := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact n.fixed i

theorem other {d : Dart V} (hd : d ∉ n.boundary) : n.g.flip d ∉ n.boundary :=
  fun he => hd (by rwa [← n.g.flip_flip d, n.fixed_of_mem _ he])

def A : Submodule ℚ (Dart V → ℚ) where
  carrier := {x | ∀ d ∉ n.boundary, x (n.g.flip d) = -x d}
  add_mem' hx hy := fun d hd => by
    simp only [Pi.add_apply, hx d hd, hy d hd, neg_add]
  zero_mem' := fun _ _ => by simp
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]

def B : n.A →ₗ[ℚ] (V → ℚ) where
  toFun x v := ∑ p, x.val (v,p)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

theorem sum_single_port (d : Dart V) (v : V) :
    ∑ p, single d (v,p) = single d.1 v := by
  obtain ⟨w,q⟩ := d
  by_cases h : v = w <;> simp [single, h]

def endSpike (i : Fin b) : n.A := ⟨single (n.t i), by
  intro d hd
  have h : d ≠ n.t i := by rintro rfl; exact hd (n.mem i)
  have k : n.g.flip d ≠ n.t i := fun e => n.other hd (e.symm ▸ n.mem i)
  simp [single,h,k]⟩

theorem B_endSpike (i : Fin b) :
    n.B (n.endSpike i) = single (n.t i).1 := funext (sum_single_port _)

end Net

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_GrammarProject
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projections of soup languages

A projection is a map forgetting some of the information on a record. It
maps balanced configurations upstairs to balanced configurations downstairs.
Fibers can therefore be studied over one fixed panel. An equivalence criterion
is unique liftability, which simplifies annotation by deterministic certificates.
We apply this in particular to "decks": knits with an extra layer of
numerical states.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {b : ℕ} {D : Type}

/-! ## Economical coding of sockets -/

namespace Kit

/-- Trim the alphabet to keys used on some record. -/
def trim (U : Kit b D) : Kit b D := by
  let key (z : U.R × Port × Bool) :=
    if z.2.2 then (U.sock z.1 z.2.1).1 else (U.sock z.1 z.2.1).2
  let snd (p : Socket (Set.range key)) : Socket U.K := (p.1,p.2)
  refine { U with
    K := Set.range key
    sock := fun r i => (⟨_,⟨(r,i,true), rfl⟩⟩, ⟨_,⟨(r,i,false), rfl⟩⟩)
    sound := ?_
  }
  intro V _ hne G f hm hr
  have hm' : G.Match (onPorts U.sock f) := fun d => congrArg snd (hm d)
  obtain ⟨hi,hp⟩ := U.sound hne G f hm' hr
  exact ⟨fun _ _ h => hi (congrArg snd h), hp⟩

instance instFiniteKTrim (U : Kit b D) : Finite U.trim.K := Set.finite_range _

theorem same_trim (U : Kit b D) : SameMatches U.sock U.trim.sock := by
  intro _ _ _ _
  simp [trim, Prod.ext_iff, Subtype.ext_iff]

def trimRefines (U : Kit b D) : U.trim.Refines U where
  forget := id
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible := fun h => U.same_trim.mpr h
  wt _ := rfl
  bijective _ := by
    apply Knit.Proj.bijective_cfg
    intro W _ G f _ hm
    refine ⟨f, ⟨(fun _ => rfl), (SameMatches.match_iff U.same_trim).mp hm⟩, fun g hg => ?_⟩
    exact funext hg.1

end Kit
/-! ## Numerical layers -/

/-! ## Disintegration over projected configurations -/

open Classical

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_HostNetwork
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distributed verification of traces

We are constructing the diagonalizing host. The state guessed at each
processor will include blocks of records; the global specifications
include sorting and scanning copies of the distributed records. We need
the host tensors to check these specs from data in their immediate
neighborhoods, at bounded costs, and with unique trace witnesses.

Here we formalize this for **networks**. Each layer is given by
an update rule on each entry which can peek at the partner (index
toggling one bit). Records are distributed in blocks at processors
of the hypercube, so layer correctness is checkable locally.

Our networks:

* distributed Batcher sorting from the VP vs VNP release;
* cyclic shift to access predecessor (so we can verify a recurrence
  in a scan of the array).

Thus the traces and their verification can be very simple: logarithmic
or squared-logarithmic layers and direct checks of each update.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec Batcher
variable {s : Scale} {α : Type} {b h : ℕ}

/-! ## Layout -/

variable {σ : Type} {w k : ℕ} {S : Signals σ}

/-! ## Networks -/

namespace Net

variable (N : Net (s.L+h) α)

abbrev traceCodec (c : Codec α) : Codec N.Trace :=
  pi (fun _ => blockCodec h c)

/-- The mathematically correct trace. -/
def trace (x : s.pid → Block h α) (p : s.pid) : N.Trace :=
  fun t i => N.run (flatten s h x) t (slot s h (p, i))

/-- Owner `p` starts with block `x`. `v` is a neighborhood of traces. -/
def Check (p : s.pid) (x : Block h α) (v : Dir s → N.Trace) : Prop :=
  (∀ i, v none 0 i = x i) ∧
    ∀ (t : Fin N.depth) (i : Pos h),
      let a := partnerIndex s h (N.dir t) i
      v none t.succ i =
        N.upd t (slot s h (p, i)) (v none t.castSucc i) (v a.1 t.castSucc a.2)

/-! ### Verification costs

With accessor costs bounded by `k` and update result bit costs bounded by `j`
(under these costs), the following suffices to check correctness.
-/

def testCost (c : Codec α) (k j : ℕ) :=
  2^h * (c.len * (k+k+2) + 1) + N.depth * (2^h * (c.len * (k+j+2)+1) + 1) + 1

variable {c : Codec α}

theorem fast_trace (hc : c.Fast w k) :
    (N.traceCodec c).Fast w ((N.depth+1) * (2^h * (k+1) + 1)) :=
  fast_pi_fin _ (fast_pi_fin _ hc)

/-- Cheap update rule (at processor `p`). -/
def Quick (c : Codec α) (w : ℕ) (S : Signals σ) (p : σ → s.pid) (k j : ℕ) : Prop :=
  ∀ t i (f g : σ → α), c.Easy w S k f → c.Easy w S k g →
    c.Easy w S j (fun x => N.upd t (slot s h (p x, i)) (f x) (g x))

end Net

/-! ## Sorting -/

section
variable [LinearOrder α]

theorem sorter_depth (b : ℕ) (α : Type) [LinearOrder α] :
    (sorter b α).depth ≤ b ^ 2 :=
  length_layers _


/-- Local certificate that a distributed array is sorted. -/
def CheckSorted (p : s.pid) (x : Block h α) (v : Dir s → (sorter (s.L+h) α).Trace) : Prop :=
  (sorter (s.L+h) α).Check p x v ∧ ∀ i, (sorter (s.L+h) α).last (v none) i = x i

end

/-! ## Cyclic shift -/

namespace Shift

open Classical

theorem source_succ (t : Fin b) (i : Pos b) :
    source (t.val+1) i = if Owe i t then source t (xorBit t i) else source t i := by
  split
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj, xorBit_bit]
    rcases lt_trichotomy j t.val with h|h|h
    · simp [h, h.ne', show j < t.val+1 by omega, owe_xor_iff i t h.le]
    · subst j; simp [hi]
    · simp [h.ne, not_lt_of_ge h.le, show ¬ j < t.val+1 by omega]
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj]
    by_cases h : j = t.val
    · subst j; simp [hi]
    · simp only [show (j < t.val+1) = (j < t.val) by exact propext (by omega)]

end Shift

open Shift

open Classical in
@[no_expose] def shift (b : ℕ) (α : Type) : Net b α where
  depth := b
  dir t := t
  upd t i a y := if Owe i t then y else a
  run x t i := x (source t i)
  zero x := by funext i; simp [source_zero]
  succ x t i := by
    change x (source (t.val+1) i) = _
    rw [source_succ, apply_ite x]
    rfl

theorem shift_depth (b : ℕ) (α : Type) : (shift b α).depth = b := by unfold shift; rfl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_HostCargo
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distributed cargo check

Each site fields a block of letters: signed amounts addressed to named
addresses. A global condition ("fit") asks, for each address, that the
total addressed to it is at most its threshold (0 or 1).

Certificate: traces. Sort all letters by address. For each segment of
equal-address letters, take the running sum (the certificate includes
these accumulator values). Shift a copy of this array by one to enable
local checking of

* correspondence with the sorted array;
* accumulator recurrence, including resets;
* bound at each segment end.

We prove this works with unique witnesses, a small enough certificate,
and a cheap local predicate. Later this will check global additive conditions
in the signed count computed by our host.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec
variable (s : Scale)

variable {s}

namespace Cargo

open Classical

/-! ## Certificate -/

abbrev sortNet (s : Scale) := sorter (s.L + ch s) (Letter s)
abbrev shiftNet (s : Scale) := shift (s.L + ch s) (Bundle s)

abbrev Cert (s : Scale) := (sortNet s).Trace × AccBlock s × (shiftNet s).Trace

abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod <|
    (blockCodec _ (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s))

def bundle (t : (sortNet s).Trace) (z : AccBlock s) : Block (ch s) (Bundle s) :=
  fun i => ((sortNet s).last t i, z i)

def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s) : Prop :=
  let y := bundle (v none).1 (v none).2.1
  (sortNet s).Check p x (fun d => (v d).1) ∧
  (shiftNet s).Check p y (fun d => (v d).2.2) ∧
  ∀ i, Step (slot s _ (p, i)) (y i) ((shiftNet s).last (v none).2.2 i)

section
variable (x : s.pid → CargoBlock s)

def sorted := (sortNet s).output (flatten s _ x)

def totals := (flatten s _).symm (running (sorted x))

def message (z : s.pid → AccBlock s) (p : s.pid) :=
  bundle ((sortNet s).trace x p) (z p)

def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p, (shiftNet s).trace (message x (totals x)) p)

end
end Cargo

/-! ## Complexity -/

section

variable (s) (w : ℕ)

set_option maxRecDepth 4000000 in
theorem fast_addr : (addrCodec s).Fast w (s.B (10^612)) :=
  ((fast_box s w).sum ((fast_fin 3).sum (fast_word_fin w s.L))).mono (by
    rw [show Nat.clog 2 3 = 2 by decide]
    exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat
    (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0)
    (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0)
    (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 3) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true
    (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3)))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 15)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s
    (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 5))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 5))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem fast_letter : (letterCodec s).Fast w (s.B (10^613)) :=
  (((fast_addr s w).prod (fast_amt s w)).equiv _).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

namespace Cargo

set_option maxRecDepth 4000000 in
theorem fast_bundle : (bundleCodec s).Fast w (s.B (10^614)) :=
  ((fast_letter s w).prod (fast_acc s w)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := sorter_depth ..
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le

end Cargo
end

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_HostPacket
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packets and plans

We define a universal signed count for the diagonalizing host.

* A packet will, in a simulation, stand for a row of the simulated soup,
  or blank, or an exterior contribution (the use of an input bit in the soup).
  Accordingly it can carry a label, a weight, three special amounts and an
  array of contributions to the charges.
* A plan is one site's block of ordinary packets, with one additional exterior
  packet. In the count we sum over assignments of plans to sites. We ask
  that the distributed array of ordinary packets be sorted (thus summing
  effectively over multisets) and that the special and charge totals satisfy
  the constraints at their addresses.
* Additionally we require that each packet be **permitted**, according
  to the input bits (which will describe the soup). By the pair lifting
  identity this looks like:
   - The packet consists of the data listed above (the payload), and a script.
   - There is a list of requests depending on this packet and (if exterior)
     the actual site's input data. The requests ask that specific input bits
     be true. The packet is permitted if all its requests are honored.
   - For a given soup we will choose input bits such that the permitted
     packets are in bijection with the options in the simulation.
* Here we also show that all these checks on plans except the sorting amount
  to **one cargo check** on blocks of letters computed cheaply by the sites.
  To incorporate requests, use additive scores on input bits.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

set_option maxRecDepth 4000000 in
theorem width_le : JointPairs.width (dataCodec s) (testBudget s) (arityGate s) ≤ s.L := by
  change Nat.clog 2 (requests s) + _ ≤ _
  have h : Nat.clog 2 (requests s) ≤ s.B 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests_le s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1))))))
  exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (Nat.clog (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (Nat.clog (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (Nat.clog (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (Nat.clog (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1))) h (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1)))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 30000) (instOfNatNat (nat_lit 30000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 30000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 30000) (instOfNatNat (nat_lit 30000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 30000))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000)))))

variable {s}

def request (h : Option s.Header) (u : Packet s) (i : Fin (requests s)) : s.pid :=
  JointPairs.request (width_le s) (h, u.body) u.script i

def Allowed (x : s.Input) (h : Option s.Header) (u : Packet s) : Prop :=
  ∀ i, x (request h u i) = true

def Permitted (x : s.Input) (i : s.Pin) (v : Plans s) : Prop :=
  ∀ p a, Allowed x (tag (header x i p) a) (v p a)

structure Admissible (x : s.Input) (i : s.Pin) (v : Plans s) : Prop where
  permitted : Permitted x i v
  sorted : Monotone (queue v)
  box (b) : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat
  special (j) : ∑ p, ∑ a, ((v p a).body.special j).val ≤ 0

/-- Our universal signed count. -/
def score (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ v : {v // Admissible x i v}, weights v.val

/-! ## Casting admissibility (except sorting) as cargo -/

/-- Notes, specials, requests. -/
def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr (.inl j) => ⟨.inr (.inl j), u.body.special j⟩
  | .inr (.inr j) => ⟨.inr (.inr (request t u j)), oneAmt⟩

def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post (tag h a) (u a) j

section

variable (x : s.Input) (i : s.Pin) (v : Plans s)

def req (r : Reqs s) : s.pid :=
  request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2

def hits (q : s.pid) : Finset (Reqs s) :=
  Finset.univ.filter (fun r => q = req x i v r)

end

/-! ## Complexity -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_HostVerify
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

/-! ## Computing the score by a local check with state -/

abbrev queueNet := sorter (s.L + qh s) (Packet s)

abbrev State := Plan s × (queueNet s).Trace × Cargo.Cert s
abbrev stateCodec : Codec (State s) :=
  (planCodec s).prod (((queueNet s).traceCodec (packetCodec s)).prod (Cargo.certCodec s))

abbrev Star := Dir s → State s

abbrev Site := s.Header × Star s
abbrev siteCodec : Codec (Site s) :=
  s.headerCodec.prod (pi fun _ => stateCodec s)

variable {s}

abbrev States (s : Scale) := s.pid → State s

/-! ## Complexity of the local check -/

section
variable (s) (w : ℕ)

theorem queue_depth : (queueNet s).depth ≤ (s.L + qh s)^2 := sorter_depth ..

end

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

def pair (a b : State s) (j : Fin s.n) : Bool :=
  if hj : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_, hj⟩)
  else if hj : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_, hj⟩)
  else false

def pack (z : Star s) : s.Cables :=
  fun d => pair (z none) (z (some d))

def encode (a : Site s) : s.Invoc :=
  (a.1, pack a.2)

/-! ## Global cable compatibility -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_HostSimulate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulating a soup

It remains to show the score universal. Fix a small, simple soup to simulate.

* Define legal payloads, ordinary (blank or soup row) and exterior (according
  to the site header: identifier, input bit, pin). These have the charges
  of the corresponding soup contribution and also handle three special
  addresses: one checks the configuration size bound, two check that the
  exponent agrees with the pin.
* The local format of the soup lets us test payload legality. By pair lifting
  there is an input which will enforce legality via the packet permissions,
  including unique associated script. We take this input for our simulation.
* There is no circularity: legality is defined for **all** headers, including
  both values of the input bit. It will then work in particular at the bits
  of this very input.
* Thus the score on this input counts ordered arrays of legal ordinary packets,
  with exterior packets forced, subject to address thresholds. Check this
  counts exactly the multisets in the corresponding soup pin count on the
  same input.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable {s : Scale}

namespace Sim
variable {A : Soup s} (S : Sim A)

/-! ## Soup charges in notes -/

/-! ## Legal payloads -/

/-! ## Complexity -/

/-! ## Input and packet correspondence -/

structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok (t : Option s.Header) (u : Packet s) :
    Allowed input t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script

namespace Session

variable {S} (J : S.Session)

def ord (a : Option A.Row) : Packet s :=
  ⟨S.padded a, J.scripts (none, S.padded a)⟩

def ext (h : s.Header) : Packet s :=
  ⟨S.exterior h, J.scripts (some h, S.exterior h)⟩

def plans (i : s.Pin) (a : Tape A) : Plans s :=
  fun p => fun
    | none => J.ext (header J.input i p)
    | some j => J.ord (a (slot s _ (p, j)))

variable (i : s.Pin)

open Recut

/-! ## Checking the count -/

variable (a : Tape A)

def tally (j : Fin 3) : ℤ := ∑ p, ∑ k, ((J.plans i a p k).body.special j).val

def Pinned (m : Multiset A.Row) : Prop :=
  A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)

/-! ## Matching counts -/

abbrev Good := {a : Tape A // Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a)}

end Session
end Sim

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decoder trees

We work on boundary signals of bounded size. A decoder is realized
by a disk, using some list of the boundary inputs and computing a
table indexed by a summary label. Here we provide the leaf and fork
operations on decoders, and compress along cuts with sparse signed
span.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

variable {w s : ℕ}

namespace Node

def port (p : Port) : Dart Unit := ((),p)

end Node

/-! ## Cut compression -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SocketCharge
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Socket balance by soup charges

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

variable {K X : Type}

/-- Charges contributed by a row of sockets. -/
def socketCharge (sock : X → Port → Socket K) (x : X) : Socket K → ℤ :=
  ∑ p, pulse (sock x p)

theorem sum_socketCharge (sock : X → Port → Socket K) (m : Multiset X) :
    (m.map (socketCharge sock)).sum = ((sockets sock m).map pulse).sum := by
  simp only [socketCharge, sockets, Multiset.map_bind, Multiset.map_tab, Multiset.sum_bind,
    Multiset.sum_tab]
  rfl

theorem socketCharge_le_iff (sock : X → Port → Socket K) (m : Multiset X) :
    (∀ k, (m.map (socketCharge sock)).sum k ≤ 0) ↔ Bal sock m := by
  simp_rw [sum_socketCharge, sum_pulse, sub_nonpos, Int.ofNat_le]
  rw [Bal, inBal_count]
  exact ⟨fun h k => le_antisymm (by simpa using h k.swap) (h k), fun h k => (h k).ge⟩

/-! ## Sparsity across groups -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PhaseALoom
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.exposes_tab _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From map sums to a multiset format

We use an intermediate between the host evaluated by compressed slabs
and the phase-A sparse soup to which we'll reduce it. It keeps the
structure of the maps but is still evaluated entirely on multisets. It
will let us handle all of the mechanics around mesoscopic separators
and certifying them independently of the host.

* A loom specifies a sum over multisets of vertex labels which *can be*
  woven into a map passing radius-one checks. There are some additional
  additive constraints: in particular some of the vertices are marked
  to represent inputs and all inputs must be represented once.
* Regularity condition: each valid multiset can in fact be woven uniquely,
  all vertex labels distinct and a minor sparsity bound holds on the map.
* Then we can add partition certificates (labeling each vertex also with
  peer environment), and re-express in soup format. This file handles
  semantics, using essential uniqueness to preserve the sum exactly.
  We also deduce sparsity; complexity is handled separately.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

namespace Loom

variable {s : Scale} (L : Loom s) {V : Type}

abbrev Config (x : s.Input) := {m // L.Valid x m}

def term (m : Multiset L.R) : ℝ :=
  (2 : ℝ) ^ (m.map L.exp).sum * (m.map L.weight).prod

def val (x : s.Input) : ℝ := ∑ᶠ m : L.Config x, L.term m.val

def Regular : Prop :=
  ∀ x m, L.Valid x m →
    ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
      Multiset.tab f = m ∧ L.Neat G f

/-! ## The corresponding soup

This soup is parameterized by the specific separator scheme and
the encoding of vertex labels as bounded names. -/

structure CutParams where
  sep : MesoScheme s
  name : L.R ↪ Fin s.mesoNames

namespace CutParams

variable {L} (P : CutParams L)

abbrev Alphabet := P.sep.alphabet

abbrev Color := L.R × P.Alphabet

def good (e : Env P.Color) : Prop :=
  L.test (e.map Prod.fst) ∧
    P.sep.test (e.map fun a => (P.name a.1, a.2))

abbrev Row := {e : Env P.Color // P.good e}

def base (r : P.Row) : L.R := r.val.self.1

def key (r : P.Row) : Fin s.mesoNames :=
  P.sep.key r.val.self.2

def sock (r : P.Row) := r.val.sock

end CutParams
abbrev Receipt (s : Scale) := Bool × (s.pid × Bool)

/-- One charge in each direction to enforce equality. -/
def ticket (j : ℤ) (a : s.pid × Bool) : Receipt s → ℤ :=
  postAt (true,a) j + postAt (false,a) (-j)

def money (r : L.R) : Receipt s → ℤ :=
  ticket (if L.mark r then 1 else 0) (L.label r)

namespace CutParams

variable {L} (P : CutParams L)

abbrev soup : Soup s where
  Row := P.Row
  Coord := Receipt s ⊕ (L.D ⊕ Socket (Dart P.Color))
  Key := Fin s.mesoNames
  charge r := Sum.elim (L.money (P.base r)) (Sum.elim (L.charge (P.base r)) (socketCharge P.sock r))
  extCharge p b := Sum.elim (ticket (-1) (p,b)) 0
  threshold _ := false
  exp := L.exp ∘ P.base
  weight := L.weight ∘ P.base
  weight_bound _ := L.weight_bound _
  cap := s.loomCap
  key := P.key

end CutParams

/-! ## Charges -/

theorem sum_money (m : Multiset L.R) :
    (m.map L.money).sum = ((((m.filter fun r => L.mark r).map L.label).map (ticket 1)).sum) := by
  rw [Multiset.map_map, sum_filter_post]
  congr 2
  funext r
  simp only [money, Function.comp_apply]
  split
  · rfl
  · simp [ticket]

theorem sum_ticket (m : Multiset (s.pid × Bool)) (j : ℤ) (b : Bool) (a : s.pid × Bool) :
    (m.map (ticket j)).sum (b,a) = (m.count a : ℤ) * (if b then j else -j) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.count_cons,
      Nat.cast_add, add_mul]
    cases b <;> by_cases e : a = t <;> simp [ticket, postAt, e, add_comm]

theorem money_le_iff (x : s.Input) (m : Multiset L.R) :
    (∀ r, (m.map L.money).sum r + ∑ p, ticket (-1) (p,x p) r ≤ 0) ↔ L.Inputs x m := by
  have ext (r : Receipt s) :
      ∑ p, ticket (-1) (p,x p) r =
        ((Multiset.tab fun p => (p,x p)).map (ticket (-1))).sum r := by
    rw [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  simp only [sum_money, ext, Receipt, Prod.forall, sum_ticket, Inputs]
  constructor
  · intro h
    exact Multiset.ext.mpr fun a => by
      have h₁ := h true a.1 a.2
      have h₂ := h false a.1 a.2
      simp at h₁ h₂
      omega
  · rintro h (_|_) a <;> rw [h] <;> simp

namespace CutParams

variable {L} (P : CutParams L)

theorem soup_charges (m : Multiset P.Row) :
    P.soup.charges m =
      Sum.elim ((m.map P.base).map L.money).sum
        (Sum.elim ((m.map P.base).map L.charge).sum (m.map (socketCharge P.sock)).sum) := by
  rw [Soup.charges, Multiset.map_map, Multiset.map_map]
  induction m using Multiset.induction_on with
  | empty => funext c; rcases c with _ | _ | _ <;> rfl
  | cons r m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    funext c; rcases c with _ | _ | _ <;> rfl

theorem soup_exponent (m : Multiset P.Row) :
    P.soup.exponent m = ((m.map P.base).map L.exp).sum := by
  rw [Multiset.map_map]
  rfl

theorem soup_valid_iff (x : s.Input) (m : Multiset P.Row) :
    P.soup.Valid x m ↔ L.Checks x (m.map P.base) ∧ Bal P.sock m := by
  have c :
      (∀ a, P.soup.charges m a + ∑ p, P.soup.extCharge p (x p) a ≤
        (P.soup.threshold a).toNat) ↔
      L.Inputs x (m.map P.base) ∧
        (∀ d, ((m.map P.base).map L.charge).sum d ≤ 0) ∧ Bal P.sock m := by
    rw [P.soup_charges]
    simp only [soup, Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.toNat_false,
      Nat.cast_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero, money_le_iff,
      socketCharge_le_iff]
  constructor
  · rintro ⟨size, lo, hi, charge⟩
    rw [P.soup_exponent] at lo hi
    obtain ⟨i,u,b⟩ := c.mp charge
    exact ⟨⟨i, u, by rw [Multiset.card_map]; exact size, lo, hi⟩, b⟩
  · rintro ⟨⟨i,u,size,lo,hi⟩,b⟩
    rw [Multiset.card_map] at size
    rw [← P.soup_exponent] at lo hi
    exact ⟨size, lo, hi, c.mpr ⟨i,u,b⟩⟩

/-! ## Correspondence of configurations -/

def label (r : P.Row) : P.Alphabet := r.val.self.2

def Certified (G : Map V) (f : V → L.R) (c : V → P.Alphabet) : Prop :=
  ∀ v, P.sep.test (G.env (fun u => (P.name (f u), c u)) v)

variable {P} {r : V → P.Row} {G : Map V} {f : V → L.R}

theorem of_match (hg : G.Match (onPorts P.sock r))
    (hf : ∀ v, P.base (r v) = f v) :
    (∀ v, (r v).val = G.env (fun u => (f u, P.label (r u))) v) ∧
      L.Woven G f ∧ P.Certified G f (P.label ∘ r) := by
  have he (v : V) : (r v).val = G.env (fun u => (f u, P.label (r u))) v := by
    simpa only [← hf] using! (Map.match_env (e := fun u => (r u).val)).mp hg v
  have hb (v : V) : P.good (G.env (fun u => (f u, P.label (r u))) v) := by
    rw [← he]
    exact (r v).property
  exact ⟨he, fun v => (hb v).1, fun v => (hb v).2⟩

variable {x : s.Input}

theorem flatten_valid {m : Multiset P.Row} (h : P.soup.Valid x m) :
    L.Valid x (m.map P.base) := by
  obtain ⟨W,_,g,rfl⟩ := Multiset.exists_tab m
  obtain ⟨checks,bal⟩ := (P.soup_valid_iff ..).mp h
  obtain ⟨H,hH⟩ := bal_tab.mp bal
  exact ⟨checks, W, _, _, H, (Multiset.map_tab ..).symm, (of_match hH (fun _ => rfl)).2.1⟩

def flatten (P : CutParams L) (m : P.soup.Config x) : L.Config x :=
  ⟨m.val.map P.base, flatten_valid m.property⟩

end CutParams

/-! ## Sparsity -/

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PhaseASpeed
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local descriptions through mesoscopic certification

A fast loom with small vertex labels and a cheap local test gives a
locally describable soup. The only changes are the separator certificate,
the peer environment, and socket charges. This is a bit-level check of
the costs.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Codec

set_option exponentiation.threshold 6000

abbrev Scale.loomBudget (s : Scale) := s.B (10^20)

namespace Loom

variable {s : Scale}

local notation "w" => s.mesoWidth
local notation "k" => s.loomBudget

structure Fast (L : Loom s) (row : Codec L.R) : Prop where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast w k
  test : Test w row.env.src k L.test
  mark : Bit w row.src k L.mark
  label : (Soup.inputCodec s).Easy w row.src k L.label
  weight : Digits w row.src k L.weight
  exp : Digits w row.src k L.exp
  exp_small (r) : (L.exp r).natAbs ≤ 2^k
  charge (d) : Digits w row.src k (fun r => L.charge r d)
  charge_small (r d) : (L.charge r d).natAbs ≤ 2^k

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_BlockSpec
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The wire obstruction needed as input to robust pricing

`BlockObstruction` is the upstream interface. It disallows
asymptotic price savings for wires at unbounded precision, in
the block form convenient here.

Crucially, at each fixed precision and entropy we may choose
a fixed parallelism set `H` and a fixed finite approximation
alphabet of tensors; we must then have expansions for arbitrarily
many blocks using these *same* tensors.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor

/-- A saving of `δ` per copy, at precision `p` bits and entropy
budget `η` bits, for modular approximation of wires `W`.

A block consists of `H` copies of the wires. `z` is the alphabet
of tensors on this block format, with prices `price`. For each
number `k` of blocks, the approximation is a sum over some words
of length `k`. Each such word must *individually* achieve the
prescribed saving in total explicit price.

Both precision and entropy are per copy (not per block).
-/
structure BlockDiscount (W : Wires Plane) (δ : ℝ) (p : ℕ) (η : ℝ) where
  H : Type
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  I : Type
  [finI : Fintype I]
  [nonemptyI : Nonempty I]
  card_le : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H)
  z : I → (H → W.Index) → ℂ
  price : I → ℝ
  tp : ∀ i, TP (Layout.pi fun _ : H => W.layout) (z i) (price i)
  expansion : ∀ k : ℕ, ∃ J : Finset (Fin k → I),
    (∀ f ∈ J, ∑ i, price (f i) ≤ (W.cost - δ) * k * Fintype.card H) ∧
    ∀ x : Fin k → H → W.Index, ∃ d : ℤ,
      ‖(∏ i, ∏ h, W.tensor ℂ (x i h)) -
        (∑ f ∈ J, ∏ i, z (f i) (x i)) -
        (2 : ℂ) ^ (p * k * Fintype.card H) * d‖ ≤
      ((2 : ℝ) ^ (p * k * Fintype.card H))⁻¹

attribute [instance] BlockDiscount.finH BlockDiscount.nonemptyH
  BlockDiscount.finI BlockDiscount.nonemptyI

/-- For fixed wires and positive saving, block discounts cannot exist
at all precisions and arbitrarily small entropies. -/
class BlockObstruction : Prop where
  forbid (W : Wires Plane) (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∀ p η, 0 < η → Nonempty (BlockDiscount W δ p η)

end OAI.NumberTheory.Transcendence.Tensor
end
end


