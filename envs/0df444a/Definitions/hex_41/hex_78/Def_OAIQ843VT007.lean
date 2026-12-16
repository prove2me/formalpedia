-- Prove2me | Definitions.hex_41.hex_78.Def_OAIQ843VT007
-- name    : OAIQ843VT007
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-15T23:52:45.05922+00:00
-- url     : https://prove2.me/theorems/41783529-be45-52de-85d3-f23bfff6ff6d
-- title:
--   Definitions bundle OAIQ843VT007 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.truncated_height_inequality`, `OAI.NumberTheory.Vojta.height_bound_on_open` and `OAI.NumberTheory.Vojta.strong_bombieri_lang`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 981 declarations of OpenAI's Lean: 355 definitions, 80 inductive types or structures, 52 instances and 494 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.AGL.mapUpper`, `OAI.NumberTheory.Transcendence.AGL.upper`, `OAI.NumberTheory.Transcendence.Analytic.HolRing.Test`, `OAI.NumberTheory.Transcendence.Arith.Gauge.IsGauge`, `OAI.NumberTheory.Transcendence.Arith.Gauge.IsSeminorm`, `OAI.NumberTheory.Transcendence.Arith.Gauge.Laws`, `OAI.NumberTheory.Transcendence.Arith.Gauge.frameCost`, `OAI.NumberTheory.Transcendence.Arith.Gauge.logDet`, `OAI.NumberTheory.Transcendence.Deep.MainPD.pd`, `OAI.NumberTheory.Transcendence.Diff.OmegaBC`, `OAI.NumberTheory.Transcendence.Diff.wedge`, `OAI.NumberTheory.Transcendence.Fields.kaehlerBasis`, `OAI.NumberTheory.Transcendence.IsBC.basis`, `OAI.NumberTheory.Transcendence.IsBC.extend`, `OAI.NumberTheory.Transcendence.LogFam.forgetOver`, `OAI.NumberTheory.Transcendence.ModSh.Hom.stalkAddHom`, `OAI.NumberTheory.Transcendence.ModSh.HomRegAt`, `OAI.NumberTheory.Transcendence.ModSh.IsPullOn`, `OAI.NumberTheory.Transcendence.MvPolynomialNorm.instNormedCommRingMvPolynomial_solutions`, `OAI.NumberTheory.Transcendence.PLRing.Hom.IsCoord`, `OAI.NumberTheory.Transcendence.PLRing.Hom.IsCoord.basis`, `OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick`, `OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.shift`, `OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.twist`, `OAI.NumberTheory.Transcendence.PLRing.Hom.LiftsAgainst`, `OAI.NumberTheory.Transcendence.PLRing.Hom.dTerm`, `OAI.NumberTheory.Transcendence.PLRing.Hom.term`, `OAI.NumberTheory.Transcendence.PLRing.Term`, `OAI.NumberTheory.Transcendence.PLRing.logTerms`, `OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing.GoodAt`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.Bid`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.Hit`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.IsScore`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.Keys`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sector`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.mask`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.piece`, `OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate` and 395 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_AGL_Tile`, `Transcendence_Arith_Adelic_Basic`, `Transcendence_Arith_AlgHeight_Basic`, `Transcendence_Arith_Gauge_Defs`, `Transcendence_Arith_Place_Defs`, `Transcendence_Deep_CDGA_Exterior`, `Transcendence_Deep_CDGA_Graded`, `Transcendence_Deep_CDGA_Ideal`, `Transcendence_Deep_Comonad_Algebra`, `Transcendence_Deep_Frob_Free`, `Transcendence_Deep_Frob_Lift`, `Transcendence_Deep_Frob_LiftChart`, `Transcendence_Deep_Frob_LiftSquare`, `Transcendence_Deep_Frob_MainPD`, `Transcendence_Deep_Frob_Units`, `Transcendence_Deep_Lisse_Near`, `Transcendence_Fields_Kaehler`, `Transcendence_Geo_An_Free`, `Transcendence_Geo_Analytic_Models`, `Transcendence_Geo_Analytic_PlotCat`, `Transcendence_Geo_Analytic_Plots`, `Transcendence_Geo_Cx_Basic`, `Transcendence_Geo_Limit_Base`, `Transcendence_Geo_Limit_BasicFacts`, `Transcendence_Geo_Limit_Defs`, `Transcendence_Geo_Limit_Examples`, `Transcendence_Geo_Limit_Formal`, `Transcendence_Geo_Limit_Rings`, `Transcendence_Geo_Log_Assoc`, `Transcendence_Geo_Log_Diff`, `Transcendence_Geo_Log_Forms`, `Transcendence_Geo_Log_OmegaBC`, `Transcendence_Geo_Log_Prelog`, `Transcendence_Geo_Log_Wedge`, `Transcendence_Geo_ModSh_Defs`, `Transcendence_Geo_ModSh_Map`, `Transcendence_Geo_ModSh_Sections`, `Transcendence_Geo_ModSh_Top`, `Transcendence_Geo_ModSh_TopMap`, `Transcendence_Geo_Proj_Extension`, `Transcendence_Geo_QC_AffineModel`, `Transcendence_Geo_QC_BaseChange`, `Transcendence_Geo_QC_BaseChangeExact`, `Transcendence_Geo_QC_Defs`, `Transcendence_Geo_QC_Finite`, `Transcendence_Geo_Resolution_Axis`, `Transcendence_Geo_Resolution_Border`, `Transcendence_Geo_Resolution_Bound`, `Transcendence_Geo_Resolution_Coefficient`, `Transcendence_Geo_Resolution_Companion`, `Transcendence_Geo_Resolution_Contact`, `Transcendence_Geo_Resolution_Derivative`, `Transcendence_Geo_Resolution_Filtration`, `Transcendence_Geo_Resolution_Geom`, `Transcendence_Geo_Resolution_Lift`, `Transcendence_Geo_Resolution_Modulo`, `Transcendence_Geo_Resolution_Move`, `Transcendence_Geo_Resolution_Place`, `Transcendence_Geo_Resolution_Probe`, `Transcendence_Geo_Resolution_Problem`, `Transcendence_Geo_Resolution_Start`, `Transcendence_Geo_Resolution_Strip`, `Transcendence_Geo_Resolution_Wall`, `Transcendence_Geo_TopSite_Basic`, `Transcendence_Geo_TopSite_Local`, `Transcendence_Geo_TopSite_Reg`, `Transcendence_Geo_Wedge_Basic`, `Transcendence_Geo_Wedge_Basis`, `Transcendence_MatrixApprox_PiKronecker`, `Transcendence_MumfordTate_Refine_Sign`, `Transcendence_PeriodRelations_Nagata_Denominators`, `Transcendence_PeriodRelations_Nagata_Gluing`, `Transcendence_PeriodRelations_Nagata_Graph`, `Transcendence_PeriodRelations_Nagata_Ideal`, `Transcendence_PeriodRelations_Nagata_Modification`, `Transcendence_PeriodRelations_Score_Basic`, `Transcendence_PeriodRelations_Score_Sectors`, `Transcendence_Schanuel_Cube_Displacement`, `Transcendence_Schanuel_Cube_Grid`, `Transcendence_Schanuel_Cube_Scaffold`, `Transcendence_Schanuel_TensorHeight_Obstruction`, `Transcendence_Schanuel_TensorHeight_Powers`, `Transcendence_Schanuel_TensorHeight_Signs`, `Transcendence_Schanuel_TensorPrice_Duality`, `Transcendence_Schanuel_TensorPrice_Labels`, `Transcendence_Schanuel_TensorPrice_Square`, `Transcendence_Schanuel_TensorPrice_Tensor`, `Transcendence_Schanuel_ThermalPrice_Defs`, `Transcendence_Schanuel_ThermalPrice_Height`, `Transcendence_Schanuel_ThermalPrice_Move`, `Transcendence_Shared_FieldDerivation`, `Transcendence_Shared_MvPolynomial_Norm`, `Transcendence_Shared_PolyAction_Coords`, `Transcendence_Shared_PolyAction_Defs`, `Transcendence_Shared_SpectralBooks_Energy`, `Transcendence_Shared_SpectralBooks_Extraction`, `Transcendence_Shared_SpectralBooks_Fermion`, `Transcendence_Shared_SpectralBooks_Wick`, `Transcendence_Tensor_Diagonal_DSLLogic`, `Transcendence_Tensor_Diagonal_DiskBasic`, `Transcendence_Tensor_Diagonal_DiskCable`, `Transcendence_Tensor_Diagonal_DiskWindow`, `Transcendence_Tensor_Diagonal_Final`, `Transcendence_Tensor_Diagonal_GrammarExpand`, `Transcendence_Tensor_Diagonal_GrammarKnit`, `Transcendence_Tensor_Diagonal_GrammarProject`, `Transcendence_Tensor_Diagonal_GrammarReplace`, `Transcendence_Tensor_Diagonal_GrammarReset`, `Transcendence_Tensor_Diagonal_GrammarSocket`, `Transcendence_Tensor_Diagonal_GrammarSpec`, `Transcendence_Tensor_Diagonal_GrammarStep`, `Transcendence_Tensor_Diagonal_GrammarZipper`, `Transcendence_Tensor_Diagonal_HostCargo`, `Transcendence_Tensor_Diagonal_HostNetwork`, `Transcendence_Tensor_Diagonal_HostSimulate`, `Transcendence_Tensor_Diagonal_HostVerify`, `Transcendence_Tensor_Diagonal_PhaseABus`, `Transcendence_Tensor_Diagonal_PhaseALoom`, `Transcendence_Tensor_Diagonal_PhaseALoomHost`, `Transcendence_Tensor_Diagonal_PhaseAWeave`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Layout_Restrictions`, `Transcendence_Tensor_Robust_BlockSpec`, `Transcendence_Tensor_WireGeometry_LogPrice`.
--
--   **Imports.** It imports the bundles `OAIQ843VT000`, `OAIQ843VT001`, `OAIQ843VT002` and `OAIQ843VT003` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ843VT011`, `OAIQ843VT012` and `OAIQ843VT013`; the statements `OAI_NumberTheory_ExtendedRiemannHypothesis_Price_Height_heightObstruction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.heightObstruction_s843`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Bus_Small_fast`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.fast_s843`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_CompressionImpliesPhaseA_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep_s843`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Host_Cargo_test`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test_s843`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_assemblyStep` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep_s843`; the proofs of `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Bus_Small_fast`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.fast_s843`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Fast_slab`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_posting` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.posting_s843`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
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
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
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
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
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
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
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
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.MinMax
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
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.UnitInterval
import Definitions.hex_76.hex_0e.Def_OAIQ843VT000
import Definitions.hex_2b.hex_e5.Def_OAIQ843VT001
import Definitions.hex_87.hex_0e.Def_OAIQ843VT002
import Definitions.hex_34.hex_d2.Def_OAIQ843VT003

section
-- module Solutions.OAIQ843VT.Transcendence_AGL_Tile
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tiles for affine unitriangular actions

In `AGL ι (ZMod V)`, given a block order on `ι` and widths `w i ∣ V`, tile by
the integral upper affine box of widths `w i` (in row `i`). Namely we give
an integral affine coordinate `tile` in the box, which intertwines left
multiplication whenever the product remains in the box.

Construction: within each coset, factor a modular upper affine element as
`P = tile * Z⁻¹`, `Z` upper affine with slots in row `i` divisible by `w i`.
The factorization is unique by triangularity (solve `P*Z=tile` one column
at a time, bottom-up). Existence follows by counting.

* `OAI.NumberTheory.Transcendence.AGL.Tiling.tile_mul`: local equivariance in the tile.
* `.step`: equivariance on interior and preservation of (shallower) interior.
* `.rare_not_interior`: most points are interior if the margins are small
  relative to the widths.
* `.turnkey`, `.exists_adequate`: widths and margins giving both the rarity
  and the equivariance for given walk parameters.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix

open Function

namespace AGL
open Matrix

variable {ι α R S : Type*}

variable [Fintype ι] [DecidableEq ι] [Preorder α] [CommRing R] [CommRing S]

variable {b : ι → α}

/-- Affine matrices with upper unitriangular linear part. -/
def upper (b : ι → α) (R : Type*) [CommRing R] : Subgroup (AGL ι R) where
  carrier := {g | BlockUnitriangular g.lin.val b}
  one_mem' := blockUnitriangular_one
  mul_mem' := BlockUnitriangular.mul
  inv_mem' := fun {g} hg => BlockUnitriangular.left_inverse hg g.lin.inv_mul

theorem mem_upper {g : AGL ι R} : g ∈ upper b R ↔ BlockUnitriangular g.lin.val b := Iff.rfl

theorem map_mem_upper {g : AGL ι R} (f : R →+* S) (hg : g ∈ upper b R) :
    map f g ∈ upper b S := (mem_upper.mp hg).map f

def mapUpper (b : ι → α) (f : R →+* S) : upper b R →* upper b S :=
  ((map f).comp (upper b R).subtype).codRestrict _ fun g => map_mem_upper f g.2

@[simp] theorem coe_mapUpper (f : R →+* S) (g : upper b R) :
    (mapUpper b f g : AGL ι S) = map f g := rfl

end AGL

/-! ## Counting boundary slots -/

/-! ## Bounds including the inverse -/

open Matrix

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

lemma light_of_supported (p : Option Nat.Primes) (c : ℝ) (hb : ∀ v, |f v| ≤ c)
    (h : ∀ v, v.base ≠ p → f v = 0) : light f := by
  refine ⟨(fun q ↦ if q = p then c else 0), ?_, ?_⟩
  · exact (hasSum_single p (fun q hq ↦ ite_eq_right hq)).summable
  · intro v
    beta_reduce
    split
    · exact hb v
    · rename_i hv
      rw [h v hv, abs_zero]

lemma light_arch (c : ℝ) : light (fun v : Emb K ↦ v.arch c) := by
  refine light_of_supported none |c| ?_ (fun _ h ↦ ite_eq_right h)
  intro v
  unfold arch
  split
  · exact le_rfl
  · simp

end

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

variable {f g : Emb K → ℝ}

@[simp] lemma mean_arch (c : ℝ) : mean K (fun v ↦ v.arch c) = c := by
  rw [mean_eq_of_supported (f := fun v : Emb K ↦ v.arch c) none (fun _ h ↦ ite_eq_right h)]
  exact localMean_const c

/-! Linearity lemmas in lambda style -/

lemma mean_add (f g : Emb K → ℝ) :
    mean K (fun v ↦ f v + g v) = mean K f + mean K g := map_add _ f g

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

variable {K}
variable {L : Type*} [Field L] [NumberField L]

variable {p : ℕ}

namespace Place

variable (v : Place K)

lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos

lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity

end Place

namespace Place

variable (v : Place K)

instance instCharZeroCompletion : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_AlgHeight_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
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

lemma projectiveHeight_joint [NumberField (jointField x)] (hx : (Set.range x).Finite) :
    projectiveHeight x =
      Height.logHeight (jointRep x) / Module.finrank ℚ (jointField x) := by
  have h : NumberField (IntermediateField.adjoin ℚ (Set.range x)) := ‹NumberField (jointField x)›
  simp only [projectiveHeight, dite_eq_left (And.intro hx h)]
  rfl

lemma projectiveHeight_junk (hx : ¬ ((Set.range x).Finite ∧ 0 < jointDegree x)) :
    projectiveHeight x = 0 := by
  rw [jointDegree_pos_iff] at hx
  unfold jointField at hx
  simp only [projectiveHeight, dite_eq_right hx]

end

/-! ## Mean logs -/

/-! ## Local bounds and denominators -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Gauge_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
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

export System (abv IsArch mean)

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The mean is positive and linear (on light functions). Product formula.
Only needed in proofs, not definitions; in particular local results do not
require this class. -/
class Laws (P : Type*) {K : outParam (Type*)} [outParam (Field K)] [outParam (System P K)] : Prop where
  light_arch (c : ℝ) : Light fun v : P => arch v c
  light_log (x : K) : Light fun v : P => log (abv v x)
  light_of_le {f g : P → ℝ} (hg : Light g)
    (h : ∀ v, |f v| ≤ |g v|) : Light f
  light_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    Light fun v => f v + g v
  light_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    Light fun v => c * f v
  mean_arch (c : ℝ) : mean (fun v : P => arch v c) = c
  product_formula (x : K) : mean (fun v : P => log (abv v x)) = 0
  mean_mono {f g : P → ℝ} (hf : Light f) (hg : Light g)
    (h : ∀ v, f v ≤ g v) : mean f ≤ mean g
  mean_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    mean (fun v => f v + g v) = mean f + mean g
  mean_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    mean (fun v => c * f v) = c * mean f

/-! ## Gauges -/

/-- Unbundled seminorm, at a place. The norms and absolute values are
written as functions; there is no change to any global instances on `V`
or the field when varying the place `v`. -/
structure IsSeminorm (v : P) (g : V → ℝ) : Prop where
  nonneg (x) : 0 ≤ g x
  add_le (x y) : g (x + y) ≤ g x + g y
  smul (a : K) (x) : g (a • x) = abv v a * g x
  nonarch : ¬ IsArch v → IsNonarchimedean g

/-- Local gauge: a seminorm for which all linear forms are bounded.
In particular a norm; plain nondegeneracy would not suffice (over an
incomplete base field). -/
structure IsGauge (v : P) (g : V → ℝ) : Prop extends IsSeminorm v g where
  bound (f : V →ₗ[K] K) : ∃ C : ℝ, ∀ x, abv v (f x) ≤ C * g x

variable {ι : Type*}

/-- Local determinant cost with respect to basis `b`, evaluated on
a candidate frame `a`. -/
def frameCost [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b a : Basis ι K V) : ℝ :=
  (∑ i, log (g (a i))) - log (abv v (b.det a))

/-- Local determinant cost with respect to basis `b`. -/
def logDet [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b : Basis ι K V) : ℝ :=
  ⨅ a, frameCost v g b a

/-! ## Constructions -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_CDGA_Exterior
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instSetLikeCarrier _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.EpsRaw.instRing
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

variable {R M}

variable (R M)

variable {R M} {i : ℤ}

instance instIsScalarTowerDeg0Carrier : IsScalarTower R (Exterior R M).deg0 (Exterior R M) :=
  .of_algebraMap_eq' rfl

instance instIsScalarTowerDeg0Piece : IsScalarTower R (Exterior R M).deg0 ((Exterior R M).Piece i) where
  smul_assoc r c x := Piece.ext (smul_assoc r c x.val)

variable (R M)

/-! ## Universal property -/

variable {R M} {A : GA}

/-! ## Functoriality -/

variable {S N T P : Type*}
  [CommRing S] [AddCommGroup N] [Module S N] {f : R →+* S}
  [CommRing T] [AddCommGroup P] [Module T P] {f' : S →+* T}

/-! ## Directness of the grading -/

open DirectSum in
lemma isInternal : DirectSum.IsInternal (Exterior R M).deg := by
  let B (n : ℕ) := ⋀[R]^n M
  let D (i : ℤ) : Type _ := (Exterior R M).deg i
  let k := toAddMonoid (β := fun n => B n) (fun n => of D n)
  let e : Exterior R M →+ DirectSum ℤ D := k.comp (decomposeAddEquiv B).toAddMonoidHom
  have H (i : ℤ) (x : Exterior R M) (hx : x ∈ (Exterior R M).deg i) :
      e x = of D i ⟨x, hx⟩ := by
    cases i with
    | ofNat n =>
      show k (decompose B x) = _
      rw [decompose_of_mem (M := ExteriorAlgebra R M) B (i := n) hx]
      exact toAddMonoid_of _ _ _
    | negSucc n =>
      obtain rfl : x = 0 := hx
      show e 0 = of D _ 0
      rw [map_zero, map_zero]
  let f := DirectSum.coeAddMonoidHom (Exterior R M).deg
  have L (x) : f (e x) = x := by
    induction x using add_induction with
    | mem i x hx =>
      rw [H i x hx]
      exact DirectSum.coeAddMonoidHom_of _ _ _
    | add _ _ ih ih' => rw [map_add, map_add, ih, ih']
  have K (y) : e (f y) = y := by
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of i x =>
      unfold f
      rw [DirectSum.coeAddMonoidHom_of]
      exact H i x.val x.property
    | add _ _ ih ih' => rw [map_add, map_add, ih, ih']
  exact ⟨Function.LeftInverse.injective K, Function.RightInverse.surjective L⟩

/-! ## Surjectivity and isomorphisms -/

end Exterior
end OAI.NumberTheory.Transcendence.GA
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_CDGA_Ideal
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.EpsRaw.instRing _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraCarrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier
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

namespace DGIdeal

instance instPartialOrder : PartialOrder A.DGIdeal := .ofSetLike _ _

instance instAddSubgroupClassCarrier : AddSubgroupClass A.DGIdeal A where
  zero_mem I := I.zero_mem'
  add_mem {I} := I.add_mem'
  neg_mem {I} := I.neg_mem'

/-! ## Lattice -/

instance instMax : Max A.DGIdeal where
  max I J := ofStable (I.toAddSubgroup ⊔ J.toAddSubgroup) (fun _ h =>
    sup_le ((h I).trans (AddSubgroup.comap_mono le_sup_left))
           ((h J).trans (AddSubgroup.comap_mono le_sup_right)))

instance instSupSet : SupSet A.DGIdeal where
  sSup S := ofStable (⨆ I ∈ S, I.toAddSubgroup) (fun _ h =>
    iSup₂_le fun I hI => (h I).trans
      (AddSubgroup.comap_mono (le_iSup₂ (f := fun I (_ : I ∈ S) => I.toAddSubgroup) I hI)))

instance instCompleteLattice : CompleteLattice A.DGIdeal :=
  inj.completeLattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) rfl rfl

/-! ## Preimage and kernel -/

end DGIdeal
end

/-! ## Quotient -/
end OAI.NumberTheory.Transcendence.CDGA
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_CDGA_Graded
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.EpsRaw.instRing _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraCarrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instModulePiece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instSMulPiece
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

section
namespace Graded

variable (h : A.Graded)

lemma proj_mul_left {x : A} (hx : x ∈ A.deg i) (j : ℤ) (y : A) :
    h.proj (i+j) (x*y) = x * h.proj j y := by
  let := h.gradedRing
  rw [h.proj_apply, h.proj_apply]
  exact DirectSum.coe_decompose_mul_add_of_left_mem A.deg hx

lemma proj_smul (r : A.deg0) (i : ℤ) (x : A) :
    h.proj i (r • x) = r • h.proj i x := by
  simpa only [zero_add, A.deg0_smul] using h.proj_mul_left r.property i x

end Graded

/-! ## Detecting a grading and testing it downstairs -/

/-! ## Stupid filtration -/

end
end GA

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Comonad_Algebra
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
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

instance instNonUnitalNonAssocRing [∀ q, NonUnitalNonAssocRing (A q)] : NonUnitalNonAssocRing (G A p) where

/-! ## Maps -/

/-! ## Additive sheaves -/

end OAI.NumberTheory.Transcendence.Site.G
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_Prelog
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga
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

namespace Prelog

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

def unitsMap (f : A →+* B) : Hom (units A) (units B) f :=
  ⟨Units.map f, fun _ => rfl⟩

end Prelog

namespace PLRing.Hom

variable {P : PLRing} {Q : PLRing} {R : PLRing}

lemma comp_assoc {S : PLRing} (τ : R.Hom S) (ψ : Q.Hom R) (φ : P.Hom Q) :
    (τ.comp ψ).comp φ = τ.comp (ψ.comp φ) := rfl

end PLRing.Hom

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_Assoc
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.over_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem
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

lemma assoc_eq (m n : P.M) (u v : Aˣ) :
    P.toAssoc.map m * P.assoc_isLog.unit u = P.toAssoc.map n * P.assoc_isLog.unit v ↔
    ∃ x y, IsUnit (P.α x) ∧ IsUnit (P.α y) ∧ m*x = n*y ∧
      (u : A) * P.α y = (v : A) * P.α x := by
  rw [pair, pair]
  exact Con.eq _

section

instance instIsCancelMulMAssoc [IsCancelMul P.M] : IsCancelMul P.assoc.M := by
  suffices hc : ∀ x y z : P.assoc.M, x*z = y*z → x = y by
    exact {
      mul_right_cancel := by intro _ _ _ e; exact hc _ _ _ e
      mul_left_cancel := by intro z x y e; exact hc x y z ((mul_comm ..).trans (e.trans (mul_comm ..)))
    }
  intro x y z e
  obtain ⟨m,u,rfl⟩ := P.assoc_surj x
  obtain ⟨n,v,rfl⟩ := P.assoc_surj y
  obtain ⟨a,w,rfl⟩ := P.assoc_surj z
  rw [← mul_assoc, ← mul_assoc _ (P.toAssoc.map a)] at e
  replace e := ((Group.isUnit w).map P.assoc_isLog.unit).mul_left_inj.mp e
  rw [mul_right_comm, mul_right_comm _ (P.assoc_isLog.unit v), ← map_mul, ← map_mul] at e
  obtain ⟨x,y,h,k,s,t⟩ := (P.assoc_eq ..).mp e
  rw [mul_right_comm, mul_right_comm n, mul_left_inj] at s
  exact (P.assoc_eq ..).mpr ⟨x,y,h,k,s,t⟩

variable {P} {Q : Prelog B} {f : A →+* B}

lemma IsLog.bijective_toAssoc (h : P.IsLog) : Bijective P.toAssoc.map := by
  let φ := (Hom.id P).liftAssoc h
  have a : LeftInverse φ.map P.toAssoc.map := (Hom.id P).liftAssoc_toAssoc _
  have b : P.toAssoc.comp φ = Hom.id P.assoc :=
    Hom.assoc_ext P.assoc_isLog (by simp [φ])
  have c : RightInverse φ.map P.toAssoc.map := fun x =>
    congrArg (fun ψ => Hom.map ψ x) b
  exact ⟨a.injective, c.surjective⟩

/-! ## Strict maps -/

namespace Hom

variable {C : Type*} [CommRing C] {R : Prelog C} {g : B →+* C}

namespace IsStrict

variable {φ : P.Hom Q f}

lemma of_comp {ψ : Q.Hom R g} (k : (ψ.comp φ).IsStrict) (h : φ.IsStrict) :
    ψ.IsStrict := by
  let τ := (Q.push g).toAssoc.comp (Q.pushHom g)
  let u := k.desc (assoc_isLog _) (RingHom.id C) (τ.comp φ)
  refine criterion u ?_ ?_
  · have v : u.comp ψ = τ :=
      h.ext (assoc_isLog _) (k.desc_apply _ _ _)
    intro m
    exact congrArg (fun y => Hom.map y m) v
  · intro r s e
    exact k.ext (assoc_isLog _) (fun _ => e _)

lemma iff_lift_bijective (hq : Q.IsLog) :
    φ.IsStrict ↔ Bijective (φ.push.liftAssoc hq).map := by
  have e : φ.push.assoc = Q.toAssoc.comp (φ.push.liftAssoc hq) :=
    assoc_ext (assoc_isLog _) (by simp)
  rw [IsStrict, e]
  exact hq.bijective_toAssoc.of_comp_iff' _

end IsStrict

end Hom

namespace Hom

lemma IsStrict.of_trivial (φ : P.Hom Q f)
    (hp : ∀ x, IsUnit (f (P.α x))) (hq : ∀ y, IsUnit (Q.α y)) : φ.IsStrict := by
  refine ⟨?_,?_⟩
  · intro x y e
    apply (assoc_isLog _).inj
    · obtain ⟨m,u,rfl⟩ := (P.push f).assoc_surj x
      rw [map_mul, α_toAssoc, IsLog.α_unit]
      exact (hp m).mul u.isUnit
    · simpa using congrArg Q.assoc.α e
  · intro y
    have hy : IsUnit (Q.assoc.α y) := by
      obtain ⟨n,v,rfl⟩ := Q.assoc_surj y
      rw [map_mul, α_toAssoc, IsLog.α_unit]
      exact (hq n).mul v.isUnit
    exact ⟨(assoc_isLog _).unit hy.unit, (Q.assoc_isLog.inj hy (by simp)).symm⟩

lemma IsStrict.eq (φ : P.Hom Q f) (hq : Q.IsLog) (h : φ.IsStrict)
    (m n : P.M) (u v : Bˣ) :
    φ.map m * hq.unit u = φ.map n * hq.unit v ↔
    ∃ x y, IsUnit (f (P.α x)) ∧ IsUnit (f (P.α y)) ∧ m*x = n*y ∧
      (u : B) * f (P.α y) = (v : B) * f (P.α x) := by
  have t := (P.push f).assoc_eq m n u v
  rw [← ((IsStrict.iff_lift_bijective hq).mp h).1.eq_iff] at t
  rw [map_mul, map_mul, liftAssoc_toAssoc, liftAssoc_toAssoc, map_unit _ _ hq,
    map_unit _ _ hq] at t
  exact t

/-- Strict local map between logs realizes contraction of the source
along the map on units. Explicit equality criterion. -/
lemma IsStrict.eq_local {φ : P.Hom Q f} (h : φ.IsStrict)
    (hp : P.IsLog) (hq : Q.IsLog) (loc : ∀ a, IsUnit (f a) → IsUnit a)
    (m n : P.M) (u v : Bˣ) :
    φ.map m * hq.unit u = φ.map n * hq.unit v ↔
    ∃ a : Aˣ, m = n * hp.unit a ∧ v = u * Units.map f a := by
  constructor
  · intro e
    obtain ⟨x,y,hx,hy,t,s⟩ := (h.eq _ hq ..).mp e
    let a := (loc _ hx).unit
    let b := (loc _ hy).unit
    have ax : hp.unit a = x := hp.unit_of ..
    have by' : hp.unit b = y := hp.unit_of ..
    refine ⟨b/a,?_,?_⟩
    · apply ((Group.isUnit a).map hp.unit).mul_left_inj.mp
      rw [mul_assoc n, ← map_mul, div_mul_cancel, ax, by']
      exact t
    · rw [map_div, ← mul_div_assoc]
      apply mul_right_cancel (b := Units.map f a)
      rw [div_mul_cancel]
      exact Units.ext s.symm
  · rintro ⟨a,rfl,rfl⟩
    rw [map_mul, map_unit _ _ hq, map_mul, mul_assoc,
      mul_comm (hq.unit u)]

end Hom

lemma unitsMap_strict (f : A →+* B) : (unitsMap f).IsStrict :=
  .of_trivial _ (fun x => x.isUnit.map f) (fun y => y.isUnit)

end

end OAI.NumberTheory.Transcendence.Prelog
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Frob_Free
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.over_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Charts by free monoids

For a pre-log structure, we say given log elements form a free chart
if they present the logification (the map from the free pre-log monoid is strict).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Prelog

open Multiplicative

universe u v

variable {ι : Type v}

namespace FreeM

variable {M : Type*} [CommMonoid M]

lemma lift_fintype [Fintype ι] (x : ι → M) (k : FreeM ι) :
    lift x k = ∏ i, x i ^ k.toAdd i :=
  Finsupp.prod_pow _ _

lemma hom_ext {f g : FreeM ι →* M} (h : ∀ i, f (gen i) = g (gen i)) : f = g := by
  refine MonoidHom.ext fun k => ?_
  induction k using induction with
  | one => simp
  | gen i => exact h i
  | mul a b ha hb => simp [ha, hb]

end FreeM

variable {A : Type u} {B : Type*} [CommRing A] [CommRing B]

/-- Pre-log structure on the free commutative monoid. -/
abbrev free (z : ι → A) : Prelog A where
  M := FreeM ι
  α := FreeM.lift z

@[simp]
lemma free_α_gen (z : ι → A) (i : ι) : (free z).α (FreeM.gen i) = z i :=
  FreeM.lift_gen z i

variable {P : Prelog A} {Q : Prelog B}
variable {z : ι → A} {f : A →+* B}
def freeHom (x : ι → Q.M) (hx : ∀ i, Q.α (x i) = f (z i)) :
    (free z).Hom Q f where
  map := FreeM.lift x
  comm k := by
    induction k using FreeM.induction with
    | one => simp
    | gen i => simp [hx]
    | mul a b ha hb => simp [ha, hb]

@[simp]
lemma freeHom_gen (x : ι → Q.M) (hx : ∀ i, Q.α (x i) = f (z i)) (i : ι) :
    (freeHom x hx).map (FreeM.gen i) = x i :=
  FreeM.lift_gen _ _

/-- The chart determined by these log elements. -/
def freeChart (x : ι → P.M) : (free (P.α ∘ x)).Hom P (RingHom.id A) :=
  freeHom x (fun _ => rfl)

@[simp]
lemma freeChart_gen (x : ι → P.M) (i : ι) :
    (freeChart x).map (FreeM.gen i) = x i :=
  FreeM.lift_gen _ _

/-- The given log elements generate after logification, with no extra relations. -/
def IsFreeChart (P : Prelog A) (x : ι → P.M) : Prop := (freeChart x).IsStrict

namespace IsFreeChart

variable {x : ι → P.M} (h : P.IsFreeChart x)

lemma strict (h : P.IsFreeChart x) : (freeChart x).IsStrict := h

/-- Defining a morphism by specified values on the chart. -/
def desc (h : P.IsFreeChart x) (hq : Q.IsLog)
    (y : ι → Q.M) (hy : ∀ i, Q.α (y i) = f (P.α (x i))) :
    P.Hom Q f :=
  h.strict.desc hq f (freeHom y hy)
@[simp]
lemma desc_gen (hq : Q.IsLog)
    (y : ι → Q.M) (hy : ∀ i, Q.α (y i) = f (P.α (x i))) (i : ι) :
    (h.desc hq y hy).map (x i) = y i := by
  have e := h.strict.desc_apply hq f (freeHom y hy) (FreeM.gen i)
  rw [freeChart_gen, freeHom_gen] at e
  exact e

include h

lemma ext (hq : Q.IsLog) {φ ψ : P.Hom Q f}
    (hx : ∀ i, φ.map (x i) = ψ.map (x i)) :
    φ = ψ :=
  h.strict.ext hq (DFunLike.congr_fun
    (show φ.map.comp (freeChart x).map = ψ.map.comp (freeChart x).map from
      FreeM.hom_ext (by
        intro i
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, freeChart_gen, hx])))

omit h

lemma iff_strict (φ : (free z).Hom Q f)
    (y : ι → Q.M) (hy : ∀ i, φ.map (FreeM.gen i) = y i) :
    Q.IsFreeChart y ↔ φ.IsStrict := by
  let L : (free z).Hom (free (Q.α ∘ y)) f :=
    ⟨MonoidHom.id _, DFunLike.congr_fun
      (show (free (Q.α ∘ y)).α = f.toMonoidHom.comp (free z).α from
        FreeM.hom_ext fun i => by
          rw [free_α_gen, Function.comp_apply, ← hy, φ.comm]; rfl)⟩
  have e : (freeChart y).comp L = φ := Hom.ext (FreeM.hom_ext fun i =>
    (freeChart_gen _ _).trans (hy i).symm)
  rw [← e]
  have hl : L.IsStrict := .of_bijective Function.bijective_id
  exact ⟨fun a => a.strict.comp hl, fun a => a.of_comp hl⟩

lemma of_strict {φ : (free z).Hom Q f} (hφ : φ.IsStrict)
    (y : ι → Q.M) (hy : ∀ i, φ.map (FreeM.gen i) = y i) :
    Q.IsFreeChart y :=
  (iff_strict φ y hy).2 hφ

include h in
lemma map {φ : P.Hom Q f} (hφ : φ.IsStrict) :
    Q.IsFreeChart (φ.map ∘ x) :=
  of_strict (hφ.comp h.strict) _ fun _ => congrArg φ.map (freeChart_gen _ _)

/-- A simple sufficient condition, applicable for a sharp chart. -/
lemma of_bijective (hp : P.IsLog)
    (hb : Function.Bijective
      (fun t : FreeM ι × Aˣ => FreeM.lift x t.1 * hp.unit t.2)) :
    P.IsFreeChart x := by
  apply (Hom.IsStrict.iff_lift_bijective hp).mpr
  let R := (free (P.α ∘ x)).push (RingHom.id A)
  let s (t : FreeM ι × Aˣ) := R.toAssoc.map t.1 * R.assoc_isLog.unit t.2
  have hs : Function.Surjective s := by
    intro r
    obtain ⟨k, u, rfl⟩ := R.assoc_surj r
    exact ⟨(k, u), rfl⟩
  suffices hb' : Function.Bijective (((freeChart x).push.liftAssoc hp).map ∘ s) from
    (Function.Bijective.of_comp_iff _ ⟨hb'.1.of_comp, hs⟩).mp hb'
  convert hb using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  dsimp only [Function.comp_apply, s]
  rw [map_mul, Hom.liftAssoc_toAssoc, Hom.map_unit _ _ hp]
  rfl

variable {κ : Type*}

/-- Omitting unit generators. -/
lemma restrict (e : κ → ι) (he : Function.Injective e)
    (hu : ∀ i, i ∉ Set.range e → IsUnit (P.α (x i))) :
    P.IsFreeChart (x ∘ e) ↔ P.IsFreeChart x := by
  let z := P.α ∘ x
  let φ : (free (z ∘ e)).Hom (free z) (RingHom.id A) :=
    freeHom (FreeM.gen ∘ e) fun j => free_α_gen z _
  have φ_gen (j) : φ.map (FreeM.gen j) = FreeM.gen (e j) := freeHom_gen ..
  suffices hφ : φ.IsStrict by
    rw [iff_strict ((freeChart x).comp φ) (x ∘ e)
      (fun j => by rw [Hom.comp_map, MonoidHom.comp_apply, φ_gen, freeChart_gen]; rfl)]
    exact ⟨fun h => h.of_comp hφ, fun h => h.strict.comp hφ⟩
  let R := (free (z ∘ e)).push (RingHom.id A)
  let g (j : κ) := R.toAssoc.map (FreeM.gen j)
  have ex (i : ι) : ∃ y : R.assoc.M, R.assoc.α y = z i ∧ ∀ j, e j = i → y = g j := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      refine ⟨g j, (α_toAssoc ..).trans (free_α_gen _ _), fun j' h => congrArg g (he h).symm⟩
    · exact ⟨_, R.assoc_isLog.α_unit (hu i hi).unit, fun j h => (hi ⟨j, h⟩).elim⟩
  choose y hy hy' using ex
  let β : (free z).Hom R.assoc (RingHom.id A) := freeHom y hy
  refine .criterion β ?_ ?_
  · change ∀ m, (β.map.comp φ.map) m = R.toAssoc.map m
    refine DFunLike.congr_fun (FreeM.hom_ext fun j => ?_)
    rw [MonoidHom.comp_apply, φ_gen]
    exact (freeHom_gen ..).trans (hy' _ j rfl)
  · intro ψ τ h
    refine Hom.ext (FreeM.hom_ext fun i => ?_)
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [← φ_gen, h]
    · apply (assoc_isLog _).inj
      · rw [ψ.comm, free_α_gen]
        exact hu i hi
      · rw [ψ.comm, τ.comm]

end IsFreeChart

lemma Hom.IsStrict.isCancel_target {φ : P.Hom Q f} (h : φ.IsStrict)
    (hq : Q.IsLog) (hp : IsCancelMul P.M) :
    IsCancelMul Q.M := by
  have : IsCancelMul (P.push f).M := hp
  let e := MulEquiv.ofBijective _ ((iff_lift_bijective hq).mp h)
  exact Function.Injective.isCancelMul e.symm e.symm.injective (map_mul _)

lemma IsFreeChart.isCancel {x : ι → P.M} (h : P.IsFreeChart x) (hp : P.IsLog) :
    IsCancelMul P.M :=
  h.strict.isCancel_target hp (inferInstanceAs (IsCancelMul (FreeM ι)))

end OAI.NumberTheory.Transcendence.Prelog
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Frob_Lift
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.over_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem _root_.OAI.NumberTheory.Transcendence.Prelog.IsFreeChart.desc_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeChart_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeHom_gen _root_.OAI.NumberTheory.Transcendence.Prelog.free_α_gen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Log infinitesimal coordinates

We use a concrete log smoothness criterion for crystalline cohomology.
A tuple consisting of elements and/or log elements forms coordinates if
any chosen lifts of them determine a unique lifting map. We test against
strict nil thickenings (kernel elementwise nilpotent;
note PD ideals in positive characteristic need not be nilpotent).

This file has basic compositional properties and sets up the log difference
operation: across such a thickening of integral log rings, two lifts of a
log element differ uniquely by multiplication by a unit reducing to 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace PLRing

universe w

/-- An element or a log element. -/
abbrev Term (P : PLRing) := P.A ⊕ P.M

namespace Hom

open Function
variable {P Q R T S : PLRing}

def term (f : P.Hom Q) : P.Term → Q.Term :=
  Sum.map f.ring f.map

@[simp] lemma term_inl (f : P.Hom Q) (x : P.A) : f.term (.inl x) = .inl (f.ring x) := rfl
@[simp] lemma term_inr (f : P.Hom Q) (m : P.M) : f.term (.inr m) = .inr (f.map m) := rfl

@[simp] lemma id_term (z : P.Term) : (id P).term z = z := by cases z <;> rfl
@[simp] lemma comp_term (g : Q.Hom R) (f : P.Hom Q) (z : P.Term) :
    (g.comp f).term z = g.term (f.term z) := by cases z <;> rfl

lemma ext_term {f g : P.Hom Q} (h : ∀ z, f.term z = g.term z) : f = g :=
  ext (RingHom.ext fun x => Sum.inl.inj (h (.inl x)))
    (MonoidHom.ext fun x => Sum.inr.inj (h (.inr x)))

lemma comp_eq {P' : PLRing} {f : P.Hom T} {g : T.Hom S}
    {f' : P.Hom P'} {g' : P'.Hom S}
    (h : g.comp f = g'.comp f') (z : P.Term) :
    g.term (f.term z) = g'.term (f'.term z) := by
  rw [← comp_term, h, comp_term]

/-- Strict infinitesimal thickening of integral log rings. -/
structure IsThick (i : T.Hom S) : Prop where
  tlog : T.log.IsLog
  slog : S.log.IsLog
  cancel : IsCancelMul T.M
  strict : i.log.IsStrict
  surj : Surjective i.ring
  nil (x : T.A) (hx : i.ring x = 0) : IsNilpotent x

variable {ι κ : Type*}

structure LiftsAgainst (f : P.Hom Q) (z : ι → Q.Term) (g : T.Hom S) : Prop where
  lift {a : P.Hom T} {b : Q.Hom S}
      (h : g.comp a = b.comp f)
      (t : ι → T.Term) (ht : ∀ i, g.term (t i) = b.term (z i)) :
      ∃ c : Q.Hom T, g.comp c = b ∧ c.comp f = a ∧ ∀ i, c.term (z i) = t i
  uniq {a b : Q.Hom T} (h : g.comp a = g.comp b)
      (k : a.comp f = b.comp f)
      (l : ∀ i, a.term (z i) = b.term (z i)) :
      a = b

/-- Log infinitesimal coordinates. -/
def IsCoord (f : P.Hom Q) (z : ι → Q.Term) : Prop :=
  ∀ ⦃T S : PLRing.{w, w}⦄ ⦃g : T.Hom S⦄, g.IsThick → f.LiftsAgainst z g

namespace IsThick

variable {i : T.Hom S}
variable (h : i.IsThick)
include h

lemma unit (a : T.A) (ha : IsUnit (i.ring a)) : IsUnit a := by
  obtain ⟨b, hb⟩ := h.surj ↑(ha.unit⁻¹)
  have hn := h.nil (a * b-1) (by rw [map_sub, map_mul, hb, map_one, ha.mul_val_inv, sub_self])
  have hu := hn.isUnit_add_one
  rw [sub_add_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

lemma unitOneAdd (δ : RingHom.ker i.ring) : IsUnit (1 + δ.1) :=
  (h.nil _ δ.2).isUnit_one_add

/-- Unit in the log structure reducing to 1. -/
def twist (δ : RingHom.ker i.ring) : T.M := h.tlog.unit (h.unitOneAdd δ).unit

@[simp]
lemma α_twist (δ : RingHom.ker i.ring) : T.α (h.twist δ) = 1 + δ.1 :=
  h.tlog.α_unit _

lemma twist_ext (δ : RingHom.ker i.ring) {m : T.M}
    (hm : T.α m = 1 + δ.1) : m = h.twist δ := h.tlog.eq_unit hm

@[simp] lemma twist_zero : h.twist 0 = 1 := (h.twist_ext _ (by simp)).symm

@[simp] lemma map_twist (δ : RingHom.ker i.ring) : i.map (h.twist δ) = 1 :=
  (h.slog.inj (x := 1) (by simp) (by
    change S.α 1 = S.α _
    rw [i.comm, h.α_twist, map_add, RingHom.mem_ker.mp δ.2]
    simp)).symm

lemma twist_injective : Injective h.twist := by
  intro x y e
  have a := congrArg T.α e
  rw [h.α_twist, h.α_twist] at a
  exact Subtype.ext (add_left_cancel a)

lemma exists_twist {m n : T.M} (he : i.map m = i.map n) :
    ∃ δ, m = n * h.twist δ := by
  obtain ⟨a, ha, hu⟩ := (h.strict.eq_local h.tlog h.slog h.unit m n 1 1).mp
    (congrArg (· * _) he)
  rw [one_mul] at hu
  have hδ : a.val - 1 ∈ RingHom.ker i.ring := RingHom.mem_ker.mpr (by
    rw [map_sub, map_one, sub_eq_zero]
    exact congrArg Units.val hu.symm)
  refine ⟨⟨_, hδ⟩, ha.trans (congrArg (n * ·) (h.twist_ext _ ?_))⟩
  simp [PLRing.α]

/-- Modify one lifted coordinate. -/
def shift (z : T.Term) (δ : RingHom.ker i.ring) : T.Term :=
  Sum.map (· + δ) (· * h.twist δ) z

@[simp]
lemma shift_inl (a : T.A) (δ : RingHom.ker i.ring) :
    h.shift (.inl a) δ = .inl (a + δ) := rfl

@[simp]
lemma shift_inr (m : T.M) (δ : RingHom.ker i.ring) :
    h.shift (.inr m) δ = .inr (m * h.twist δ) := rfl

@[simp] lemma shift_zero (z : T.Term) : h.shift z 0 = z := by cases z <;> simp

@[simp]
lemma term_shift (z : T.Term) (δ : RingHom.ker i.ring) :
    i.term (h.shift z δ) = i.term z := by
  cases z <;> simp [RingHom.mem_ker.mp δ.2]

lemma shift_injective (z : T.Term) : Injective (h.shift z) := by
  have := h.cancel
  intro x y e
  cases z with
  | inl a => exact Subtype.ext (add_left_cancel (Sum.inl.inj e))
  | inr m => exact h.twist_injective (mul_left_cancel (Sum.inr.inj e))

lemma exists_shift {x y : T.Term} (he : i.term x = i.term y) : ∃ δ, x = h.shift y δ := by
  cases x <;> cases y <;> simp at he
  · rename_i a b
    exact ⟨⟨a-b, RingHom.mem_ker.mpr (by rw [map_sub, he, sub_self])⟩, by simp⟩
  · obtain ⟨δ, hδ⟩ := h.exists_twist he
    exact ⟨δ, congrArg Sum.inr hδ⟩

end IsThick

end Hom
end PLRing
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_Diff
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Prelog.instIsCancelMulMAssoc
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.map_twist _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.shift_inr _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.twist_zero _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.α_twist _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.term_inr _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.IsStrict.desc_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.apply_inv _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_id _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.inv_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.liftAssoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.IsFreeChart.desc_gen _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_unit _root_.OAI.NumberTheory.Transcendence.Prelog.freeChart_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeHom_gen _root_.OAI.NumberTheory.Transcendence.Prelog.free_α_gen _root_.OAI.NumberTheory.Transcendence.Prelog.α_toAssoc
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

namespace Diff

variable {A : Type u} [CommRing A] {P : Prelog.{u,v} A}
variable {B C : Type*} [CommRing B] [CommRing C] {f : A →+* B}
variable {N : Type*} [AddCommGroup N] [Module B N]
variable (D : Diff P)

variable {D} {δ : A → N} {τ : P.M → N}
section

namespace IsDeriv

variable (h : D.IsDeriv f δ τ)

include h

lemma zero : δ 0 = 0 := by simpa using h.add 0 0

end IsDeriv

lemma isDeriv_of_map (l : D.Omega →ₛₗ[f] N)
    (dx : ∀ x, l (D.dx x) = δ x)
    (dlog : ∀ x, l (D.dlog x) = τ x) :
    D.IsDeriv f δ τ := by
  rw [← funext dx, ← funext dlog]
  exact D.isDeriv.map l

variable (D)

variable {Q : Prelog B} {R : Prelog C} {g : B →+* C}

variable {D} {E : Diff Q} {φ : P.Hom Q f} {F : Diff R} {ψ : Q.Hom R g}

namespace Allows

lemma of_map (l : D.Omega →ₛₗ[f] E.Omega)
    (dx : ∀ x, l (D.dx x) = E.dx (f x))
    (dlog : ∀ x, l (D.dlog x) = E.dlog (φ.map x)) : D.Allows E φ := by
  have d := isDeriv_of_map (δ := fun x => E.dx (f x)) (τ := fun x => E.dlog (φ.map x)) l dx dlog
  exact ⟨d.const, d.logConst, d.chain⟩

lemma comp (k : E.Allows F ψ) (h : D.Allows E φ) : D.Allows F (ψ.comp φ) :=
  letI : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  of_map (k.omegaMap.comp h.omegaMap)
    (by intro; rw [LinearMap.comp_apply, omegaMap_dx, omegaMap_dx]; rfl)
    (by intro; rw [LinearMap.comp_apply, omegaMap_dlog, omegaMap_dlog]; rfl)

end Allows

/-! ## Basic presentations -/

lemma allows_constants {c : A → Prop} {l : P.M → Prop}
    (dx : ∀ x, c x → E.dx (f x) = 0)
    (dlog : ∀ x, l x → E.dlog (φ.map x) = 0) :
    (constants P c l).Allows E φ :=
  ⟨dx _, dlog _, False.elim⟩

lemma allows_over (dx : ∀ x, F.dx (g (f x)) = 0) :
    («over» Q f).Allows F ψ :=
  allows_constants (by rintro _ ⟨x,rfl⟩; exact dx _) (fun _ => False.elim)

lemma allows_rel (dx : ∀ x, F.dx (g (f x)) = 0)
    (dlog : ∀ x, F.dlog (ψ.map (φ.map x)) = 0) :
    (rel φ).Allows F ψ :=
  allows_constants (by rintro _ ⟨x,rfl⟩; exact dx _) (by rintro _ ⟨x,rfl⟩; exact dlog _)

end

end Diff

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Frob_LiftSquare
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem _root_.OAI.NumberTheory.Transcendence.Prelog.IsFreeChart.desc_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeChart_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeHom_gen _root_.OAI.NumberTheory.Transcendence.Prelog.free_α_gen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Factoring log thickenings and changing infinitesimal coordinates

With a finite tuple of log coordinates known, to check that another finite tuple
works it suffices to test square-zero thickenings. Indeed against a general nil-kernel
test object one already has lifts by the first tuple; one just needs to adjust a finite
list of coordinates. The finitely many errors generate a nilpotent ideal.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PLRing.Hom

universe w

variable {P Q R : PLRing}

variable {ι κ : Type*} {f : P.Hom Q} {z : ι → Q.Term}


/-! ## Log deformation theory -/

open Module
variable {T S : PLRing}

/-- Logarithmic differential, relative to base. -/
def dTerm (f : P.Hom Q) : Q.Term → (Diff.rel f.log).Omega :=
  Sum.elim (Diff.rel f.log).dx (Diff.rel f.log).dlog

@[simp] lemma dTerm_inl (a : Q.A) :
    f.dTerm (.inl a) = (Diff.rel f.log).dx a := rfl

@[simp] lemma dTerm_inr (m : Q.M) :
    f.dTerm (.inr m) = (Diff.rel f.log).dlog m := rfl

@[simp] lemma dTerm_zero (x : P.Term) : f.dTerm (f.term x) = 0 := by
  cases x with
  | inl a => exact Diff.rel_dx _ _
  | inr m => exact Diff.rel_dlog _ _

namespace IsThick

variable {i : T.Hom S}
variable (h : i.IsThick) (sq : RingHom.ker i.ring ^ 2 = ⊥)
include sq

lemma prod_zero (x y : RingHom.ker i.ring) : x.1 * y.1 = 0 :=
  Ideal.mem_bot.mp (sq ▸ by rw [pow_two]; exact Ideal.mul_mem_mul x.2 y.2)

lemma twist_add (x y : RingHom.ker i.ring) :
    h.twist (x + y) = h.twist x * h.twist y := by
  symm
  apply h.twist_ext
  rw [map_mul, α_twist, α_twist, add_mul, one_mul, mul_add, mul_one, prod_zero sq, add_zero]
  simp [add_assoc, add_comm]

variable {a b : Q.Hom T}

lemma characterization (f : P.Hom Q) (a : Q.Hom T)
    (δ : Q.Term → RingHom.ker i.ring) :
    (∃ b : Q.Hom T, b.comp f = a.comp f ∧
      ∀ x, b.term x = h.shift (a.term x) (δ x)) ↔
    (Diff.rel f.log).IsDeriv a.ring (δ ∘ Sum.inl) (δ ∘ Sum.inr) := by
  let F (x : Q.A) : T.A := a.ring x + δ (.inl x)
  let G (m : Q.M) : T.M := a.map m * h.twist (δ (.inr m))
  have ad (x y : Q.A) : F (x + y) = F x + F y ↔
      δ (.inl (x + y)) = δ (.inl x) + δ (.inl y) := by
    dsimp only [F]
    rw [map_add, add_add_add_comm (a.ring x) ↑(δ (.inl x)),
      add_right_inj, Subtype.ext_iff]
    rfl
  have mul (x y : Q.A) : F (x * y) = F x * F y ↔
      δ (.inl (x * y)) = a.ring x • δ (.inl y) + a.ring y • δ (.inl x) := by
    dsimp only [F]
    rw [map_mul, add_mul, mul_add, mul_add, prod_zero sq, add_zero, add_assoc,
      mul_comm (δ (.inl x)).1, add_right_inj, Subtype.ext_iff]
    rfl
  have logMul (m n : Q.M) : G (m * n) = G m * G n ↔
      δ (.inr (m * n)) = δ (.inr m) + δ (.inr n) := by
    dsimp only [G]
    have := h.cancel
    rw [map_mul, mul_mul_mul_comm, mul_right_inj, ← twist_add h sq, h.twist_injective.eq_iff]
  have al (m : Q.M) : F (Q.α m) = T.α (G m) ↔
      δ (.inl (Q.α m)) = a.ring (Q.α m) • δ (.inr m) := by
    dsimp only [F, G]
    rw [map_mul, a.comm, α_twist, mul_add, mul_one, add_right_inj, Subtype.ext_iff]
    rfl
  constructor
  · rintro ⟨b, hb, hx⟩
    have hf (x : Q.A) : F x = b.ring x := (Sum.inl.inj (hx (.inl x))).symm
    have hg (m : Q.M) : G m = b.map m := (Sum.inr.inj (hx (.inr m))).symm
    have he (x : P.Term) : δ (f.term x) = 0 := by
      apply h.shift_injective (a.term (f.term x))
      rw [← hx, shift_zero]
      exact comp_eq hb x
    exact {
      add x y := (ad x y).mp (by simp [hf])
      mul x y := (mul x y).mp (by simp [hf])
      log_mul m n := (logMul m n).mp (by simp [hg])
      α m := (al m).mp (by rw [hf, hg, b.comm])
      const := by rintro _ ⟨x, rfl⟩; exact he (.inl x)
      logConst := by rintro _ ⟨m, rfl⟩; exact he (.inr m)
      chain := False.elim }
  · intro d
    let b : Q.Hom T := {
      ring := {
        toFun := F
        map_zero' := by dsimp only [F]; simp [show δ (.inl 0) = 0 from d.zero]
        map_one' := by dsimp only [F]; simp [show δ (.inl 1) = 0 from d.one]
        map_add' x y := (ad x y).mpr (d.add x y)
        map_mul' x y := (mul x y).mpr (d.mul x y) }
      log := {
        map := {
          toFun := G
          map_one' := by dsimp only [G]; simp [show δ (.inr 1) = 0 from d.log_one]
          map_mul' m n := (logMul m n).mpr (d.log_mul m n) }
        comm m := ((al m).mpr (d.α m)).symm } }
    have hb (x) : b.term x = h.shift (a.term x) (δ x) := by cases x <;> rfl
    refine ⟨b, ext_term fun x => ?_, hb⟩
    have he : δ (f.term x) = 0 := by
      cases x with
      | inl y => exact d.const ⟨y, rfl⟩
      | inr m => exact d.logConst ⟨m, rfl⟩
    simp [hb, he]

/-- Perturb a lift by a relative vector into a square-zero ideal. -/
lemma perturb (a : Q.Hom T)
    (D : (Diff.rel f.log).Omega →ₛₗ[a.ring] RingHom.ker i.ring) :
    ∃ b : Q.Hom T, i.comp b = i.comp a ∧ b.comp f = a.comp f ∧
      ∀ x, b.term x = h.shift (a.term x) (D (f.dTerm x)) := by
  obtain ⟨b, e, hb⟩ := (characterization h sq f a (fun x => D (f.dTerm x))).mpr
    ((Diff.rel f.log).isDeriv.map D)
  exact ⟨b, ext_term (by simp [hb]), e, hb⟩

/-- Two lifts differ by a vector. -/
lemma difference (hi : i.comp b = i.comp a) (hf : b.comp f = a.comp f) :
    ∃ D : (Diff.rel f.log).Omega →ₛₗ[a.ring] RingHom.ker i.ring,
      ∀ x, b.term x = h.shift (a.term x) (D (f.dTerm x)) := by
  choose δ hδ using fun x => h.exists_shift (comp_eq hi x)
  let d := (characterization h sq f a δ).mp ⟨b, hf, hδ⟩
  refine ⟨d.lift, fun x => (hδ x).trans (congrArg (h.shift _) ?_)⟩
  cases x with
  | inl y => exact (d.lift_dx y).symm
  | inr m => exact (d.lift_dlog m).symm

end IsThick


open TrivSqZeroExt

lemma tangent {Q : PLRing.{w, w}} (hq : IsCancelMul Q.M)
    (M : Type w) [AddCommGroup M] [Module Q.A M] :
    ∃ (T S : PLRing.{w, w}) (g : T.Hom S) (a : Q.Hom T),
      g.IsThick ∧ RingHom.ker g.ring ^ 2 = ⊥ ∧
      letI := Module.compHom (RingHom.ker g.ring) a.ring
      Nonempty (M ≃ₗ[Q.A] RingHom.ker g.ring) := by
  let := Module.compHom M ((RingHom.id Q.A).fromOpposite fun _ _ => mul_comm ..)
  have : IsCentralScalar Q.A M := ⟨fun _ _ => rfl⟩
  let i := inlHom Q.A M
  let p := (fstHom Q.A Q.A M).toRingHom
  let T := (Q.log.push i).assoc.bundle
  let S := (T.log.push p).assoc.bundle
  let a : Q.Hom T := ⟨i, (Q.log.push i).toAssoc.comp (Q.log.pushHom i)⟩
  let g : T.Hom S := ⟨p, (T.log.push p).toAssoc.comp (T.log.pushHom p)⟩
  refine ⟨T, S, g, a, ?_, kerIdeal_sq .., ?_⟩
  · have : IsCancelMul (Q.log.push i).M := hq
    refine ⟨(Q.log.push i).assoc_isLog, (T.log.push p).assoc_isLog,
      inferInstanceAs (IsCancelMul (Q.log.push i).assoc.M),
      .comp (Prelog.toAssoc_strict _) (Prelog.pushHom_strict ..),
      fun x => ⟨i x, rfl⟩, fun x hx => ⟨2, ?_⟩⟩
    change (x : TrivSqZeroExt Q.A M) ^ 2 = 0
    rw [(mem_kerIdeal_iff_inr _ _ _).mp hx, pow_two, inr_mul_inr]
  · let := Module.compHom (RingHom.ker g.ring) a.ring
    refine ⟨{
      toFun m := ⟨inr m, rfl⟩
      invFun x := snd x.val
      left_inv _ := rfl
      right_inv x := Subtype.ext ((mem_kerIdeal_iff_inr _ _ _).mp x.2).symm
      map_add' x y := Subtype.ext (inr_add ..)
      map_smul' r x := Subtype.ext ?_ }⟩
    change inr (r • x) = inl r * inr x
    rw [inl_mul_eq_smul, inr_smul]

lemma IsCoord.maps_bijective {Q : PLRing.{w, w}} {f : P.Hom Q} {z : ι → Q.Term}
    (hz : IsCoord.{w} f z) (hq : IsCancelMul Q.M)
    (M : Type w) [AddCommGroup M] [Module Q.A M] :
    Function.Bijective
      (fun D : (Diff.rel f.log).Omega →ₗ[Q.A] M => fun i => D (f.dTerm (z i))) := by
  obtain ⟨T, S, g, a, hg, sq, e⟩ := tangent hq M
  let := Module.compHom (RingHom.ker g.ring) a.ring
  obtain ⟨e⟩ := e
  constructor
  · intro D D' hD
    let d (L : _ →ₗ[Q.A] M) : (Diff.rel f.log).Omega →ₛₗ[a.ring] RingHom.ker g.ring :=
      let l := e.toLinearMap.comp L
      ⟨⟨l, l.map_add⟩, l.map_smul'⟩
    obtain ⟨b, hb, hb', hb''⟩ := hg.perturb sq a (d D)
    obtain ⟨c, hc, hc', hc''⟩ := hg.perturb sq a (d D')
    have h : b = c := (hz hg).uniq (hb.trans hc.symm) (hb'.trans hc'.symm) (fun i => by
      rw [hb'', hc'']
      exact congrArg _ (congrArg e (congrFun hD i)))
    have he (x) : D (f.dTerm x) = D' (f.dTerm x) :=
      e.injective (hg.shift_injective (a.term x)
        (show hg.shift (a.term x) (d D (f.dTerm x)) = hg.shift _ (d D' (f.dTerm x)) by
          rw [← hb'', ← hc'', h]))
    exact Diff.omega_ext (fun x => he (.inl x)) (fun m => he (.inr m))
  · intro v
    obtain ⟨b, hb, hb', hb''⟩ := (hz hg).lift
      (show g.comp (a.comp f) = (g.comp a).comp f by rfl)
      (fun i => hg.shift (a.term (z i)) (e (v i))) (by simp)
    obtain ⟨d, hd⟩ := hg.difference sq hb hb'
    let l : (Diff.rel f.log).Omega →ₗ[Q.A] RingHom.ker g.ring := ⟨⟨d, d.map_add⟩, d.map_smul'⟩
    refine ⟨e.symm.toLinearMap.comp l, ?_⟩
    funext i
    exact e.symm_apply_eq.mpr
      (hg.shift_injective (a.term (z i)) ((hd _).symm.trans (hb'' i)))

namespace IsCoord

variable {Q : PLRing.{w, w}} {f : P.Hom Q} {ι : Type} {z : ι → Q.Term}
variable (hz : IsCoord.{w} f z) (hq : IsCancelMul Q.M)

lemma independent : IsCoord.{w} f z → IsCancelMul Q.M →
    Function.Bijective (Finsupp.linearCombination Q.A (f.dTerm ∘ z)) := by
  intro h k
  let a := Finsupp.linearCombination Q.A (f.dTerm ∘ z)
  obtain ⟨b, hb⟩ := (h.maps_bijective k (ι →₀ Q.A)).2 (fun i => Finsupp.single i 1)
  have b_apply (i) : b (f.dTerm (z i)) = Finsupp.single i 1 := congrFun hb i
  have h₁ : a.comp b = LinearMap.id := (h.maps_bijective k _).1 (by ext i; simp [b_apply, a])
  have h₂ : b.comp a = LinearMap.id := Finsupp.lhom_ext fun i x => by
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, LinearMap.comp_apply, a, Finsupp.linearCombination_single, one_smul,
      Function.comp_apply, b_apply, LinearMap.id_apply]
  exact ⟨Function.LeftInverse.injective (g := b) (LinearMap.congr_fun h₂),
    Function.RightInverse.surjective (g := b) (LinearMap.congr_fun h₁)⟩

/-- A chart yields a basis of log differentials. -/
def basis (hz : IsCoord.{w} f z) (hq : IsCancelMul Q.M) :
    Basis ι Q.A (Diff.rel f.log).Omega :=
  Basis.ofRepr (LinearEquiv.ofBijective _ (hz.independent hq)).symm

@[simp]
lemma basis_apply (i : ι) : hz.basis hq i = f.dTerm (z i) := by
  change Finsupp.linearCombination Q.A (f.dTerm ∘ z) (Finsupp.single i 1) = _
  simp

end IsCoord

end OAI.NumberTheory.Transcendence.PLRing.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Frob_LiftChart
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem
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

namespace OAI.NumberTheory.Transcendence

open PLRing

/-- Tuple of log elements and ring elements. -/
def PLRing.logTerms (P : PLRing) {ι κ : Type*} (x : ι → P.M) (y : κ → P.A) :
    ι ⊕ κ → P.Term :=
  Sum.elim (Sum.inr ∘ x) (Sum.inl ∘ y)

namespace PLRing.Hom

variable {P Q P' Q' : PLRing} {f : P.Hom Q}
variable {ι κ : Type*} {z : ι → Q.Term}

lemma term_eq_inl {g : P.Hom Q} {t : P.Term} {a : Q.A}
    (e : g.term t = .inl a) : ∃ u, t = .inl u ∧ g.ring u = a := by
  cases t <;> simp at e
  exact ⟨_, rfl, e⟩

lemma term_eq_inr {g : P.Hom Q} {t : P.Term} {m : Q.M}
    (e : g.term t = .inr m) : ∃ u, t = .inr u ∧ g.map u = m := by
  cases t <;> simp at e
  exact ⟨_, rfl, e⟩

lemma trivial_ext (hp : ∀ m, IsUnit (P.α m)) (hq : Q.log.IsLog)
    {f g : P.Hom Q} (e : f.ring = g.ring) : f = g := by
  refine ext e (MonoidHom.ext fun m => hq.inj ?_ ?_)
  · rw [f.log.comm]
    exact (hp m).map _
  · rw [f.log.comm, g.log.comm, e]

lemma free_ext {x : ι → P.M} (hx : P.log.IsFreeChart x) (hq : Q.log.IsLog)
    {f g : P.Hom Q} (e : f.ring = g.ring) (h : ∀ i, f.map (x i) = g.map (x i)) :
    f = g :=
  ext e (congrArg Prelog.Hom.map (hx.ext hq (φ := f.log.ofEq e) (ψ := g.log) h))
/-- Convert an ordinary chart to a log chart over trivial base,
declaring a subset of the coordinates logarithmic. -/
lemma IsCoord.of_free {x : ι → Q.M} {y : κ → Q.A}
    (hp : ∀ m, IsUnit (P.α m))
    (hx : Q.log.IsFreeChart x)
    (h : RingHom.NilCoord.{w} f.ring (Sum.elim (Q.α ∘ x) y)) :
    IsCoord.{w} f (Q.logTerms x y) := by
  intro T S g hg
  constructor
  · intro a b he t ht
    choose u hu hu' using fun i => term_eq_inr (ht (.inl i))
    choose v hv hv' using fun k => term_eq_inl (ht (.inr k))
    obtain ⟨r, hr, rf, ry⟩ := h.lift hg.surj hg.nil (congrArg ring he)
      (Sum.elim (T.α ∘ u) v) (by
        rintro (i|k)
        · show g.ring (T.α (u i)) = b.ring (Q.α (x i))
          rw [← g.comm, hu', b.comm]
        · exact hv' k)
    let c : Q.Hom T := ⟨r, hx.desc hg.tlog u fun i => (ry (.inl i)).symm⟩
    have cx (i) : c.map (x i) = u i := hx.desc_gen ..
    refine ⟨c, free_ext hx hg.slog hr ?_, trivial_ext hp hg.tlog rf, ?_⟩
    · intro i
      change g.map (c.map (x i)) = _
      rw [cx, hu']
    · rintro (i|k)
      · rw [hu]
        exact congrArg Sum.inr (cx i)
      · rw [hv]
        exact congrArg Sum.inl (ry (.inr k))
  · intro a b he h' hy
    have hm (i) : a.map (x i) = b.map (x i) := Sum.inr.inj (hy (.inl i))
    refine free_ext hx hg.tlog
      (h.ext hg.surj hg.nil (congrArg ring he) (congrArg ring h') ?_) hm
    rintro (i|k)
    · show a.ring (Q.α (x i)) = b.ring (Q.α (x i))
      rw [← a.comm, hm, b.comm]
    · exact Sum.inl.inj (hy (.inr k))

end PLRing.Hom
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Frob_MainPD
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Principal PD ideals

A divided power structure on a principal ideal. It is determined by the divided powers
of the generator; all its axioms are polynomial identities (or existential polynomials)
in these. Thus it is stable under completely arbitrary base change. This is useful to extend
a PD ideal on a base to relative differential forms on any scheme, for Frobenius operations
in paper 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

namespace MainPD

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable (P : MainPD A)

lemma pow_mul (n : ℕ) (a : A) : P.pow n (a * P.π) = a ^ n * P.coeff n := by
  have ha := P.ideal.mul_mem_left a P.π_mem
  unfold pow
  rw [dite_eq_left ha]
  by_cases hn : n = 0
  · simp [hn]
  let b := (P.mem_iff'.mp ha).choose
  have hb : a * P.π = b * P.π := (P.mem_iff'.mp ha).choose_spec
  change b ^ n * _ = _
  obtain ⟨c, hc⟩ := P.mem hn
  rw [hc, ← mul_assoc, ← mul_assoc]
  congr 1
  clear hn hc
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ]
    rw [mul_assoc b, ih, mul_assoc, mul_left_comm b, ← hb]

lemma pow_π (n : ℕ) : P.pow n P.π = P.coeff n := by
  simpa using P.pow_mul n 1

def pd : DividedPowers P.ideal where
  dpow := P.pow
  dpow_null h := by unfold pow; rw [dite_eq_right h]
  dpow_zero h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul, P.zero, pow_zero, one_mul]
  dpow_one h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul, P.one, pow_one]
  dpow_mem hn h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul]
    exact P.ideal.mul_mem_left _ (P.mem_iff.mpr (P.mem hn))
  dpow_add hx hy := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp hx
    obtain ⟨b, rfl⟩ := P.mem_iff'.mp hy
    rw [← add_mul, P.pow_mul, add_pow, Finset.sum_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro i hi
    rw [P.pow_mul, P.pow_mul, mul_mul_mul_comm, P.mul,
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), mul_assoc]
  dpow_mul h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [← mul_assoc, P.pow_mul, P.pow_mul, mul_pow, mul_assoc]
  mul_dpow h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul, P.pow_mul, P.pow_mul, mul_mul_mul_comm, P.mul, ← pow_add, mul_left_comm]
  dpow_comp := by
    intro m n x hn hx
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp hx
    obtain ⟨b, hb, h⟩ := P.comp m hn
    rw [P.pow_mul, hb, ← mul_assoc, P.pow_mul, P.pow_mul, mul_pow, ← pow_mul',
      mul_assoc, h, mul_left_comm]

lemma dpow_π (n : ℕ) : P.pd.dpow n P.π = P.coeff n := P.pow_π n

lemma compatible (f : A →+* B) {J : Ideal B} (D : DividedPowers J)
    (hmem : f P.π ∈ J) (heq : ∀ n, D.dpow n (f P.π) = f (P.coeff n)) :
    P.pd.IsDPMorphism D f := by
  refine .on_span _ _ rfl (by simpa) ?_
  simp [dpow_π, heq]

lemma isDPMorphism (f : A →+* B) : P.pd.IsDPMorphism (P.map f).pd f :=
  P.compatible f _ (P.map f).π_mem fun n => (P.map f).dpow_π n

end MainPD
end OAI.NumberTheory.Transcendence.Deep
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaves of rings and modules

On a site presented by points, we model sheaves concretely with `Sheets`.
Consequently sheaves of rings can be implemented as pointwise rings with compatible
`Sheets` data, etc. Here are the bundled structures `RingSh` and `ModSh`. Their
compatibility axioms are expressed using pointwise algebraic operations on `Site.Fam`.

Here `RingSh` is for **commutative** rings.
-/

section

namespace OAI.NumberTheory.Transcendence

universe u v w
variable {S : Site}

variable {R : RingSh S}

namespace ModSh.Hom

variable {M : ModSh R} {N : ModSh R}

instance instSMulNat : SMul ℕ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).nsmul_mem f.good n⟩⟩

instance instSMulInt : SMul ℤ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).zsmul_mem f.good n⟩⟩

instance instAddCommGroup : AddCommGroup (M.Hom N) :=
  Function.Injective.addCommGroup stalk (fun _ _ ↦ Hom.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

def stalkAddHom (p : S.pt) : M.Hom N →+ (M p →ₗ[R p] N p) where
  toFun f := f p
  map_zero' := rfl
  map_add' _ _ := rfl

end ModSh.Hom

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_Sections
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rings and modules of sections

`A.Sec U` denotes sections over a chart, `A.Sections` global sections,
`A.Over a` sections over an arbitrary sheaf of sets (= spread).
Sections can be evaluated like a function: `s p x`, where `x` is the lift of
the point `p`; for global sections use `s p ()`.

Implementation note: define bundled sheaves with `def` (preferably
`@[implicit_reducible]`), not `abbrev` which could break typeclass synthesis
for e.g. `A.sheets.Additive`. This applies also to `AbSh`.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {S : Site}

variable {D : S.pt → Type*} {d : Sheets D}

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*}

instance instHasSMulOfHasMul [∀ p, MulOneClass (A p)] {a : Sheets A} [h : a.HasMul] : a.HasSMul a :=
  ⟨h.mul⟩

end Sheets

open CategoryTheory

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_Map
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Maps of modules over ringed sites

We consider maps of modules not just on the same ringed site, but relative to
an arbitrary geometric map and compatible ring map (`RingSh.Map`). Equivalently
they are maps from the pullback module. Many arguments with pullback modules are
simpler using relative maps plus the stalkwise base change predicate
(`ModSh.Map.IsBC`, in a subsequent file).

Under composition, raw maps `M.Raw → N.Raw` simply compose. This makes it
easy to relate different composites with propositionally equal base maps,
or work with prescribed base maps with the help of `ModSh.Map.compAs`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {Y : Site} {Z : Site}

variable {f : Geom X Y} {g : Geom Y Z}

variable {R : RingSh X} {S : RingSh Y} {T : RingSh Z}

variable {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {M : ModSh R} {N : ModSh S} {P : ModSh T}

namespace ModSh.Map

variable (u : Map φ N M)

lemma rawMap_apply (s : N.Raw) (p : X.pt) : u.rawMap s p = u p (s (f p)) := rfl

lemma ext_raw {u v : Map φ N M} (h : ∀ s, u.rawMap s = v.rawMap s) : u = v := by
  classical
  ext p w
  let s := Function.update (0 : N.Raw) (f p) w
  simpa only [rawMap_apply, s, Function.update_self] using congrFun (h s) p

end ModSh.Map

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_TopSite_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The site of opens of a topological space
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Geometric maps between topological sites come from continuous maps. -/
theorem Geom.continuous (f : Geom (TopSite X) (TopSite Y)) : Continuous f := by
  refine continuous_def.mpr fun U hU => isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨V, y, t, -⟩ := (f.over ⟨U, hU⟩).exists_good (p := x) ⟨hx⟩
  exact ⟨V, fun _ hy => (t _ ⟨hy⟩).down, V.isOpen, y.down⟩

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_TopSite_Reg
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local API for sheaves on a space

For sheaves with nonempty stalks (e.g. sheaves of groups), it's convenient
to work with total dependent functions `s` and a predicate `RegAt x s`
saying it is regular at a point, i.e., restricts to a section near `x`.

* `TopSheets A`: short for `Sheets (S := TopSite X) A`
* `Sheets.RegAt`, `Sheets.RegOn`
* `SheetGerms`: data of sheets specified via regularity predicate
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Filter Topology

variable {X : Type} [TopologicalSpace X]
variable {A : X → Type*} {B : X → Type*} {D : X → Type*}

namespace Sheets

variable {a : TopSheets A} {b : TopSheets B} {d : TopSheets D}
variable {x : X} {U V : Opens X} {W W' : Set X}
variable {s t : ∀ y, A y}

theorem RegOn.mono (h : a.RegOn W s) (hsub : W' ⊆ W) : a.RegOn W' s :=
  fun _ hx => h (hsub hx)

section

variable {f : ∀ x, A x → B x} {g : ∀ x, A x → B x → D x} {r : ∀ x, B x}

theorem Map.regOn (hf : a.Map b f) (hs : a.RegOn W s) :
    b.RegOn W (fun y => f y (s y)) :=
  fun _ hx => hf.regAt (hs hx)

variable [∀ x, Nonempty (A x)]

theorem map_iff_regAt :
    a.Map b f ↔ ∀ x s, a.RegAt x s → b.RegAt x (fun y => f y (s y)) :=
  ⟨fun hf _ _ => hf.regAt, map_of_regAt⟩

end

section Additive

variable [∀ x, AddCommGroup (A x)] [a.Additive]

theorem regOn_zero (a : TopSheets A) [a.Additive] (W : Set X) : a.RegOn W 0 :=
  (Additive.zero (a := a) inferInstance).regOn W

theorem RegOn.neg (hs : a.RegOn W s) : a.RegOn W (-s) :=
  (Additive.neg (a := a) inferInstance).regOn hs

end Additive

end Sheets

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_TopSite_Local
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local API for inverse image, sections, constant sheaves
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace Sheets

section Local

variable {A : X → Type*} {B : X → Type*} {a : TopSheets A} {b : TopSheets B}
variable {s : ∀ x, A x} {x : X} {m : ∀ x, A x → B x}

/-- Regularity at the image point can be checked after an open (at
the source point) base change. -/
theorem regAt_of_pull (f : C(Y, X)) (y : Y) (hf : 𝓝 (f y) ≤ Filter.map f (𝓝 y))
    (h : ((TopSite.map f).pullSheets a).RegAt y (fun z => s (f z))) :
    a.RegAt (f y) s := by
  let : ∀ x, Nonempty (A x) := fun x => ⟨s x⟩
  obtain ⟨t, ht, he⟩ := regAt_pull_iff.mp h
  exact ht.congr (Eventually.filter_mono hf (eventually_map.mpr he))

end Local

end Sheets

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_Top
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Modules on ordinary ringed spaces

Here `M : ModSh R`, `R : RingSh (TopSite X)` where `X` is a space.
For `s : M.Raw` (an arbitrary assignment of a stalk element to each point),
we have

* `M.RegAt x s`, regularity at a point
* `M.RegOn W s`, regularity on **a neighborhood** of a set
* `M.HomRegOn N W f`, a stalkwise linear map sends regular germs to
  regular germs at each point of `W`. Beware: this is a pointwise condition;
  e.g. even for a singleton it does *not* transport to a neighborhood
  in general. Typically take `W` open.
* `ModSh.GermData` for constructing sheaves from a regularity predicate.
-/

section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology

variable {X : Type} [TopologicalSpace X]
variable {x : X} {U V : Opens X} {W : Set X}

namespace Sheets

variable {A : X → Type*} {B : X → Type*}
variable {a : TopSheets A} {b : TopSheets B} {s t : ∀ x, A x}

section

variable [∀ x, One (A x)] [∀ x, Mul (A x)]

lemma regOn_one (a : TopSheets A) [a.HasMul] (W : Set X) : a.RegOn W 1 :=
  a.global_one.regOn W

end

end Sheets

variable {R : RingSh (TopSite X)}

namespace RingSh

variable (M : RingSh (TopSite X))

lemma exists_regAt (v : M x) : ∃ s, M.RegAt x s ∧ s x = v :=
  M.sheets.exists_regAt v

end RingSh

namespace ModSh

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}
  {f g : ∀ x, M x →ₗ[R x] N x} {s : M.Raw}

namespace HomRegOn

variable (hf : M.HomRegOn N W f)
include hf

lemma mono {W' : Set X} (h : W' ⊆ W) : M.HomRegOn N W' f :=
  fun _ hx _ h' ↦ hf (h hx) h'

lemma comp {g : ∀ x, P x →ₗ[R x] M x} (hg : P.HomRegOn M W g) :
    P.HomRegOn N W (fun x ↦ (f x).comp (g x)) :=
  fun _ hx _ h ↦ hf hx (hg hx h)

end HomRegOn
end ModSh

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_TopMap
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Maps of modules on spaces
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)} {T : RingSh (TopSite Z)}
  {M : ModSh R} {N : ModSh S}
variable {f : C(X, Y)} {g : C(Y, Z)}
  {φ : RingSh.Map (TopSite.map f) S R}
variable {U : Opens X} {V : Opens Y} {x : X} {W : Set X}

namespace RingSh.Map

variable (φ)

lemma regOn {s : S.Raw} {W : Set Y} (h : S.RegOn W s) :
    R.RegOn (f ⁻¹' W) (φ.rawMap s) :=
  fun _ hx ↦ φ.regAt (h hx)

end RingSh.Map

namespace ModSh

variable {P : ModSh R}

lemma homRegOn_iff_map {u : ∀ x, M x →ₗ[R x] P x} (ho : IsOpen W) :
    M.HomRegOn P W u ↔
      (M.onSet W).sheets.Map (P.onSet W).sheets (fun x ↦ u x) := by
  refine ⟨fun h ↦ h.onSet.good, ?_⟩
  intro h x hx s hs
  apply Sheets.regAt_of_pull (TopSite.val W) ⟨x,hx⟩
    (ho.isOpenMap_subtype_val.nhds_le _)
  let w : W := ⟨x, hx⟩
  have hs' : M.sheets.RegAt ((TopSite.val W) w) s := hs
  have hp := Sheets.RegAt.pull (TopSite.val W) (x := w) hs'
  exact h.regAt hp

lemma Hom.exists_extend (v : (M.onSet W).Hom (P.onSet W)) (ho : IsOpen W) :
    ∃ u : ∀ x, M x →ₗ[R x] P x, M.HomRegOn P W u ∧
      ∀ (x : W) t, u x t = v x t := by
  classical
  let u (x : X) : M x →ₗ[R x] P x :=
    if h : x ∈ W then v ⟨x,h⟩ else 0
  have e : ∀ (x : W) t, u x t = v x t := by
    rintro ⟨x,h⟩ t
    simp only [u, dite_eq_left h]
  exact ⟨u, (homRegOn_iff_map ho).mpr fun _ _ hs ↦
    (v.good hs).congr (fun _ _ ↦ (e _ _).symm), e⟩

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Frob_Units
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From schemes over a base to log families

* `LogFam.ofOver` and `ofSFT` put trivial log structures on schemes.
* `LogFam.DMap.ofOver`, `LogFam.DMap.ofSFT`, `SFT.CartNat.units` lift diagram maps.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LogFam

open LogSch

variable {S T : Scheme.{0}}

@[implicit_reducible]
def forgetOver (S : Scheme.{0}) : SFT S ⥤ Over S where
  obj X := Over.mk X.π
  map f := Over.homMk f.hom f.over
  map_id _ := Over.OverMorphism.ext rfl
  map_comp _ _ := Over.OverMorphism.ext rfl

end OAI.NumberTheory.Transcendence.LogFam
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Lisse_Near
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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

namespace Site

theorem refine_family (S : Site) {ι : Type*} [Finite ι] {U : ι → S.Obj} {p : S.pt}
    (x : ∀ i, S.ptOver (U i) p) :
    ∃ V y, ∃ f : ∀ i, V ⟶ U i, ∀ i, S.map (f i) p y = x i := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ t : Finset ι, ∃ V y, ∀ i ∈ t, ∃ f : V ⟶ U i, S.map f p y = x i by
    obtain ⟨V, y, h⟩ := h Finset.univ
    exact ⟨V, y, Classical.skolem.mp (fun i => h i (Finset.mem_univ i))⟩
  intro t
  induction t using Finset.induction with
  | empty => simpa using S.inhabited p
  | @insert i _ _ ih =>
    obtain ⟨V, y, h⟩ := ih
    obtain ⟨W, z, g, f, hg, rfl⟩ := S.refine_pair (x i) y
    refine ⟨W, z, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨g, hg⟩
    obtain ⟨k, hk⟩ := h j hj
    exact ⟨f ≫ k, by simpa⟩

end Site

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_FieldDerivation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Derivations of field extensions in characteristic zero

Shared utility (exponential papers: the right-equivariant tangent
argument). The main result `derivation_of_independent` solves arbitrarily
prescribed increments on an algebraically independent family. Conversely,
elements algebraic over that family have their increments uniquely
determined.

This file includes, with modifications (module/import changes, universe
generality, namespace, additional results), sections lines 452–489 and
547–643 of

OAI/LinearAlgebra/MatrixExponent/Rectangle/Verification/Geometry/Jacobian.lean
(openai/math, commit 231fff3d84657fd4e36282e32c099d048bbe6b68);
Apache 2.0, see LICENSE.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.FieldDerivation

/-!
# Lifting values on independent elements to dual numbers

A field of characteristic zero is formally smooth over any subfield.
It is also formally smooth over the polynomial subalgebra generated
by independent elements, since passing to its fraction field is a
localization. Consequently we can specify first-order increments
on the generators and on the coefficient field simultaneously.
-/

/-! # Independent coordinates and derivations of field extensions -/

section

variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]

/-! ## Uniqueness and converses -/

variable {y : E}

open IntermediateField

variable {s : Set E} {D D' : Derivation K E E}

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem algebraicIndependent_iff_deriv {ι : Type*} {x : ι → E} :
    AlgebraicIndependent K x ↔
      ∀ v : ι → E, ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  refine ⟨derivation_of_independent, fun h => ?_⟩
  classical
  apply algebraicIndependent_of_finite_type' (algebraMap K E).injective
  intro t _ _ i hi halg
  obtain ⟨D, hD⟩ := h fun j => if j ∈ t then 0 else 1
  have hne : D (x i) ≠ 0 := by rw [hD, ite_eq_right hi]; exact one_ne_zero
  let s := x '' t
  have his : IsAlgebraic (adjoin K s) (x i) :=
    halg.extendScalars (IsFractionRing.injective (Algebra.adjoin K s) (adjoin K s))
  apply hne
  apply deriv_zero_of_isAlgebraic_adjoin his
  rintro _ ⟨j, hj, rfl⟩
  rw [hD, ite_eq_left hj]

end

end OAI.NumberTheory.Transcendence.FieldDerivation
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Fields_Kaehler
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Differentials realize the algebraic matroid in characteristic zero

Small API for algebraic independence, algebraicity, closure, change of base
and transcendence degrees via differentials.
-/

section
noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence.Fields

open IntermediateField Set KaehlerDifferential Module

variable {F : Type*} {E : Type u} [Field F] [Field E] {ι : Type*}

section Dual

variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {x : ι → V}

theorem li_iff_dual :
    LinearIndependent F x ↔ ∀ y : ι → F, ∃ f : V →ₗ[F] F, ∀ i, f (x i) = y i := by
  classical
  refine ⟨exists_linearMap, fun h => ?_⟩
  choose f hf using fun i => h (fun j => if i = j then 1 else 0)
  exact .of_pairwise_dual_eq_zero_one x f (fun i j hij => (hf i j).trans (ite_eq_right hij))
    (fun i => (hf i i).trans (ite_eq_left rfl))

end Dual

variable [Algebra F E]
  {s t : Set E} {x : E} {a : ι → E} {K L M : IntermediateField F E}

variable [CharZero E]

open FieldDerivation in
theorem ai_iff_li_differential :
    AlgebraicIndependent F a ↔ LinearIndependent E (D F E ∘ a) := by
  rw [algebraicIndependent_iff_deriv, li_iff_dual]
  refine forall_congr' fun y => ⟨fun ⟨d, h⟩ => ?_, fun ⟨f, h⟩ => ?_⟩
  · exact ⟨d.liftKaehlerDifferential,
      fun i => (d.liftKaehlerDifferential_comp_D (a i)).trans (h i)⟩
  exact ⟨f.compDer (D F E), h⟩

open FieldDerivation in
theorem mem_dSpan : D F E x ∈ dSpan F s ↔ x ∈ (adjoin F s).acl := by
  rw [mem_acl]
  constructor
  · intro hx
    refine isAlgebraic_iff_deriv_zero.mpr fun d => ?_
    have h : ∀ y ∈ s, (d.restrictScalars F) y = 0 := fun y hy =>
      d.map_algebraMap ⟨y, subset_adjoin F s hy⟩
    have := le_ker_lift.mpr h hx
    rw [LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D] at this
    exact this
  · intro hx
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun f hf => ?_
    exact deriv_zero_of_isAlgebraic_adjoin (D := f.compDer (D F E)) hx
      (fun _ hy => (Submodule.mem_dualAnnihilator _).mp hf _ (D_mem_dSpan hy))

theorem D_eq_zero : D F E x = 0 ↔ IsAlgebraic F x := by
  rw [← Submodule.mem_bot E, ← dSpan_empty, mem_dSpan, adjoin_empty, acl_bot,
    mem_algebraicClosure_iff]

theorem dSpan_le_iff : dSpan F s ≤ dSpan F t ↔ s ⊆ (adjoin F t).acl := by
  rw [dSpan_le]
  simp only [mem_dSpan]
  rfl


theorem dSpan_eq_top : dSpan F s = ⊤ ↔ (adjoin F s).acl = ⊤ := by
  rw [eq_top_iff, eq_top_iff, ← dSpan_univ, dSpan_le_iff]
  rfl

theorem tb_iff_li_span :
    IsTranscendenceBasis F a ↔ LinearIndependent E (D F E ∘ a) ∧
      Submodule.span E (range (D F E ∘ a)) = ⊤ := by
  rw [tb_iff, ai_iff_li_differential, ← dSpan_range, dSpan_eq_top]


/-- Differential basis associated to a transcendence basis. -/
def kaehlerBasis (ha : IsTranscendenceBasis F a) : Basis ι E Ω[E⁄F] :=
  Basis.mk (tb_iff_li_span.mp ha).1 (tb_iff_li_span.mp ha).2.ge

@[simp] theorem kaehlerBasis_apply (ha : IsTranscendenceBasis F a) (i : ι) :
    kaehlerBasis ha i = D F E (a i) :=
  Basis.mk_apply ..


/-! ## Change of base -/


/-! ## Derivations -/

variable {V : Type*} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

theorem deriv_ext (ha : IsTranscendenceBasis F a)
    {d d' : Derivation F E V} (h : ∀ i, d (a i) = d' (a i)) : d = d' := by
  have he : d.liftKaehlerDifferential = d'.liftKaehlerDifferential := by
    apply (kaehlerBasis ha).ext
    simpa only [kaehlerBasis_apply, Derivation.liftKaehlerDifferential_comp_D]
  exact Derivation.ext fun x => by
    rw [← d.liftKaehlerDifferential_comp_D x, he, Derivation.liftKaehlerDifferential_comp_D]

theorem exists_derivation (ha : AlgebraicIndependent F a) (y : ι → V) :
    ∃ d : Derivation F E V, ∀ i, d (a i) = y i := by
  obtain ⟨g, hg⟩ := exists_linearMap (ai_iff_li_differential.mp ha) y
  exact ⟨g.compDer (D F E), hg⟩

theorem extend_derivation {A : Type*} [Field A] [Algebra F A] [Algebra A E] [Module A V]
    [IsScalarTower F A E] [IsScalarTower F A V] [IsScalarTower A E V]
    (d : Derivation F A V) :
    ∃ d' : Derivation F E V, d'.compAlgebraMap A = d := by
  have : CharZero A := CharZero.of_module E
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F A
  obtain ⟨d', h⟩ := exists_derivation (hs.1.map' (IsScalarTower.toAlgHom F A E).injective)
    (fun i => d i)
  exact ⟨d', deriv_ext hs h⟩

end OAI.NumberTheory.Transcendence.Fields
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Analytic_Plots
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCategory _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCoeSortType _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instFunLikeHomCarrier_1 _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Analytic.instRegAdd _root_.OAI.NumberTheory.Transcendence.Analytic.instRegInv₀Complex _root_.OAI.NumberTheory.Transcendence.Analytic.instRegMul _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

variable {k l : Reg}

export Plots (PlotAt)

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Plots X] [Plots Y] [Plots Z]

variable {f f' : X → Y} {x : X} {g : Y → Z}


variable {s t : Set X} {u : Set Y}

/-! ## Initial structures -/

/-! ## Products -/

/-! ## Standard structures on vector spaces -/

export IsSmoothModel (plotAt_smooth)
export IsHolModel (plotAt_hol)

section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

instance instIsSmoothModel : @IsSmoothModel E _ _ (Plots.ofReal E) := by
  let := Plots.ofReal E
  exact { plotAt_smooth := .rfl }

end

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]

/-! Thus `Cn` has the standard plots. A map from it to **any** space is regular
if and only if it is a plot. -/


instance instPlotsReal : Plots ℝ := Plots.induced Complex.ofReal

end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Analytic_Models
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCategory _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCoeSortType _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instFunLikeHomCarrier_1 _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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


/-! ## Algebra operations

These classes allow using e.g. `RegAt.add` uniformly for real smooth addition, complex analytic
addition, or even group laws on manifolds.
-/

variable {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {x : X}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E]
  {A : Type*} [NormedRing A] [Plots A]

variable [IsSmoothModel E] [NormedAlgebra ℝ A] [IsSmoothModel A]

instance instRegAddSmooth : RegAdd .smooth E where
  regAt_add := smoothAt_of_contDiff (contDiff_fst.add contDiff_snd)

instance instRegMulSmooth : RegMul .smooth A where
  regAt_mul := smoothAt_of_contDiff (contDiff_fst.mul contDiff_snd)

end

end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_An_Free
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Free holomorphic rings

The holomorphic subalgebra generated by a set consists of holomorphic operations
applied to tuples of generators. In particular, if the generators are small, so
is the result. This yields a classical construction of a free holomorphic ring:
take the product, in holomorphic rings, over all tests in the bottom universe; then
shrink the generated subalgebra.

Here `Free σ c` corepresents maps to holomorphic rings (in universe 0) from an
ordinary commutative ring `R`, subject to:
* centering: modulus the maximal ideal the map is a given complex point `c`;
* base compatibility: elements from `σ : S →+* R` are sent to scalars.

The last section promotes the construction to sheaves. The key is persistence of
identities of analytic expressions: a stalk-level expression, with inputs represented
by algebraic sections, also defines an element of each nearby free stalk. We show
that if two such expressions agree at the given stalk then they agree at all nearby
ones, by interpreting both in the holomorphic ring of germs of families.

This will be applied stalkwise to analytify schemes.
-/

section
noncomputable section
open Topology Filter

namespace OAI.NumberTheory.Transcendence.Analytic.HolRing

variable {S R : Type} [CommRing S] [CommRing R]

/-- An object of the category where we want an initial object. -/
structure Test (σ : S →+* R) (c : R →+* ℂ) where
  Carrier : Type
  [instCommRing : CommRing Carrier]
  [instAlgebra : Algebra ℂ Carrier]
  [instHolRing : HolRing Carrier]
  map : R →+* Carrier
  value_map (x : R) : value (map x) = c x
  base (s : S) : map (σ s) = algebraMap ℂ _ (c (σ s))

attribute [instance] Test.instCommRing Test.instAlgebra Test.instHolRing

end OAI.NumberTheory.Transcendence.Analytic.HolRing
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Analytic_PlotCat
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Analytic.instRegAdd _root_.OAI.NumberTheory.Transcendence.Analytic.instRegAddSmooth _root_.OAI.NumberTheory.Transcendence.Analytic.instRegInv₀Complex _root_.OAI.NumberTheory.Transcendence.Analytic.instRegMul _root_.OAI.NumberTheory.Transcendence.Analytic.instRegMulSmooth _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

namespace PlotCat
variable {k l : Reg}

variable {X Y Z : PlotCat.{u} k}

instance instFaithfulTopCatForgetTop : (forgetTop k).Faithful where
  map_injective h := by
    ext x
    exact ConcreteCategory.congr_hom h x

instance instFaithfulOfLE (le : l ≤ k) : (ofLE le).Faithful where
  map_injective h := by
    ext x
    exact DFunLike.congr_fun h x

end PlotCat
end OAI.NumberTheory.Transcendence.Analytic
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

namespace Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}

variable {i j k : ℤ}

lemma Bdry.exists_d_eq {x : X.E j} (hx : X.Bdry x) (h : i + 1 = j) : ∃ y, X.d h y = x :=
  (bdry_iff h x).mp hx

end Cx
end OAI.NumberTheory.Transcendence

end

section
noncomputable section

open CategoryTheory
universe u v w u'

namespace OAI.NumberTheory.Transcendence.Cx

/-!
Implementation trick: keep H mostly opaque, for efficiency across many
layers of nested objects, but ensure `n •` with n : ℤ is definitionally
action by `n • id` (to avoid Module ℤ diamonds later).
The HCore names are internal.
-/
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Limit_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

variable {I} [Stages I]

instance instNeBotStages : (stages I).NeBot :=
  hasBasis_stages.neBot_iff.mpr fun _ => Set.nonempty_Ici

lemma eventually_ge_stages {i : I} (hi : i ≠ ⊤) : ∀ᶠ j in stages I, i ≤ j :=
  eventually_stages.mpr ⟨i, hi, fun _ => id⟩

end Stages

lemma Stages.of (I : Type*) [Preorder I] [OrderTop I] (h : ∃ i : I, i ≠ ⊤)
    (d : ∀ i : I, i ≠ ⊤ → ∀ j, j ≠ ⊤ → ∃ k ≠ ⊤, i ≤ k ∧ j ≤ k) :
    Stages I where
  nonempty := ⟨⟨_, h.choose_spec⟩⟩
  directed := ⟨fun i j ↦ by
    obtain ⟨k, hk, h⟩ := d i i.2 j j.2
    exact ⟨⟨k, hk⟩, h⟩⟩

section
variable {I : Type*} [Preorder I] [Nonempty I] [IsDirectedOrder I]

instance instStagesWithTop : Stages (WithTop I) := by
  let a : I := Classical.ofNonempty
  refine .of _ ⟨↑a, WithTop.coe_ne_top⟩ ?_
  intro i hi j hj
  obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
  obtain ⟨j, rfl⟩ := WithTop.ne_top_iff_exists.mp hj
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  exact ⟨↑k, WithTop.coe_ne_top, WithTop.coe_le_coe.mpr hik, WithTop.coe_le_coe.mpr hjk⟩

end

variable {I J : Type u} [Preorder I] [Preorder J]

namespace Tower

variable (X Y : Tower I) {Z : Tower I}

variable [OrderTop I]

/-- Restricted to stages, as a functor. -/
abbrev diagram : (Stage I)ᵒᵖ ⥤ Scheme.{u} where
  obj i := X.obj i.unop
  map f := X.map (leOfHom f.unop)
  map_id _ := X.map_refl _
  map_comp _ _ := (X.map_comp ..).symm

/-- The evident cone from the apex. -/
abbrev cone : Cone X.diagram where
  pt := X.obj ⊤
  π := {
    app := fun _ => X.map le_top
    naturality := fun _ _ _ => (Category.id_comp _).trans (X.map_comp ..).symm
  }

/-- The apex is the limit of the stages. -/
def Limiting : Prop := Nonempty (IsLimit X.cone)

/-- A tower is good if all its schemes are qcqs, all transition maps are affine, and
the apex is the limit over stages. -/
class Good : Prop where
  qc (i : I) : CompactSpace (X.obj i)
  qs (i : I) : QuasiSeparatedSpace (X.obj i)
  affine {i j : I} (h : i ≤ j) : IsAffineHom (X.map h)
  limiting : X.Limiting

attribute [instance] Good.qc Good.qs Good.affine

lemma limiting [X.Good] : X.Limiting := Good.limiting

noncomputable def isLimit [X.Good] : IsLimit X.cone := Classical.choice X.limiting

end Tower

/-- Compatibility with approximation. For cartesian fp maps of good towers,
if P holds for the map at the apex, it holds eventually. -/
class Spreads (P : MorphismProperty Scheme.{u}) : Prop where
  eventually {I : Type u} [Preorder I] [OrderTop I] [Stages I]
      {X Y : Tower I} [X.Good] [Y.Good] {f : ∀ i, X.obj i ⟶ Y.obj i}
      (hf : X.Cartesian Y f) (hlfp : ∀ i, LocallyOfFinitePresentation (f i))
      (hp : P (f ⊤)) :
    ∀ᶠ i in stages I, P (f i)

lemma Tower.Cartesian.spread [OrderTop I] [Stages I] {X Y : Tower I} [X.Good] [Y.Good]
    {f : ∀ i, X.obj i ⟶ Y.obj i} (hf : X.Cartesian Y f)
    (P : MorphismProperty Scheme.{u}) [Spreads P]
    (hlfp : ∀ i, LocallyOfFinitePresentation (f i)) (hp : P (f ⊤)) :
    ∀ᶠ i in stages I, P (f i) :=
  Spreads.eventually hf hlfp hp

instance instSpreadsMinMorphismPropertyScheme (P Q : MorphismProperty Scheme.{u}) [Spreads P] [Spreads Q] :
    Spreads (P ⊓ Q) where
  eventually hf hl hp := (hf.spread P hl hp.1).and (hf.spread Q hl hp.2)

instance instSpreadsQuasiCompact : Spreads @QuasiCompact where
  eventually _ _ _ := .of_forall fun _ => inferInstance

instance instSpreadsQuasiSeparated : Spreads @QuasiSeparated where
  eventually _ _ _ := .of_forall fun _ => inferInstance

instance instSpreadsLocallyOfFinitePresentation : Spreads @LocallyOfFinitePresentation where
  eventually _ hl _ := .of_forall hl

instance instSpreadsLocallyOfFiniteType : Spreads @LocallyOfFiniteType where
  eventually _ _ _ := .of_forall fun _ => inferInstance

instance instSpreadsIsFP : Spreads @IsFP where
  eventually _ _ _ := .of_forall fun _ => .mk

/-- Every finitely presented scheme over the limit descends. -/
class Approximation : Prop where
  descends {I : Type u} [Preorder I] [OrderTop I] [Stages I]
    (S : Tower I) [S.Good] {X : Scheme.{u}} (f : X ⟶ S.obj ⊤) [IsFP f] :
    ∀ᶠ i in stages I, ∃ (Y : Scheme.{u}) (g : Y ⟶ S.obj i) (a : X ⟶ Y),
      IsFP g ∧ IsPullback a f g (S.map le_top)

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Limit_Base
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Good towers: reindexing, cartesian change, morphism descent -/

section
noncomputable section
open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.Tower
universe u
variable {I J : Type u} [Preorder I] [Preorder J] [OrderTop I] [OrderTop J]

variable (X : Tower I)

lemma limiting_reindex_iff [Stages J]
    (r : J → I) (hr : Monotone r) (ht : r ⊤ = ⊤) (hne : ∀ j, j ≠ ⊤ → r j ≠ ⊤)
    (hcf : ∀ i, i ≠ ⊤ → ∃ j ≠ ⊤, i ≤ r j) :
    (X.reindex r hr).Limiting ↔ X.Limiting := by
  let r' : Stage J → Stage I := fun j => ⟨r j, hne _ j.2⟩
  have hm : Monotone r' := fun _ _ h => hr h
  have : hm.functor.Final := by
    refine hm.final_functor_iff.mpr fun i => ?_
    obtain ⟨j, hj, h⟩ := hcf i i.2
    exact ⟨⟨j, hj⟩, h⟩
  let e : X.obj (r ⊤) ≅ X.obj ⊤ := {
    hom := X.map ht.ge
    inv := X.map le_top
    hom_inv_id := by simp
    inv_hom_id := by simp
  }
  let ie : (X.reindex r hr).cone ≅ X.cone.whisker hm.functor.op :=
    Cone.ext e (fun _ => (X.map_comp ..).symm)
  unfold Limiting
  exact ((IsLimit.equivIsoLimit ie).trans
    (Functor.Initial.isLimitWhiskerEquiv _ _)).nonempty_congr

lemma good_reindex [X.Good] [Stages J]
    (r : J → I) (hr : Monotone r) (ht : r ⊤ = ⊤) (hne : ∀ j, j ≠ ⊤ → r j ≠ ⊤)
    (hcf : ∀ i, i ≠ ⊤ → ∃ j ≠ ⊤, i ≤ r j) :
    (X.reindex r hr).Good where
  qc j := Good.qc (X := X) (r j)
  qs j := Good.qs (X := X) (r j)
  affine h := Good.affine (X := X) (hr h)
  limiting := (X.limiting_reindex_iff r hr ht hne hcf).mpr X.limiting

section

variable {i : I}

namespace After
variable {hi : i ≠ ⊤}

variable [Stages I]

instance instStages : Stages (After hi) := by
  refine .of _ ⟨⊥, bot_ne⟩ fun a ha b hb => ?_
  obtain ⟨c, hc, hac, hbc⟩ := exists_stage_ge_ge (ne ha) (ne hb)
  exact ⟨⟨c, a.le.trans hac⟩, fun h => hc (congrArg val h), hac, hbc⟩

lemma cofinal (j : I) (hj : j ≠ ⊤) : ∃ a : After hi, a ≠ ⊤ ∧ j ≤ a.val := by
  obtain ⟨c, hc, hic, hjc⟩ := exists_stage_ge_ge hi hj
  exact ⟨⟨c, hic⟩, fun h => hc (congrArg val h), hjc⟩

end After

lemma eventually_after [Stages I] (hi : i ≠ ⊤) {p : I → Prop} :
    (∀ᶠ j in stages I, p j) ↔ (∀ᶠ a in stages (After hi), p a.val) := by
  rw [eventually_stages, eventually_stages]
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨a, ha, hja⟩ := After.cofinal (hi := hi) j hj
    exact ⟨a, ha, fun _ hab => h _ (hja.trans hab)⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a.val, After.ne ha, fun j haj => h ⟨j, a.le.trans haj⟩ haj⟩

/-- Restrict to a tail. -/
@[implicit_reducible] def after (hi : i ≠ ⊤) : Tower (After hi) :=
  X.reindex After.val After.mono

@[simp] lemma after_obj (hi : i ≠ ⊤) (a : After hi) :
    (X.after hi).obj a = X.obj a.val := rfl

@[simp] lemma after_map (hi : i ≠ ⊤) {a b : After hi} (h : a ≤ b) :
    (X.after hi).map h = X.map (After.mono h) := rfl

instance instGoodAfterAfterOfStages [Stages I] [X.Good] (hi : i ≠ ⊤) : (X.after hi).Good :=
  X.good_reindex _ _ rfl (fun _ => After.ne) After.cofinal

variable {X} {Y : Tower I} {f : ∀ j, X.obj j ⟶ Y.obj j}

lemma Natural.after (hf : X.Natural Y f) (hi : i ≠ ⊤) :
    (X.after hi).Natural (Y.after hi) (fun a => f a.val) :=
  hf.reindex _ _

lemma Cartesian.after (hf : X.Cartesian Y f) (hi : i ≠ ⊤) :
    (X.after hi).Cartesian (Y.after hi) (fun a => f a.val) :=
  hf.reindex _ _

end

section
variable {X}

lemma Limiting.exists_lift (hx : X.Limiting) {W : Scheme.{u}}
    (a : ∀ i : Stage I, W ⟶ X.obj i)
    (ha : ∀ i j : Stage I, ∀ h : i.val ≤ j.val, a j ≫ X.map h = a i) :
    ∃ f : W ⟶ X.obj ⊤, ∀ i, f ≫ X.map le_top = a i := by
  let c : Cone X.diagram := {
    pt := W
    π := {
      app := fun i => a i.unop
      naturality := fun _ _ _ => (Category.id_comp _).trans (ha ..).symm
    }
  }
  obtain ⟨l⟩ := hx
  exact ⟨l.lift c, fun i => l.fac c (.op i)⟩

lemma Limiting.hom_ext (hx : X.Limiting) {W : Scheme.{u}} {f g : W ⟶ X.obj ⊤}
    (h : ∀ i : Stage I, f ≫ X.map (le_top (a := i.val)) = g ≫ X.map le_top) :
    f = g :=
  (Classical.choice hx).hom_ext fun i => h i.unop

lemma Limiting.mk
    (lift : ∀ (W : Scheme.{u}) (a : ∀ i : Stage I, W ⟶ X.obj i),
      (∀ i j : Stage I, ∀ h : i.val ≤ j.val, a j ≫ X.map h = a i) →
      ∃ f : W ⟶ X.obj ⊤, ∀ i, f ≫ X.map le_top = a i)
    (uniq : ∀ (W : Scheme.{u}) (f g : W ⟶ X.obj ⊤),
      (∀ i : Stage I, f ≫ X.map (le_top (a := i.val)) = g ≫ X.map le_top) → f = g) :
    X.Limiting := by
  have hl (c : Cone X.diagram) : ∃ f : c.pt ⟶ X.cone.pt,
      ∀ i, f ≫ X.cone.π.app i = c.π.app i := by
    obtain ⟨f, hf⟩ := lift _ (fun i => c.π.app (.op i)) fun i j h =>
      c.w (homOfLE (show i ≤ j from h)).op
    exact ⟨f, fun i => hf i.unop⟩
  choose f hf using hl
  refine ⟨.mk f hf fun c g hg => uniq _ _ _ fun i => ?_⟩
  exact (hg (.op i)).trans (hf c (.op i)).symm

end

variable [Stages I]

lemma const_of_le {A : Type*} (a : Stage I → A)
    (h : ∀ i j, i ≤ j → a i = a j) (i j : Stage I) : a i = a j := by
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  exact (h _ _ hi).trans (h _ _ hj).symm

section
variable {X} {Y : Tower I} {f : ∀ i, X.obj i ⟶ Y.obj i}

/-- Cartesian change of limit. -/
lemma Cartesian.limiting (hf : X.Cartesian Y f) (hy : Y.Limiting) :
    X.Limiting := by
  let i₀ : Stage I := Classical.ofNonempty
  apply Limiting.mk
  · intro W a ha
    obtain ⟨b, hb⟩ := hy.exists_lift (fun i => a i ≫ f i) (by
      intro i j h
      rw [Category.assoc, ← hf.w h, ← Category.assoc, ha i j])
    choose x hx hx' using fun i => (hf le_top).exists_lift _ _ (hb i).symm
    have eq (i j : Stage I) (h : i.val ≤ j.val) : x i = x j := by
      apply (hf (le_top (a := i.val))).hom_ext
      · rw [hx i, ← ha i j h, ← hx j, Category.assoc, map_comp]
      · rw [hx' i, hx' j]
    exact ⟨x i₀, fun i => by rw [const_of_le x eq i₀ i, hx i]⟩
  · intro W a b h
    apply (hf le_top).hom_ext (h i₀)
    apply hy.hom_ext
    intro i
    rw [Category.assoc, Category.assoc, ← hf.w le_top, ← Category.assoc, ← Category.assoc, h i]

lemma Cartesian.good_of_qcqs (hf : X.Cartesian Y f) [Y.Good]
    (qc : ∀ i, QuasiCompact (f i)) (qs : ∀ i, QuasiSeparated (f i)) :
    X.Good where
  qc i := (quasiCompact_iff_compactSpace (f i)).mp (qc i)
  qs i := quasiSeparatedSpace_of_quasiSeparated (f i)
  affine h := MorphismProperty.of_isPullback (P := @IsAffineHom) (hf h).flip inferInstance
  limiting := hf.limiting Y.limiting

lemma Cartesian.good (hf : X.Cartesian Y f) [Y.Good]
    (hfp : ∀ i, IsFP (f i)) : X.Good :=
  hf.good_of_qcqs (fun _ => inferInstance) fun _ => inferInstance

end

section FixedTarget
variable [X.Good] {Y Z : Scheme.{u}} {i : I}

abbrev afterBase (hi : i ≠ ⊤) (a : X.obj i ⟶ Z) :
    (X.after hi).diagram ⟶ (Functor.const _).obj Z where
  app j := X.map j.unop.val.le ≫ a
  naturality _ _ _ := (X.map_comp_assoc ..).trans (Category.comp_id _).symm

lemma eventually_map_eq (hi : i ≠ ⊤)
    (f : Y ⟶ Z) [LocallyOfFiniteType f]
    {a b : X.obj i ⟶ Y} (h : a ≫ f = b ≫ f)
    (e : X.map le_top ≫ a = X.map le_top ≫ b) :
    ∀ᶠ j in stages I, ∃ hij : i ≤ j, X.map hij ≫ a = X.map hij ≫ b := by
  have ha : X.map (le_refl i) ≫ a ≫ f = a ≫ f := by simp
  obtain ⟨j, g, ej⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    _ (X.afterBase hi (a ≫ f)) f _ (X.after hi).isLimit
    (i := .op ⟨⊥, After.bot_ne⟩) a b ha (ha.trans h) e
  have hij := j.unop.val.le
  change X.map hij ≫ a = X.map hij ≫ b at ej
  filter_upwards [eventually_ge_stages (After.ne j.unop.property)] with k hjk
  refine ⟨hij.trans hjk, ?_⟩
  rw [← X.map_comp hij hjk, Category.assoc, ej, Category.assoc]

lemma descends_map (hi : i ≠ ⊤)
    (f : Y ⟶ Z) [LocallyOfFinitePresentation f]
    (a : X.obj i ⟶ Z) (b : X.obj ⊤ ⟶ Y) (h : b ≫ f = X.map le_top ≫ a) :
    ∀ᶠ j in stages I, ∃ hij : i ≤ j, ∃ g : X.obj j ⟶ Y,
      X.map le_top ≫ g = b ∧ g ≫ f = X.map hij ≫ a := by
  obtain ⟨j, g, hg, he⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    _ (X.afterBase hi a) f _ (X.after hi).isLimit b (by
      apply NatTrans.ext
      funext k
      exact (X.map_comp_assoc k.unop.val.le le_top a).trans h.symm)
  let g' : X.obj j.unop.val.val ⟶ Y := g
  have hij := j.unop.val.le
  change X.map le_top ≫ g' = b at hg
  change g' ≫ f = X.map hij ≫ a at he
  filter_upwards [eventually_ge_stages (After.ne j.unop.property)] with k hjk
  exact ⟨hij.trans hjk, X.map hjk ≫ g', by rw [map_comp_assoc, hg],
    by rw [Category.assoc, he, map_comp_assoc]⟩

end FixedTarget

section Relative
variable {X} {Y Z : Tower I} {f : ∀ i, Y.obj i ⟶ Z.obj i}
variable {a : ∀ i, X.obj i ⟶ Z.obj i}

lemma Cartesian.eventually_eq (hf : Y.Cartesian Z f) [X.Good]
    (hlft : ∀ i, LocallyOfFiniteType (f i))
    {g g' : ∀ i, X.obj i ⟶ Y.obj i}
    (hg : X.Natural Y g) (hg' : X.Natural Y g')
    (h : ∀ i, g i ≫ f i = g' i ≫ f i)
    (e : g ⊤ = g' ⊤) :
    ∀ᶠ i in stages I, g i = g' i := by
  obtain ⟨i, hi⟩ := exists_stage I
  have ei : X.map le_top ≫ g i = X.map le_top ≫ g' i := by
    rw [hg le_top, hg' le_top, e]
  filter_upwards [X.eventually_map_eq hi (f i) (h i) ei] with j hj
  obtain ⟨hij, hij'⟩ := hj
  exact (hf hij).hom_ext (by rw [← hg hij, ← hg' hij, hij']) (h j)

lemma Cartesian.descends (hf : Y.Cartesian Z f) [X.Good]
    (hlfp : ∀ i, LocallyOfFinitePresentation (f i))
    (ha : X.Natural Z a) (b : X.obj ⊤ ⟶ Y.obj ⊤)
    (h : b ≫ f ⊤ = a ⊤) :
    ∀ᶠ i in stages I, ∃ g : X.obj i ⟶ Y.obj i,
      g ≫ f i = a i ∧ X.map le_top ≫ g = b ≫ Y.map le_top := by
  obtain ⟨i, hi⟩ := exists_stage I
  have e : (b ≫ Y.map le_top) ≫ f i = X.map le_top ≫ a i := by
    rw [Category.assoc, hf.w, ← Category.assoc, h, ha le_top]
  filter_upwards [X.descends_map hi (f i) (a i) _ e] with j hj
  obtain ⟨hij, g, hg, hg'⟩ := hj
  obtain ⟨l, hl, hl'⟩ := (hf hij).exists_lift g _ (hg'.trans (ha hij))
  refine ⟨l, hl', (hf hij).hom_ext ?_ ?_⟩
  · rw [Category.assoc, hl, hg, Category.assoc, map_comp]
  · rw [Category.assoc, hl', ha le_top, Category.assoc, hf.w, ← Category.assoc, h]

omit [Stages I] [OrderTop I] in
lemma Cartesian.extend (hf : Y.Cartesian Z f) [OrderBot I]
    (ha : X.Natural Z a) (b : X.obj ⊥ ⟶ Y.obj ⊥) (h : b ≫ f ⊥ = a ⊥) :
    ∃ g, X.Natural Y g ∧ (∀ i, g i ≫ f i = a i) ∧ g ⊥ = b := by
  choose g hg hg' using fun i => (hf bot_le).exists_lift (X.map bot_le ≫ b) (a i)
    (by rw [Category.assoc, h, ha bot_le])
  refine ⟨g, ?_, hg', by simpa using hg ⊥⟩
  intro i j hij
  apply (hf (bot_le (a := i))).hom_ext
  · rw [Category.assoc, hg, map_comp_assoc, Category.assoc, map_comp, hg]
  · rw [Category.assoc, hg', ha hij, Category.assoc, hf.w, ← Category.assoc, hg']

omit [Stages I] in
lemma Cartesian.extend_top (hf : Y.Cartesian Z f) [OrderBot I]
    (ha : X.Natural Z a) (b : X.obj ⊤ ⟶ Y.obj ⊤) (h : b ≫ f ⊤ = a ⊤)
    (hl : ∃ l : X.obj ⊥ ⟶ Y.obj ⊥,
      l ≫ f ⊥ = a ⊥ ∧ X.map le_top ≫ l = b ≫ Y.map le_top) :
    ∃ g, X.Natural Y g ∧ (∀ i, g i ≫ f i = a i) ∧ g ⊤ = b := by
  obtain ⟨l, hl, e⟩ := hl
  obtain ⟨g, hg, hg', he⟩ := hf.extend ha l hl
  exact ⟨g, hg, hg', (hf (le_top (a := ⊥))).hom_ext
    (by rw [← hg le_top, he, e]) ((hg' _).trans h.symm)⟩

lemma Cartesian.descends_natural (hf : Y.Cartesian Z f) [X.Good]
    (hlfp : ∀ i, LocallyOfFinitePresentation (f i))
    (ha : X.Natural Z a) (b : X.obj ⊤ ⟶ Y.obj ⊤)
    (h : b ≫ f ⊤ = a ⊤) :
    ∀ᶠ i in stages I, ∀ hi : i ≠ ⊤,
      ∃ g, (X.after hi).Natural (Y.after hi) g ∧
        (∀ j, g j ≫ f j.val = a j.val) ∧ g ⊤ = b := by
  filter_upwards [hf.descends hlfp ha b h] with i hi' hi
  exact (hf.after hi).extend_top (ha.after hi) b h hi'

end Relative

section Pullback
omit [OrderTop I] [Stages I]

variable {X} {Y S : Tower I}
  {f : ∀ i, X.obj i ⟶ S.obj i} {g : ∀ i, Y.obj i ⟶ S.obj i}

lemma Cartesian.of_isPullback (hf : X.Cartesian S f) (hg : Y.Natural S g)
    {W : Tower I} {a : ∀ i, W.obj i ⟶ X.obj i} {b : ∀ i, W.obj i ⟶ Y.obj i}
    (ha : W.Natural X a) (hb : W.Natural Y b)
    (sq : ∀ i, IsPullback (a i) (b i) (f i) (g i)) :
    W.Cartesian Y b := by
  intro i j h
  refine IsPullback.of_right ?_ (hb h) (sq i)
  rw [ha h, hg h]
  exact (sq j).paste_horiz (hf h)

section
variable (hf : X.Natural S f) (hg : Y.Natural S g)
  {W : I → Scheme.{u}} {a : ∀ i, W i ⟶ X.obj i} {b : ∀ i, W i ⟶ Y.obj i}
  (sq : ∀ i, IsPullback (a i) (b i) (f i) (g i))

include hf hg sq

def pbMap {i j : I} (h : i ≤ j) : W j ⟶ W i :=
  (sq i).lift (a j ≫ X.map h) (b j ≫ Y.map h) (by
    rw [Category.assoc, hf h, (sq j).w_assoc, ← hg h, Category.assoc])

@[reassoc] lemma pbMap_fst {i j : I} (h : i ≤ j) :
    pbMap hf hg sq h ≫ a i = a j ≫ X.map h := (sq i).lift_fst ..

@[reassoc] lemma pbMap_snd {i j : I} (h : i ≤ j) :
    pbMap hf hg sq h ≫ b i = b j ≫ Y.map h := (sq i).lift_snd ..

/-- Make a tower of chosen pullbacks. -/
@[implicit_reducible] def ofPullback : Tower I where
  obj := W
  map := pbMap hf hg sq
  map_refl i := by apply (sq i).hom_ext <;> simp [pbMap_fst, pbMap_snd]
  map_comp {i j k} _ _ := by
    apply (sq i).hom_ext
    · rw [Category.assoc, pbMap_fst, pbMap_fst_assoc, map_comp, pbMap_fst]
    · rw [Category.assoc, pbMap_snd, pbMap_snd_assoc, map_comp, pbMap_snd]

lemma ofPullback_fst : (ofPullback hf hg sq).Natural X a :=
  fun _ _ h => pbMap_fst hf hg sq h

lemma ofPullback_snd : (ofPullback hf hg sq).Natural Y b :=
  fun _ _ h => pbMap_snd hf hg sq h

omit hf in
lemma Cartesian.ofPullback (hc : X.Cartesian S f) :
    (ofPullback hc.natural hg sq).Cartesian Y b :=
  hc.of_isPullback hg (ofPullback_fst ..) (ofPullback_snd ..) sq

end

variable (hf : X.Natural S f) (hg : Y.Natural S g)

/-- Tower of pullbacks. -/
@[implicit_reducible] def pb : Tower I :=
  ofPullback hf hg (fun _ => IsPullback.of_hasPullback _ _)

lemma natural_pb_fst : (pb hf hg).Natural X (fun i => pullback.fst (f i) (g i)) :=
  ofPullback_fst ..

lemma natural_pb_snd : (pb hf hg).Natural Y (fun i => pullback.snd (f i) (g i)) :=
  ofPullback_snd ..

lemma Cartesian.pb_fst (hc : Y.Cartesian S g) :
    (pb hf hc.natural).Cartesian X (fun i => pullback.fst (f i) (g i)) :=
  hc.of_isPullback hf (natural_pb_snd ..) (natural_pb_fst ..)
    fun _ => (IsPullback.of_hasPullback _ _).flip

end Pullback

omit [OrderTop I] [Stages I] in
lemma cartesian_const {A B : Scheme.{u}} (f : A ⟶ B) :
    (const I A).Cartesian (const I B) (fun _ => f) := by
  intro i j h
  simp only [const_obj, const_map]
  exact .of_horiz_isIso ⟨by simp⟩

omit [OrderTop I] [Stages I] in
lemma natural_bot [OrderBot I] :
    X.Natural (const I (X.obj ⊥)) (fun _ => X.map bot_le) := by
  intro i j h
  simp

end OAI.NumberTheory.Transcendence.Spread.Tower
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Limit_BasicFacts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic approximation theorems: interface -/

section
noncomputable section

open CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Spread
universe u

/-- Package of approximation theorems. -/
class BasicFacts : Prop extends Approximation.{u} where
  iso : Spreads (MorphismProperty.isomorphisms Scheme.{u})
  mono : Spreads (MorphismProperty.monomorphisms Scheme.{u})
  affine : Spreads @IsAffineHom.{u}
  separated : Spreads @IsSeparated.{u}
  openImm : Spreads @IsOpenImmersion.{u}
  closedImm : Spreads @IsClosedImmersion.{u}
  immersion : Spreads @IsImmersion.{u}
  surjective : Spreads @Surjective.{u}
  formallyUnramified : Spreads @FormallyUnramified.{u}
  smooth : Spreads @Smooth.{u}
  etale : Spreads @Etale.{u}

namespace BasicFacts

attribute [instance] iso mono affine separated openImm closedImm immersion surjective
  formallyUnramified smooth etale

instance instSpreadsIsIsoScheme [BasicFacts.{u}] : Spreads (@IsIso Scheme.{u} _) := iso

instance instSpreadsMonoScheme [BasicFacts.{u}] : Spreads (@Mono Scheme.{u} _) := mono

end BasicFacts

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Limit_Rings
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct limits of rings and corresponding towers -/

section
noncomputable section
open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread
universe u
variable {I J : Type u} [Preorder I] [Preorder J]

namespace RingTower

variable (R : RingTower I)

/-- Corresponding tower of spectra. -/
@[implicit_reducible] def spec : Tower I where
  obj i := Spec (R.obj i)
  map h := Spec.map (R.map h)
  map_refl _ := by simp
  map_comp _ _ := by rw [← Spec.map_comp, map_comp]

@[simp] lemma spec_obj (i : I) : R.spec.obj i = Spec (R.obj i) := rfl

@[simp] lemma spec_map {i j : I} (h : i ≤ j) : R.spec.map h = Spec.map (R.map h) := rfl

instance instIsAffineObjSpec (i : I) : IsAffine (R.spec.obj i) := by rw [spec_obj]; infer_instance

variable [OrderTop I]

/-- Elementwise conditions for colimit at apex. -/
class Good : Prop where
  surj (x : R.obj ⊤) : ∃ i ≠ ⊤, ∃ a : R.obj i, R.map le_top a = x
  inj {i : I} (hi : i ≠ ⊤) (a b : R.obj i)
    (h : R.map le_top a = R.map le_top b) :
    ∃ j ≠ ⊤, ∃ hij : i ≤ j, R.map hij a = R.map hij b

abbrev diagram : Stage I ⥤ CommRingCat where
  obj i := R.obj i
  map f := R.map (leOfHom f)
  map_id _ := R.map_refl _
  map_comp _ _ := (R.map_comp ..).symm

abbrev cocone : Cocone R.diagram where
  pt := R.obj ⊤
  ι := {
    app := fun _ => R.map le_top
    naturality := fun _ _ _ => (R.map_comp ..).trans (Category.comp_id _).symm
  }

variable [Stages I]

lemma good_iff : R.Good ↔ Nonempty (IsColimit R.cocone) := by
  constructor
  · intro h
    have := reflectsColimit_of_reflectsIsomorphisms R.diagram (forget _)
    refine ⟨isColimitOfReflects (forget _) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)⟩
    · intro x
      obtain ⟨i, hi, a, ha⟩ := Good.surj (R := R) x
      exact ⟨⟨i, hi⟩, a, ha.symm⟩
    · intro i a b e
      obtain ⟨j, hj, hij, ej⟩ := Good.inj (R := R) i.2 a b e
      exact ⟨⟨j, hj⟩, homOfLE hij, ej⟩
  · rintro ⟨h⟩
    let h' := isColimitOfPreserves (forget _) h
    constructor
    · intro x
      obtain ⟨i, a, e⟩ := Types.jointly_surjective_of_isColimit h' x
      exact ⟨i, i.2, a, e⟩
    · intro i hi a b e
      obtain ⟨j, f, ej⟩ :=
        (Types.FilteredColimit.isColimit_eq_iff' h' (i := ⟨i, hi⟩) a b).mp e
      exact ⟨j, j.2, leOfHom f, ej⟩

instance instGoodSpecOfGood [R.Good] : R.spec.Good where
  qc _ := inferInstance
  qs _ := inferInstance
  affine _ := inferInstance
  limiting := by
    obtain ⟨h⟩ := R.good_iff.mp inferInstance
    exact ⟨isLimitOfPreserves Scheme.Spec h.op⟩

omit [Stages I] [OrderTop I] in
@[implicit_reducible] def reindex (r : J → I) (hr : Monotone r) : RingTower J where
  obj j := R.obj (r j)
  map h := R.map (hr h)
  map_refl _ := R.map_refl _
  map_comp _ _ := R.map_comp _ _

end RingTower

namespace Tower

variable (X : Tower I)

/-- Ring tower of global sections. -/
@[implicit_reducible] def gamma : RingTower I where
  obj i := Γ(X.obj i, ⊤)
  map h := (X.map h).appTop
  map_refl _ := by simp
  map_comp _ _ := by rw [← Scheme.Hom.comp_appTop, X.map_comp]

@[simp] lemma gamma_obj (i : I) : X.gamma.obj i = Γ(X.obj i, ⊤) := rfl
@[simp] lemma gamma_map {i j : I} (h : i ≤ j) :
    X.gamma.map h = (X.map h).appTop := rfl

instance instGoodGammaOfStagesOfGood [OrderTop I] [Stages I] [X.Good] : X.gamma.Good where
  surj x := by
    obtain ⟨i, a, h⟩ := exists_appTop_π_eq_of_isLimit _ _ X.isLimit x
    exact ⟨_, i.unop.2, a, h.symm⟩
  inj {i} hi a b h := by
    obtain ⟨j, f, e⟩ := exists_appTop_map_eq_zero_of_isLimit _ _ X.isLimit
      (i := .op ⟨i, hi⟩) (a - b) (by rw [map_sub]; exact sub_eq_zero.mpr h)
    rw [map_sub] at e
    exact ⟨_, j.unop.2, leOfHom f.unop, sub_eq_zero.mp e⟩

end Tower

namespace RingTower

section
variable (R : RingTower I) {A : CommRingCat.{u}} (φ : ∀ i, R.obj i ⟶ A)

@[implicit_reducible] def withTopObj (A : CommRingCat.{u}) : WithTop I → CommRingCat.{u} :=
  WithTop.recTopCoe A R.obj

def withTopMap : ∀ i j, i ≤ j → (R.withTopObj A i ⟶ R.withTopObj A j) :=
  WithTop.recTopCoe
    (WithTop.recTopCoe (fun _ => 𝟙 A) (fun j h => (WithTop.not_top_le_coe j h).elim))
    (fun i => WithTop.recTopCoe (fun _ => φ i) (fun _ h => R.map (WithTop.coe_le_coe.mp h)))

variable (hφ : ∀ i j (h : i ≤ j), R.map h ≫ φ j = φ i)

/-- Adjoin apex. -/
@[implicit_reducible] def withTop : RingTower (WithTop I) where
  obj := R.withTopObj A
  map := R.withTopMap φ _ _
  map_refl i := by
    cases i using WithTop.recTopCoe
    · rfl
    · exact R.map_refl _
  map_comp {i j k} hij hjk := by
    cases j using WithTop.recTopCoe with
    | top =>
      cases k using WithTop.recTopCoe with
      | top => exact Category.comp_id _
      | coe k => exact (WithTop.not_top_le_coe k hjk).elim
    | coe j =>
      cases i using WithTop.recTopCoe with
      | top => exact (WithTop.not_top_le_coe j hij).elim
      | coe i =>
        cases k using WithTop.recTopCoe with
        | top => exact hφ i j (WithTop.coe_le_coe.mp hij)
        | coe k => exact R.map_comp (WithTop.coe_le_coe.mp hij) (WithTop.coe_le_coe.mp hjk)

@[simp] lemma withTop_obj_top : (R.withTop φ hφ).obj ⊤ = A := rfl
@[simp] lemma withTop_obj_coe (i : I) : (R.withTop φ hφ).obj (↑i) = R.obj i := rfl

@[simp] lemma withTop_map_top (i : I) :
    (R.withTop φ hφ).map (i := ↑i) le_top = φ i := rfl

@[simp] lemma withTop_map_coe {i j : I} (h : (↑i : WithTop I) ≤ ↑j) :
    (R.withTop φ hφ).map h = R.map (WithTop.coe_le_coe.mp h) := rfl

lemma good_withTop
    (surj : ∀ x : A, ∃ i a, φ i a = x)
    (inj : ∀ i a b, φ i a = φ i b → ∃ j, ∃ h : i ≤ j, R.map h a = R.map h b) :
    (R.withTop φ hφ).Good where
  surj x := by
    obtain ⟨i, a, e⟩ := surj x
    exact ⟨↑i, WithTop.coe_ne_top, a, e⟩
  inj {i} hi := by
    obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    intro a b e
    obtain ⟨j, h, e'⟩ := inj i a b e
    exact ⟨↑j, WithTop.coe_ne_top, WithTop.coe_le_coe.mpr h, e'⟩

end

section
variable {A : Type u} [CommRing A] {B : Type*} [SetLike B A] [SubringClass B A]
  [Preorder B] [IsConcreteLE B A]
  (s : I → B) (hs : Monotone s)

@[implicit_reducible] def subrings : RingTower I where
  obj i := CommRingCat.of (s i)
  map {i j} h := CommRingCat.ofHom ((SubringClass.subtype (s i)).codRestrict (s j)
    (fun x => SetLike.coe_subset_coe.mpr (hs h) x.2))
  map_refl _ := rfl
  map_comp _ _ := rfl

/-- Tower for an increasing system of subrings. Uses the commutative ring instance
from `SubringClass`; for e.g. subalgebras check defeq at default transparency
(not necessarily instance transparency). Similarly, reduction on `WithTop`
constructors may need default transparency. -/
@[implicit_reducible] def union : RingTower (WithTop I) :=
  (subrings s hs).withTop (A := CommRingCat.of A)
    (fun i => CommRingCat.ofHom (SubringClass.subtype (s i))) (fun _ _ _ => rfl)

@[simp] lemma union_obj_top : (union s hs).obj ⊤ = CommRingCat.of A := rfl

@[simp] lemma union_obj_coe (i : I) :
    (union s hs).obj (↑i) = CommRingCat.of (s i) := rfl

@[simp] lemma union_map_top (i : I) :
    (union s hs).map (i := ↑i) le_top =
      CommRingCat.ofHom (SubringClass.subtype (s i)) := rfl

end

end RingTower

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Limit_Examples
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Example towers

* `fg`: algebra as union of finitely generated subalgebras
* `alg`: field extension as union of intermediate fields, finite-dimensional
  in case of an algebraic extension (e.g. algebraic numbers from number fields)
* `localizeAlong`: sequence of localizations away from single elements
* `localize`: localization at a submonoid
* `factorial`: localize away from `n!` (e.g. approximating a number field
  by localizations of the ring of integers)
-/

section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Spread.RingTower

universe u

section FG

variable {R : Type*} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
variable {I : Type u} [Preorder I] (s : I → Subalgebra R A) (hs : Monotone s)

@[implicit_reducible]
def subalgebrasStages : RingTower I where
  obj i := CommRingCat.of (s i)
  map h := CommRingCat.ofHom (Subalgebra.inclusion (hs h)).toRingHom
  map_refl _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[implicit_reducible]
def subalgebras : RingTower (WithTop I) :=
  (subalgebrasStages s hs).withTop (A := CommRingCat.of A)
    (fun i => CommRingCat.ofHom (s i).val.toRingHom)
    (fun _ _ _ => by ext; rfl)

variable (R A)

@[implicit_reducible]
def fg : RingTower (WithTop (Finset A)) :=
  subalgebras (fun i => Algebra.adjoin R (i : Set A)) (fun _ _ h => Algebra.adjoin_mono h)

@[simp] lemma fg_obj_top : (fg R A).obj ⊤ = CommRingCat.of A := rfl

@[simp] lemma fg_obj_coe (i : Finset A) :
    (fg R A).obj ↑i = CommRingCat.of (Algebra.adjoin R (i : Set A)) := rfl

@[simp] lemma fg_map_top (i : Finset A) :
    (fg R A).map (i := ↑i) le_top =
      CommRingCat.ofHom (Algebra.adjoin R (i : Set A)).val.toRingHom := rfl

@[simp] lemma fg_map_coe {i j : Finset A} (h : (i : WithTop (Finset A)) ≤ ↑j) :
    (fg R A).map h =
      CommRingCat.ofHom (Subalgebra.inclusion (Algebra.adjoin_mono (R := R)
        (show (i : Set A) ⊆ (j : Set A) from (WithTop.coe_le_coe.mp h : i ≤ j)))).toRingHom := rfl

end FG

section Alg

variable {K : Type*} [Field K] {L : Type u} [Field L] [Algebra K L]
variable {I : Type u} [Preorder I] (s : I → IntermediateField K L) (hs : Monotone s)

@[implicit_reducible]
def intermediateFieldsStages : RingTower I where
  obj i := CommRingCat.of (s i)
  map h := CommRingCat.ofHom (IntermediateField.inclusion (hs h)).toRingHom
  map_refl _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[implicit_reducible]
def intermediateFields : RingTower (WithTop I) :=
  (intermediateFieldsStages s hs).withTop (A := CommRingCat.of L)
    (fun i => CommRingCat.ofHom (s i).val.toRingHom)
    (fun _ _ _ => by ext; rfl)

variable (K L)

@[implicit_reducible]
def alg : RingTower (WithTop (Finset L)) :=
  intermediateFields (fun i => IntermediateField.adjoin K (i : Set L)) (fun _ _ h => IntermediateField.adjoin.mono K _ _ h)

@[simp] lemma alg_obj_top : (alg K L).obj ⊤ = CommRingCat.of L := rfl

@[simp] lemma alg_obj_coe (i : Finset L) :
    (alg K L).obj ↑i = CommRingCat.of (IntermediateField.adjoin K (i : Set L)) := rfl

@[simp] lemma alg_map_top (i : Finset L) :
    (alg K L).map (i := ↑i) le_top =
      CommRingCat.ofHom (IntermediateField.adjoin K (i : Set L)).val.toRingHom := rfl

@[simp] lemma alg_map_coe {i j : Finset L} (h : (i : WithTop (Finset L)) ≤ ↑j) :
    (alg K L).map h =
      CommRingCat.ofHom (IntermediateField.inclusion (IntermediateField.adjoin.mono K _ _
        (show (i : Set L) ⊆ (j : Set L) from (WithTop.coe_le_coe.mp h : i ≤ j)))).toRingHom := rfl

end Alg

section Localization
open IsLocalization.Away

variable {R : Type*} [CommRing R]
variable {I : Type u} [Preorder I] (s : I → R)
  (hs : ∀ ⦃i j⦄, i ≤ j → s i ∣ s j)
  (B : I → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
  [∀ i, IsLocalization.Away (s i) (B i)]
  (A : Type u) [CommRing A] [Algebra R A]
  (hu : ∀ i, IsUnit (algebraMap R A (s i)))

@[implicit_reducible]
def localizeStages : RingTower I where
  obj i := CommRingCat.of (B i)
  map {i j} h := CommRingCat.ofHom (lift (s i) (isUnit_of_dvd_stage s B _ (hs h)))
  map_refl i := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (s i))
    ext x; simp
  map_comp {i j k} _ _ := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (s i))
    ext x; simp [lift_eq]

@[implicit_reducible]
def localizeAlong : RingTower (WithTop I) :=
  (localizeStages s hs B).withTop (A := CommRingCat.of A)
    (fun i => CommRingCat.ofHom (lift (s i) (hu i))) (by
      intro i j _
      apply CommRingCat.hom_ext
      let : Algebra R ((localizeStages s hs B).obj i) := inferInstanceAs (Algebra R (B i))
      let : IsLocalization.Away (s i) ((localizeStages s hs B).obj i) :=
        inferInstanceAs (IsLocalization.Away (s i) (B i))
      apply IsLocalization.ringHom_ext (Submonoid.powers (s i))
      ext x; simp [localizeStages, lift_eq])

@[simp] lemma localizeAlong_obj_top :
    (localizeAlong s hs B A hu).obj ⊤ = CommRingCat.of A := rfl

@[simp] lemma localizeAlong_obj_coe (i : I) :
    (localizeAlong s hs B A hu).obj ↑i = CommRingCat.of (B i) := rfl

@[simp] lemma localizeAlong_map_top (i : I) :
    (localizeAlong s hs B A hu).map (i := ↑i) le_top =
      CommRingCat.ofHom (lift (S := B i) (s i) (hu i)) := rfl

@[simp] lemma localizeAlong_map_coe {i j : I} (h : (i : WithTop I) ≤ ↑j) :
    (localizeAlong s hs B A hu).map h =
      CommRingCat.ofHom (lift (S := B i) (s i)
        (isUnit_of_dvd_stage s B _ (hs (WithTop.coe_le_coe.mp h)))) := rfl

lemma good_localizeAlong [IsDirectedOrder I] (S : Submonoid R) [IsLocalization S A]
    (h : ∀ t ∈ S, ∃ i, t ∣ s i) :
    (localizeAlong s hs B A hu).Good := by
  unfold localizeAlong
  apply good_withTop
  · intro x
    change A at x
    obtain ⟨⟨a,t⟩, he⟩ := IsLocalization.surj S x
    obtain ⟨i,hi⟩ := h _ t.property
    obtain ⟨b,hb⟩ := (isUnit_of_dvd_stage s B _ hi).dvd (a := algebraMap _ _ a)
    refine ⟨i,b,?_⟩
    change lift _ (hu i) b = x
    apply (IsLocalization.map_units A t).mul_left_inj.mp
    rw [he, ← lift_eq (S := B i) _ (hu i) a, hb, map_mul, lift_eq, mul_comm]

  · intro i a b e
    change B i at a b
    change lift (s i) (hu i) a = lift (s i) (hu i) b at e
    obtain ⟨n, y, hy⟩ := surj (s i) (a-b)
    have ey : algebraMap R A y = algebraMap R A 0 := by
      rw [← lift_eq (S := B i) (s i) (hu i) y, ← hy, map_mul, map_sub, e,
        sub_self, zero_mul, map_zero]
    obtain ⟨t,ht⟩ := (IsLocalization.eq_iff_exists S A).mp ey
    obtain ⟨j,hj⟩ := h _ t.property
    obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
    refine ⟨k,hik, ?_⟩
    have ui := isUnit_of_dvd_stage s B _ (hs hik)
    have ut := isUnit_of_dvd_stage s B _ (hj.trans (hs hjk))
    change lift (s i) ui a = lift (s i) ui b
    rw [← sub_eq_zero, ← map_sub, ← (ui.pow n).mul_left_eq_zero,
      ← lift_eq (S := B i) (s i) ui (s i), ← map_pow, ← map_mul,
      hy, lift_eq, ← ut.mul_right_eq_zero, ← map_mul, ht, mul_zero, map_zero]

end Localization

section Factorial

variable (R : Type) [CommRing R] (K : Type) [Field K] [CharZero K] [Algebra R K]

/-- The tower of principal localizations away from factorials. -/
abbrev factorial : RingTower (WithTop ℕ) :=
  localizeAlong (fun i => (i.factorial : R))
    (fun _ _ h => Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h))
    (fun i => Localization.Away (i.factorial : R)) K (factorial_unit R K)

instance instGoodWithTopNatFactorialOfIsAlgebraicIntOfIsFractionRing [Algebra.IsAlgebraic ℤ R] [IsFractionRing R K] :
    (factorial R K).Good := by
  refine good_localizeAlong _ _ _ _ _ (nonZeroDivisors R) ?_
  intro t ht
  have ha : IsAlgebraic ℤ t := Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨m, hm, hd⟩ := ha.exists_nonzero_dvd ht
  refine ⟨m.natAbs, hd.trans ?_⟩
  rw [← map_natCast (algebraMap ℤ R)]
  exact map_dvd _ (Int.dvd_natAbs_self.trans
    (Nat.cast_dvd_cast (Nat.dvd_factorial (Int.natAbs_pos.mpr hm) le_rfl)))

end Factorial

end OAI.NumberTheory.Transcendence.Spread.RingTower
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Limit_Formal
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Spread.BasicFacts.instSpreadsIsIsoScheme _root_.OAI.NumberTheory.Transcendence.Spread.BasicFacts.instSpreadsMonoScheme _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instGoodSpecOfGood _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instIsAffineObjSpec _root_.OAI.NumberTheory.Transcendence.Spread.Tower.instGoodGammaOfStagesOfGood
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal spreading arguments

Consequences of spreading morphisms and equalities, notably:
* descend a factorization with properties
* isomorphisms spread
* diagonal criterion for spreading (monos, separated, formally unramified)
* projective spreads, given closed immersions; quasi-projective, given immersions
-/

section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread

universe u

namespace Tower

variable {I : Type u} [Preorder I] [OrderTop I] [Stages I]
  {X Y Z : Tower I} [X.Good] [Y.Good]

lemma Cartesian.descends_with
    {f : ∀ i, Y.obj i ⟶ Z.obj i} (hf : Y.Cartesian Z f)
    (hf' : ∀ i, LocallyOfFinitePresentation (f i))
    {a : ∀ i, X.obj i ⟶ Z.obj i} (ha : X.Cartesian Z a)
    (ha' : ∀ i, LocallyOfFinitePresentation (a i))
    (b : X.obj ⊤ ⟶ Y.obj ⊤) (h : b ≫ f ⊤ = a ⊤)
    (P : MorphismProperty Scheme.{u}) [Spreads P] (hp : P b) :
    ∀ᶠ i in stages I, ∃ g : X.obj i ⟶ Y.obj i,
      g ≫ f i = a i ∧ IsPullback (X.map le_top) b g (Y.map le_top) ∧ P g := by
  obtain ⟨i,hi,hi'⟩ := (hf.descends_natural hf' ha.natural b h).exists_stage
  obtain ⟨g,hg,he,rfl⟩ := hi' hi
  have hc := hg.cartesian_of_comp_eq (hf.after hi) (ha.after hi) he
  have hg' (j) : LocallyOfFinitePresentation (g j) := by
    have : LocallyOfFinitePresentation (g j ≫ f j.val) := by rw [he]; exact ha' _
    exact IsFP.lfp_of_comp (g j) (f j.val)
  exact (eventually_after hi).mpr ((hc.spread P hg' hp).mono
    fun j hj => ⟨g j,he j,hc le_top,hj⟩)

lemma Cartesian.eventually_isIso
    {f : ∀ i, X.obj i ⟶ Y.obj i} (hf : X.Cartesian Y f)
    (hf' : ∀ i, LocallyOfFinitePresentation (f i)) (h : IsIso (f ⊤)) :
    ∀ᶠ i in stages I, IsIso (f i) := by
  obtain ⟨i,hi,hi'⟩ := (hf.descends_natural hf' (cartesian_id Y).natural (inv _)
    (IsIso.inv_hom_id _)).exists_stage
  obtain ⟨g,hg,he,ht⟩ := hi' hi
  refine (eventually_after hi).mpr (((hf.after hi).eventually_eq ?_
    ((hf.after hi).natural.comp hg) (cartesian_id _).natural ?_ ?_).mono
      fun j hj => ⟨g j, hj, he j⟩)
  · exact fun _ => inferInstance
  · intro j
    rw [Category.assoc, he, Category.id_comp]
    exact Category.comp_id (f j.val)
  · rw [ht]
    exact IsIso.hom_inv_id _

end Tower

instance instSpreadsIsIsoScheme : Spreads (@IsIso Scheme.{u} _) where
  eventually := Tower.Cartesian.eventually_isIso

instance instSpreadsIsomorphismsScheme : Spreads (MorphismProperty.isomorphisms Scheme.{u}) :=
  inferInstanceAs (Spreads (@IsIso Scheme.{u} _))

lemma Tower.Cartesian.diagonal {I : Type u} [Preorder I] {X Y : Tower I}
    {f : ∀ i, X.obj i ⟶ Y.obj i} (hf : X.Cartesian Y f) :
    X.Cartesian (pb hf.natural hf.natural) (fun i => pullback.diagonal (f i)) := by
  refine Natural.cartesian_of_comp_eq ?_ (hf.pb_fst _) (cartesian_id _) (fun _ => pullback.diagonal_fst _)
  intro i j h
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc,
      (natural_pb_fst _ _ h), ← Category.assoc, pullback.diagonal_fst, Category.id_comp]
  · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc,
      (natural_pb_snd _ _ h), ← Category.assoc, pullback.diagonal_snd, Category.id_comp]

instance instSpreadsDiagonalScheme (P : MorphismProperty Scheme.{u}) [Spreads P] : Spreads P.diagonal where
  eventually := by
    intro I _ _ _ X Y _ _ f hf hl hp
    have (i : I) : IsFP (f i) := .mk
    have := (hf.pb_fst hf.natural).good (fun _ => inferInstance)
    refine hf.diagonal.spread P (fun i => ?_) hp
    change LocallyOfFinitePresentation (pullback.diagonal (f i))
    have : LocallyOfFinitePresentation (pullback.diagonal (f i) ≫ pullback.fst _ _) := by
      rw [pullback.diagonal_fst]; infer_instance
    exact IsFP.lfp_of_comp _ (pullback.fst (f i) (f i))

lemma spreads_of_iff {P Q : MorphismProperty Scheme.{u}} [Spreads P]
    (h : ∀ {A B} (f : A ⟶ B) [IsFP f], P f ↔ Q f) : Spreads Q where
  eventually := by
    intro I _ _ _ X Y _ _ f hf hl hp
    have (i : I) : IsFP (f i) := .mk
    exact (hf.spread P hl ((h _).mpr hp)).mono fun _ => (h _).mp

set_option backward.isDefEq.respectTransparency false in
instance : Spreads (@Mono Scheme.{u} _) :=
  spreads_of_iff (P := MorphismProperty.diagonal (@IsIso Scheme _))
    fun f _ => pullback.isIso_diagonal_iff f

instance instSpreadsMonomorphismsScheme : Spreads (MorphismProperty.monomorphisms Scheme.{u}) :=
  inferInstanceAs (Spreads (@Mono Scheme.{u} _))

set_option backward.isDefEq.respectTransparency false in
instance [Spreads @IsClosedImmersion.{u}] : Spreads @IsSeparated.{u} := by
  rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion]
  infer_instance

instance instSpreadsFormallyUnramifiedOfIsOpenImmersion [Spreads @IsOpenImmersion.{u}] : Spreads @FormallyUnramified.{u} :=
  spreads_of_iff (P := MorphismProperty.diagonal @IsOpenImmersion)
    fun f _ => show IsOpenImmersion (pullback.diagonal f) ↔ _ from
      ⟨fun _ => inferInstance, fun _ => inferInstance⟩

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_Forms
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instAddSubgroupClassCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instBot _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instInfSet _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instMax _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instMin _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instSetLikeCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instSupSet _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instTop _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Prelog.instIsCancelMulMAssoc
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

section

/-! ## Universal property -/

variable {T : CDGA}

/-! ## Functoriality -/

variable {D} {B C : Type*} [CommRing B] [CommRing C]
variable {Q : Prelog B} {R : Prelog C} {E : Diff Q} {F : Diff R}
variable {f : A →+* B} {g : B →+* C} {φ : P.Hom Q f} {ψ : Q.Hom R g}

namespace Allows

lemma map_smul (h : D.Allows E φ) (x : A) (w) : h.map.f (x • w) = f x • h.map.f w := by
  rw [D.smul_def, map_mul, map_of, E.smul_def]

end Allows

end

end OAI.NumberTheory.Transcendence.Diff
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_BaseChange
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

namespace IsBC

variable {σ : R →+* S} {f : M → N}

section Algebra
variable [alg : Algebra R S]

variable [Module R N] [IsScalarTower R S N]

theorem iff_isBaseChange (f : M →ₗ[R] N) :
    IsBC (algebraMap R S) f ↔ IsBaseChange S f :=
  ⟨isBaseChange, IsBaseChange.isBC⟩

end Algebra

/-- Check base change by the universal property against all S-modules in
a sufficiently large universe. -/
theorem of_lift_unique {S : Type u} [CommSemiring S] {σ : R →+* S}
    {M : Type v} [AddCommMonoid M] [Module R M]
    {N : Type w} [AddCommMonoid N] [Module S N] (f : M →ₛₗ[σ] N)
    (h : ∀ (P : Type (max u v w)) [AddCommMonoid P] [Module S P] (g : M →ₛₗ[σ] P),
      ∃! u : N →ₗ[S] P, ∀ x, u (f x) = g x) :
    IsBC σ f := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  let f' : M →ₗ[R] N := ⟨⟨f, map_add f⟩, f.map_smulₛₗ⟩
  change IsBC (algebraMap R S) f'
  apply IsBaseChange.isBC
  apply IsBaseChange.of_lift_unique
  intro P _ _ _ _ g
  let g' : M →ₛₗ[σ] P := ⟨⟨g, map_add g⟩, fun r x =>
    (g.map_smul r x).trans (IsScalarTower.algebraMap_smul S _ _).symm⟩
  obtain ⟨u, hu, huniq⟩ := h P g'
  exact ⟨u, LinearMap.ext hu, fun _ e => huniq _ (DFunLike.congr_fun e)⟩

theorem congr {g : M → N} {τ : R →+* S} (h : IsBC σ f) (e : σ = τ)
    (he : ∀ x, f x = g x) : IsBC τ g := by
  rw [← e, ← funext he]
  exact h

section Comp
variable {P : Type*} [AddCommMonoid P] [Module T P]
variable {τ : S →+* T}

theorem comp {g : N → P} (hg : IsBC τ g) (hf : IsBC σ f) :
    IsBC (τ.comp σ) (fun x => g (f x)) := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  let F : M →ₛₗ[τ.comp σ] P := hg.linearMap.comp hf.linearMap
  apply of_lift_unique F
  intro Q _ _ k
  obtain ⟨a, ha⟩ := hf.exists_liftₛₗ τ k
  obtain ⟨b, hb⟩ := hg.exists_lift a
  refine ⟨b, fun x => (hb (f x)).trans (ha x), fun c hc => ?_⟩
  refine hg.ext fun y => ?_
  have eq : c.comp hg.linearMap = a := hf.ext fun x => (hc x).trans (ha x).symm
  exact (DFunLike.congr_fun eq y).trans (hb y).symm

theorem of_comp (hf : IsBC σ f) (g : N →ₛₗ[τ] P)
    (h : IsBC (τ.comp σ) (fun x => g (f x))) : IsBC τ g := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  apply of_lift_unique
  intro Q _ _ k
  obtain ⟨a, ha⟩ := h.exists_lift (k.comp hf.linearMap)
  have e : a.comp g = k := hf.ext ha
  refine ⟨a, DFunLike.congr_fun e, fun b hb => ?_⟩
  exact h.ext fun x => (hb (f x)).trans (ha x).symm

theorem comp_iff (hf : IsBC σ f) (g : N →ₛₗ[τ] P) :
    IsBC (τ.comp σ) (fun x => g (f x)) ↔ IsBC τ g :=
  ⟨of_comp hf g, fun h => h.comp hf⟩

end Comp

theorem ringHom (σ : R →+* S) : IsBC σ σ := by
  let := σ.toAlgebra
  exact (IsBaseChange.linearMap R S).isBC

theorem surjective (h : IsBC σ f) (hσ : Function.Surjective σ) :
    Function.Surjective f := by
  intro y
  induction y using h.induction with
  | smul s x => obtain ⟨r, rfl⟩ := hσ s; exact ⟨_, h.map_smul r x⟩
  | add _ _ ih jh =>
    obtain ⟨x, rfl⟩ := ih
    obtain ⟨y, rfl⟩ := jh
    exact ⟨_, h.map_add x y⟩

theorem bijective (h : IsBC σ f) (hσ : Function.Bijective σ) :
    Function.Bijective f := by
  let e := RingEquiv.ofBijective σ hσ
  let τ := e.symm.toRingHom
  let g : M →ₛₗ[τ.comp σ] M := ⟨⟨id, fun _ _ => rfl⟩, fun r x =>
    congrArg (· • x) (e.symm_apply_apply r).symm⟩
  obtain ⟨u, hu⟩ := h.exists_liftₛₗ τ g
  have hu' : Function.LeftInverse u f := hu
  exact ⟨hu'.injective, h.surjective hσ.2⟩

theorem of_bijective (f : M →ₛₗ[σ] N) (hσ : Function.Surjective σ)
    (hf : Function.Bijective f) : IsBC σ f := by
  apply of_lift_unique
  intro P _ _ g
  let e := Equiv.ofBijective f hf
  let u : N → P := fun y => g (e.symm y)
  have hu (x : M) : u (f x) = g x := congrArg g (e.symm_apply_apply x)
  let U : N →ₗ[S] P := {
    toFun := u
    map_add' := by
      rintro x y
      obtain ⟨x, rfl⟩ := hf.2 x
      obtain ⟨y, rfl⟩ := hf.2 y
      rw [← map_add, hu, hu, hu, map_add]
    map_smul' := by
      intro s y
      obtain ⟨r, rfl⟩ := hσ s
      obtain ⟨x, rfl⟩ := hf.2 y
      change u (σ r • f x) = σ r • u (f x)
      rw [← f.map_smulₛₗ, hu, hu, g.map_smulₛₗ]
  }
  refine ⟨U, hu, fun v hv => LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hf.2 y
  exact (hv x).trans (hu x).symm

theorem iff_bijective (f : M →ₛₗ[σ] N) (hσ : Function.Bijective σ) :
    IsBC σ f ↔ Function.Bijective f :=
  ⟨fun h => h.bijective hσ, of_bijective f hσ.2⟩

theorem iff_bijective_id {P : Type*} [AddCommMonoid P] [Module R P] (f : M →ₗ[R] P) :
    IsBC (RingHom.id R) f ↔ Function.Bijective f :=
  iff_bijective _ Function.bijective_id

/-- To test base change, compare to another instance. -/
theorem iff_lift_bijective {P : Type*} [AddCommMonoid P] [Module S P]
    (h : IsBC σ f) (g : M →ₛₗ[σ] P) :
    IsBC σ g ↔ Function.Bijective (h.lift g) := by
  rw [← iff_bijective_id, ← h.comp_iff]
  simp

end IsBC

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_OmegaBC
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Base change of Ω

We formulate base change for theories of differentials via `IsBC`, and
give a general comparison with ordinary differentials:
if ordinary differentials base-change, the prelog map is strict, and no
new constraints of vanishing-on-log-constants arise, then log differentials
base-change. The last condition is empty in most cases; for differentials
relative to some base, it follows from strictness of the map on bases.

This yields in particular invariance under logification.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open Prelog Function

universe u v w z

variable {A : Type u} {B : Type w} {C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable {P : Prelog.{u, v} A} {Q : Prelog.{w, z} B} {R : Prelog C} {f : A →+* B} {g : B →+* C}

structure OmegaBC (D : Diff P) (E : Diff Q) (φ : P.Hom Q f) : Prop where
  allows : D.Allows E φ
  bc : IsBC f allows.omegaMap

end OAI.NumberTheory.Transcendence.Diff
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_Wedge
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instAddSubgroupClassCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instBot _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instInfSet _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instMax _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instMin _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instSetLikeCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instSupSet _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instTop _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Prelog.instIsCancelMulMAssoc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Wedge products and bases -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open GA Module

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}
variable (D : Diff P) {n : ℕ}

@[expose] def wedge (n : ℕ) : D.Omega [⋀^Fin n]→ₗ[A] D.cdga.Piece n :=
  (Exterior.power A _ n).toLinearMap.compAlternatingMap (exteriorPower.ιMulti A n)

end OAI.NumberTheory.Transcendence.Diff
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_Extension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A local-to-global extension lemma

On a qcqs open, suppose that on sufficiently small qc opens the restriction of
sections to the part lying in `D` is bijective after passing to the colimit over
"multiplication by f" (application of a fixed stalkwise family of transition
maps, possibly changing the sheaf between stages). Then the same holds globally.

Used with quasi-coherent modules and their twists by powers of a line bundle,
transition maps multiplication by a section of that line, and `D` its nonvanishing
set.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {X : Type} [TopologicalSpace X] {A : X → Type*}

structure TwistExtension (a : ℕ → TopSheets A) (f : ℕ → ∀ x, A x → A x) (U D : Set X) :
    Prop where
  inj {k : ℕ} {s t : ∀ x, A x} :
    (a k).RegOn U s → (a k).RegOn U t → (∀ x ∈ U ∩ D, s x = t x) →
    ∃ n, ∀ x ∈ U, f n x (s x) = f n x (t x)
  surj {k : ℕ} {s : ∀ x, A x} :
    (a k).RegOn (U ∩ D) s →
    ∃ n t, (a (n + k)).RegOn U t ∧ ∀ x ∈ U ∩ D, t x = f n x (s x)

namespace TwistExtension

variable {a : ℕ → TopSheets A} {f : ℕ → ∀ x, A x → A x} {U D : Set X}

def Ext (a : ℕ → TopSheets A) (f : ℕ → ∀ x, A x → A x) (k : ℕ)
    (s : ∀ x, A x) (D V : Set X) (n : ℕ) : Prop :=
  ∃ t, (a (n + k)).RegOn V t ∧ ∀ x ∈ V ∩ D, t x = f n x (s x)

theorem of_loc (ho : IsOpen U) (hc : IsCompact U) (hs : IsQuasiSeparated U)
    (comp : ∀ m n x z, f (m + n) x z = f m x (f n x z))
    (reg : ∀ n k, ∀ x ∈ U, ∀ s, (a k).RegAt x s →
      (a (n + k)).RegAt x (fun y => f n y (s y)))
    (loc : ∀ W : Set X, IsOpen W → W ⊆ U →
      ∀ x ∈ W, ∃ V : Set X, IsOpen V ∧ IsCompact V ∧
        V ⊆ W ∧ x ∈ V ∧ TwistExtension a f V D) :
    TwistExtension a f U D := by
  have inj {V : Set X} (o : IsOpen V) (c : IsCompact V) (i : V ⊆ U)
      {k : ℕ} {s t : ∀ x, A x} (h₁ : (a k).RegOn V s) (h₂ : (a k).RegOn V t)
      (e : ∀ x ∈ V ∩ D, s x = t x) :
      ∃ n, ∀ x ∈ V, f n x (s x) = f n x (t x) := by
    refine compactOpenInduction c (fun W => ∃ n, ∀ x ∈ W, f n x (s x) = f n x (t x))
      ⟨0, fun _ h => h.elim⟩ ?_ ?_
    · rintro _ _ _ _ _ _ _ _ ⟨m, hm⟩ ⟨n, hn⟩
      refine ⟨m + n, ?_⟩
      rintro x (h | h)
      · rw [add_comm, comp, comp, hm x h]
      · rw [comp, comp, hn x h]
    · intro x hx
      obtain ⟨W, o', c', i', m, h⟩ := loc _ o i x hx
      exact ⟨W, o', c', i', m, h.inj (h₁.mono i') (h₂.mono i')
        (fun y hy => e y ⟨i' hy.1, hy.2⟩)⟩
  refine ⟨fun hh => inj ho hc le_rfl hh, ?_⟩
  intro k s hs'
  let P := Ext a f k s D
  have shift {V} (i : V ⊆ U) {m} (h : P V m) (n) : P V (n + m) := by
    obtain ⟨t, ht, e⟩ := h
    refine ⟨fun x => f n x (t x), ?_, fun x hx => ?_⟩
    · rw [add_assoc]
      exact fun x hx => reg n _ x (i hx) _ (ht hx)
    · rw [comp, ← e x hx]
  refine compactOpenInduction hc (fun V => ∃ m, P V m)
    ⟨0, s, fun _ h => h.elim, fun _ h => h.1.elim⟩ ?_ ?_
  swap
  · intro x hx
    obtain ⟨V, o, c, i, m, h⟩ := loc _ ho le_rfl x hx
    exact ⟨V, o, c, i, m, h.surj (hs'.mono (Set.inter_subset_inter_left _ i))⟩
  rintro V W o o' c c' i i' ⟨m, hm⟩ ⟨n, hn⟩
  obtain ⟨t, ht, et⟩ := shift i hm n
  obtain ⟨u, hu, eu⟩ : P W (n + m) := add_comm m n ▸ shift i' hn m
  obtain ⟨j, hj⟩ := inj (o.inter o') (hs _ _ i o c i' o' c')
    (Set.inter_subset_left.trans i)
    (ht.mono Set.inter_subset_left) (hu.mono Set.inter_subset_right)
    (fun x h => (et x ⟨h.1.1, h.2⟩).trans (eu x ⟨h.1.2, h.2⟩).symm)
  classical
  let v x := if x ∈ V then f j x (t x) else f j x (u x)
  have vt x (h : x ∈ V) : f j x (t x) = v x := (ite_eq_left h).symm
  have vu x (h : x ∈ W) : f j x (u x) = v x := by
    by_cases hx : x ∈ V
    · rw [← vt x hx, hj x ⟨hx, h⟩]
    · exact (ite_eq_right hx).symm
  refine ⟨j + (n + m), v, ?_, ?_⟩
  · rw [add_assoc]
    rintro x (h | h)
    · exact (reg j _ x (i h) _ (ht h)).congr
        (Filter.mem_of_superset (o.mem_nhds h) fun y hy => vt y hy)
    · exact (reg j _ x (i' h) _ (hu h)).congr
        (Filter.mem_of_superset (o'.mem_nhds h) fun y hy => vu y hy)
  · rintro x ⟨h | h, hD⟩
    · rw [← vt x h, et x ⟨h,hD⟩, comp j (n + m)]
    · rw [← vu x h, eu x ⟨h,hD⟩, comp j (n + m)]

end TwistExtension

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_BaseChangeExact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact sequences and scalar extension

Five lemma, cokernels and friends in terms of `IsBC`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IsBC

open Function TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S]
variable {M₁ M₂ M₃ M₄ M₅ : Type*} {N₁ N₂ N₃ N₄ N₅ : Type*}
variable [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄] [AddCommGroup M₅]
variable [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃] [AddCommGroup N₄] [AddCommGroup N₅]
variable [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄] [Module R M₅]
variable [Module S N₁] [Module S N₂] [Module S N₃] [Module S N₄] [Module S N₅]

section Algebra
variable [Algebra R S]

def extend (f : M₁ →ₛₗ[algebraMap R S] N₁) : S ⊗[R] M₁ →ₗ[S] N₁ :=
  (tensor R S M₁).lift f

theorem iff_extend (f : M₁ →ₛₗ[algebraMap R S] N₁) :
    IsBC (algebraMap R S) f ↔ Bijective (extend f) :=
  (tensor R S M₁).iff_lift_bijective f

theorem extend_square {i₁ : M₁ →ₛₗ[algebraMap R S] N₁}
    {i₂ : M₂ →ₛₗ[algebraMap R S] N₂}
    {f₁ : M₁ →ₗ[R] M₂} {g₁ : N₁ →ₗ[S] N₂} (comm : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) :
    g₁.comp (extend i₁) = (extend i₂).comp (f₁.baseChange S) := by
  apply (tensor R S M₁).ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mk_apply, LinearMap.baseChange_tmul]
  simpa only [extend, ← mk_apply, lift_apply] using comm x

end Algebra

variable {σ : R →+* S}

section
variable (f₁ : M₁ →ₗ[R] M₂) (f₂ : M₂ →ₗ[R] M₃) (f₃ : M₃ →ₗ[R] M₄) (f₄ : M₄ →ₗ[R] M₅)
variable (g₁ : N₁ →ₗ[S] N₂) (g₂ : N₂ →ₗ[S] N₃) (g₃ : N₃ →ₗ[S] N₄) (g₄ : N₄ →ₗ[S] N₅)
variable (i₁ : M₁ →ₛₗ[σ] N₁) (i₂ : M₂ →ₛₗ[σ] N₂) (i₃ : M₃ →ₛₗ[σ] N₃)
variable (i₄ : M₄ →ₛₗ[σ] N₄) (i₅ : M₅ →ₛₗ[σ] N₅)

theorem of_right_exact
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (su : Surjective f₂) (v : Exact g₁ g₂) (sv : Surjective g₂)
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) :
    IsBC σ i₃ := by
  let := σ.toAlgebra
  apply (iff_extend i₃).mpr
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend i₁) (extend i₂) (extend i₃)
    (extend_square sq₁) (extend_square sq₂) (lTensor_exact S u su) v
    ((iff_extend i₁).mp bc₁).2 ((iff_extend i₂).mp bc₂)
    (LinearMap.baseChange_surjective S su) sv

theorem of_left_exact (hσ : σ.Flat)
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (iu : Injective f₁) (v : Exact g₁ g₂) (iv : Injective g₁)
    (bc₂ : IsBC σ i₂) (bc₃ : IsBC σ i₃) :
    IsBC σ i₁ := by
  let := σ.toAlgebra
  have : Module.Flat R S := hσ
  apply (iff_extend i₁).mpr
  exact LinearMap.bijective_of_bijective_of_injective_of_left_exact
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend i₁) (extend i₂) (extend i₃)
    (extend_square sq₁) (extend_square sq₂) (Module.Flat.lTensor_exact S u) v
    ((iff_extend i₂).mp bc₂) ((iff_extend i₃).mp bc₃).1
    (Module.Flat.lTensor_preserves_injective_linearMap f₁ iu) iv

end

section
variable (f₁ : M₁ →ₗ[R] M₂) (f₂ : M₂ →ₗ[R] M₃)
variable (g₁ : N₁ →ₗ[S] N₂) (g₂ : N₂ →ₗ[S] N₃)
variable {i₁ : M₁ → N₁} {i₂ : M₂ → N₂} {i₃ : M₃ → N₃}

theorem map_exact_or
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) (bc₃ : IsBC σ i₃)
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (h : Surjective f₂ ∨ σ.Flat) :
    Exact g₁ g₂ := by
  let := σ.toAlgebra
  apply (LinearMap.exact_iff_of_surjective_of_bijective_of_injective
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend bc₁.linearMap) (extend bc₂.linearMap) (extend bc₃.linearMap)
    (extend_square sq₁) (extend_square sq₂)
    ((iff_extend bc₁.linearMap).mp bc₁).2
    ((iff_extend bc₂.linearMap).mp bc₂)
    ((iff_extend bc₃.linearMap).mp bc₃).1).mp
  rcases h with hs | hσ
  · exact lTensor_exact S u hs
  · have : Module.Flat R S := hσ
    exact Module.Flat.lTensor_exact S u

theorem map_surjective (bc₂ : IsBC σ i₂)
    (sq : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (h : Surjective f₁) :
    Surjective g₁ := by
  intro y
  induction y using bc₂.induction with
  | smul s x =>
    obtain ⟨x, rfl⟩ := h x
    exact ⟨s • i₁ x, by rw [map_smul, sq]⟩
  | add _ _ ih jh =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := jh
    exact ⟨_, map_add g₁ a b⟩

end

section Basis
variable {ι : Type*} {i : M₁ → N₁}

/-- Transport a basis across scalar extension. -/
def basis (h : IsBC σ i) (b : Module.Basis ι R M₁) : Module.Basis ι S N₁ :=
  letI := σ.toAlgebra
  (b.baseChange S).map (equiv (show IsBC (algebraMap R S) i from h))

@[simp] theorem basis_apply (h : IsBC σ i) (b : Module.Basis ι R M₁) (j : ι) :
    h.basis b j = i (b j) := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  change (b.baseChange S).map H.equiv j = _
  simp

theorem of_basis (b : Module.Basis ι R M₁) (c : Module.Basis ι S N₁)
    (i : M₁ →ₛₗ[σ] N₁) (h : ∀ j, i (b j) = c j) : IsBC σ i := by
  let := σ.toAlgebra
  let e := (b.baseChange S).equiv c (Equiv.refl ι)
  have heq : extend i = e.toLinearMap := by
    apply (b.baseChange S).ext
    intro j
    have he : e.toLinearMap (b.baseChange S j) = c j := Module.Basis.equiv_apply _ _ _ _
    rw [he, Module.Basis.baseChange_apply, ← h]
    exact (tensor R S M₁).lift_apply i _
  apply (iff_extend i).mpr
  rw [heq]
  exact e.bijective

theorem finsupp (σ : R →+* S) (ι : Type*) :
    IsBC σ (Finsupp.mapRange (α := ι) σ (map_zero σ)) := by
  let f : R →ₛₗ[σ] S := (ringHom σ).linearMap
  apply of_basis Finsupp.basisSingleOne Finsupp.basisSingleOne (Finsupp.mapRange.linearMap f)
  intro j
  simp [f]

theorem span (h : IsBC σ i) (b : ι → M₁)
    (hb : Submodule.span R (Set.range b) = ⊤) :
    Submodule.span S (Set.range (fun j => i (b j))) = ⊤ := by
  let L := Submodule.span S (Set.range (fun j => i (b j)))
  have : (⊤ : Submodule R M₁) ≤ L.comap h.linearMap := by
    rw [← hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_comap.mpr (Submodule.subset_span ⟨j, rfl⟩)
  apply top_unique
  rw [← h.span_range]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact this (show x ∈ (⊤ : Submodule R M₁) from trivial)

end Basis

end OAI.NumberTheory.Transcendence.IsBC
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quasi-coherence on ringed spaces

Definitions for the coherent cohomology library. A module is quasi-coherent
if it can locally be presented by generators and relations (arbitrary index
sets). We also define local finite type, finite presentation and the vector
bundle condition (finite locally free, not necessarily constant rank).

`GenOn`, `PresOn` and `FreeOn` describe generators, presentations and frames
on a set. They record index types, not cardinalities. Use them primarily on
**open** sets, where the meaning is standard.
`GenAt`, etc., mean the condition holds on some neighborhood; `FreeAt`
must not be confused with freeness at a single stalk.

We implement generators/relations by morphisms from free sheaves. The free
sheaf morphism API and more results about these notions are in subsequent files.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

universe u v

variable {X : Type} [TopologicalSpace X]

namespace RingSh

variable (R : RingSh (TopSite X)) (ι : Type*)

namespace Free

/-- Regularity for the free module on an index set. Besides coordinatewise
regularity we ask for a fixed finite bound on the supports locally. -/
def RegAt (x : X) (s : ∀ y, ι →₀ R y) : Prop :=
  (∀ i, R.RegAt x (fun y ↦ s y i)) ∧
    ∃ I : Finset ι, ∀ᶠ y in 𝓝 x, (s y).support ⊆ I

end Free

end RingSh

namespace ModSh

variable {R : RingSh.{0,u} (TopSite X)} (M : ModSh.{0,u,v} R)

/-- Regularity of a morphism on a neighborhood of `x`. -/
def HomRegAt (N : ModSh R) (x : X) (f : ∀ y, M y →ₗ[R y] N y) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ ⦃s⦄, M.RegAt y s → N.RegAt y (fun z ↦ f z (s z))

/-! ## Local morphism API -/

variable {M} {x : X} {U V : Set X}

section

variable {N P : ModSh R} {f g : ∀ y, M y →ₗ[R y] N y} {s : M.Raw} {a : R.Raw}

lemma HomRegOn.homRegAt (h : M.HomRegOn N U f) (hx : U ∈ 𝓝 x) :
    M.HomRegAt N x f :=
  mem_of_superset hx fun _ hy _ hs ↦ h hy hs

namespace HomRegAt

variable (hf : M.HomRegAt N x f)
include hf

lemma homRegOn : ∃ U ∈ 𝓝 x, M.HomRegOn N U f :=
  ⟨_, hf, fun _ hy ↦ hy⟩

lemma regAt (hs : M.RegAt x s) : N.RegAt x (fun y ↦ f y (s y)) :=
  hf.self_of_nhds hs

lemma comp {g : ∀ y, P y →ₗ[R y] M y} (hg : P.HomRegAt M x g) :
    P.HomRegAt N x (fun y ↦ (f y).comp (g y)) := by
  filter_upwards [hf, hg] with y h k s hs using h (k hs)

end HomRegAt

end

/-! ## Basic locality lemmas -/

end ModSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Finite
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

namespace ModSh

variable {V : Opens X}

lemma HomRegOn.injective_sec {f : ∀ x, M x →ₗ[R x] N x}
    (hf : M.HomRegOn N V f) (hi : ∀ x ∈ V, Injective (f x)) :
    Injective hf.sec := by
  intro s t e
  ext x hx
  exact hi x hx.down (congrArg (fun v : N.Sec V ↦ v x hx) e)

end ModSh

/-! ## Pullback -/

namespace QC

variable {A B D E : Type*} [CommRing A] [CommRing B]
variable [AddCommGroup D] [AddCommGroup E] [Module A D] [Module B E]

variable {σ : A →+* B} {i : D → E}

lemma mapFree_comm (hi : IsBC σ i) (g : (ι →₀ A) →ₗ[A] D) (v : ι →₀ A) :
    mapFree B i g (Finsupp.mapRange σ (map_zero σ) v) = i (g v) := by
  have e : (mapFree B i g).comp (IsBC.finsupp σ ι).linearMap = hi.linearMap.comp g :=
    free_ext fun _ ↦ by simp
  exact DFunLike.congr_fun e v

lemma mapFree_surjective (hi : IsBC σ i) {g : (ι →₀ A) →ₗ[A] D} (hg : Surjective g) :
    Surjective (mapFree B i g) :=
  hi.map_surjective g _ (mapFree_comm hi g) hg

lemma exact_mapFree (hi : IsBC σ i) {g : (ι →₀ A) →ₗ[A] D}
    {f : (κ →₀ A) →ₗ[A] (ι →₀ A)} (hg : Surjective g) (he : Exact f g) :
    Exact (mapFree B (Finsupp.mapRange σ (map_zero σ)) f) (mapFree B i g) :=
  IsBC.map_exact_or f g _ _ (.finsupp ..) (.finsupp ..) hi
    (mapFree_comm (.finsupp ..) f) (mapFree_comm hi g) he (.inl hg)

end QC

namespace ModSh

variable {Y : Type} [TopologicalSpace Y] {S : RingSh (TopSite Y)}

/-- A realization on `W` of a pullback of `M`. This pointwise interface lets us
also handle maps of ringed spaces defined on open subsets only (in particular
a ring hom on stalks needn't extend as a ring hom). As for `HomRegOn`, use
mainly on *open* `W`. -/
structure IsPullOn (M : ModSh R) (L : ModSh S)
    (W : Set Y) (f : Y → X)
    (σ : ∀ y, R (f y) → S y) (i : ∀ y, M (f y) → L y) : Prop where
  continuousAt : ∀ y ∈ W, ContinuousAt f y
  map_zero : ∀ y, σ y 0 = 0
  regAt_ring {y} : y ∈ W → ∀ ⦃s⦄, R.RegAt (f y) s →
    S.RegAt y (fun z ↦ σ z (s (f z)))
  regAt {y} : y ∈ W → ∀ ⦃s⦄, M.RegAt (f y) s →
    L.RegAt y (fun z ↦ i z (s (f z)))
  bc : ∀ y ∈ W, ∃ φ : R (f y) →+* S y, ⇑φ = σ y ∧ IsBC φ (i y)

end ModSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_AffineModel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Explicit affine sheaf criterion

Suppose `X` has been identified homeomorphically with Spec A. Suppose a sheaf
of A-modules is given together with a map from an A-module D to its global
sections which identifies each stalk with the appropriate localization.
Then this map identifies D with global sections; moreover every section on
a basic open has the expected description with an allowed denominator.
We also record the two-set Mayer--Vietoris exactness calculation (on basic
opens), for use in affine cohomology vanishing.

The results of the first part are stated in terms of **raw** sections, to keep the
calculations elementary and readily applicable regardless of conventions
on representing actual sections. The argument does not require the action
by a ring *sheaf* to be given. See `QC.AffineModel`.

The second part treats modules `M` on a ringed space. Over an open, a module
over the ring of sections *models* `M` if `M` is obtained from it by extension
of scalars (`ModSh.Models`). This implies quasi-coherence. Conversely if
`M` admits a presentation on a compact open then we get such a model. On
an affine open the model is unique up to canonical isomorphism (by the
first part): the module of sections itself models `M` (`ModSh.SecModels`).
We also show equivalence there with the corollary on clearing denominators
(`ModSh.Extends`). This will be the key to local-to-global on affine schemes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC

variable {X : Type} [TopologicalSpace X]
variable {A : Type*} [CommRing A]

variable {F : X → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module A (F x)]
variable {D : Type*} [AddCommGroup D] [Module A D]

/-- A model on Spec A of the sheaf associated to D. -/
structure AffineModel (p : X ≃ₜ PrimeSpectrum A) (t : TopSheets F) [t.Additive]
    (i : ∀ x, D →ₗ[A] F x) : Prop where
  regAt_smul {x : X} {s : ∀ y, F y} (a : A) :
    t.RegAt x s → t.RegAt x (fun y ↦ a • s y)
  regAt (d : D) (x : X) : t.RegAt x (fun y ↦ i y d)
  loc (x : X) : IsLocalizedModule (p x).asIdeal.primeCompl (i x)

namespace AffineModel

variable {p : X ≃ₜ PrimeSpectrum A} {t : TopSheets F} [t.Additive]
variable {i : ∀ x, D →ₗ[A] F x} (h : AffineModel p t i)
variable {x : X} {a b : A} {s : ∀ y, F y}

include h

lemma smul_bijective (hx : x ∈ basic p a) : Bijective (fun m : F x ↦ a • m) :=
  (Module.End.isUnit_iff _).mp
    ((h.loc x).map_units ⟨a, (mem_basic ..).mp hx⟩)

lemma kill (d : D) (hz : ∀ x ∈ basic p a, i x d = 0) :
    ∃ n : ℕ, a ^ n • d = 0 := by
  let I := (⊥ : Submodule A D).colon {d}
  have H (x : X) (hx : x ∈ basic p a) : ∃ b ∈ I, x ∈ basic p b := by
    obtain ⟨b, hb⟩ := (h.loc x).exists_of_eq ((hz x hx).trans (map_zero (i x)).symm)
    rw [smul_zero] at hb
    exact ⟨b, Submodule.mem_colon_singleton.mpr hb, (mem_basic ..).mpr b.property⟩
  obtain ⟨n, hn⟩ := exists_pow_mem p H
  exact ⟨n, Submodule.mem_colon_singleton.mp hn⟩

lemma local_fraction (hs : t.RegAt x s) :
    ∃ (c : A) (d : D), x ∈ basic p c ∧ ∀ y ∈ basic p c, c • s y = i y d := by
  obtain ⟨⟨d, b⟩, e⟩ := (h.loc x).surj (s x)
  obtain ⟨a, hx, ha⟩ := exists_basic p ((h.regAt_smul b hs).eventuallyEq (h.regAt d x) e)
  refine ⟨a * b, a • d, (mem_basic_mul ..).mpr ⟨hx, (mem_basic ..).mpr b.property⟩,
    fun y hy ↦ ?_⟩
  rw [mul_smul, map_smul]
  exact congrArg (a • ·) (ha ((mem_basic_mul ..).mp hy).1)

lemma kill_section (hs : t.RegOn (basic p a) s)
    (hz : ∀ x ∈ basic p a, x ∈ basic p b → s x = 0) :
    ∃ n : ℕ, ∀ x ∈ basic p a, b ^ n • s x = 0 := by
  let P (V : Opens X) := ∃ n : ℕ, ∀ x ∈ V, b ^ n • s x = 0
  refine basic_binary p P ⟨0, fun _ hx ↦ hx.elim⟩ ?_ ?_ ?_
  · rintro _ _ hle ⟨n, hn⟩
    exact ⟨n, fun _ hx ↦ hn _ (hle hx)⟩
  · rintro _ _ _ e ⟨n, hn⟩ ⟨m, hm⟩
    rw [e]
    refine ⟨n + m, ?_⟩
    rintro x (hx | hx)
    · rw [add_comm, pow_add, mul_smul, hn x hx, smul_zero]
    · rw [pow_add, mul_smul, hm x hx, smul_zero]
  · intro x hx
    obtain ⟨c, d, hxc, e⟩ := h.local_fraction (hs hx)
    obtain ⟨n, hn⟩ := h.kill (a := a * c * b) d (fun y hy ↦ by
      obtain ⟨hy, hyb⟩ := (mem_basic_mul ..).mp hy
      obtain ⟨hya, hyc⟩ := (mem_basic_mul ..).mp hy
      rw [← e y hyc, hz y hya hyb, smul_zero])
    refine ⟨a * c, (mem_basic_mul ..).mpr ⟨hx, hxc⟩, n, fun y hy ↦ ?_⟩
    have hyc := ((mem_basic_mul ..).mp hy).2
    apply (h.smul_bijective hyc).1
    dsimp only
    rw [smul_comm, e y hyc, smul_zero]
    apply (h.smul_bijective (basic_le_pow p _ n hy)).1
    dsimp only
    rw [← mul_smul, ← mul_pow, ← map_smul, hn, map_zero, smul_zero]

lemma global_injective {c d : D} (e : ∀ x, i x c = i x d) : c = d := by
  obtain ⟨_, hd⟩ := h.kill (a := 1) (c - d) (fun x _ ↦ by rw [map_sub, e, sub_self])
  simpa [sub_eq_zero] using hd

lemma regAt_of_smul (hx : x ∈ basic p a)
    (hs : t.RegAt x (fun y ↦ a • s y)) : t.RegAt x s := by
  obtain ⟨u, hu, e⟩ := t.exists_regAt (s x)
  refine hu.congr ?_
  filter_upwards [(basic p a).isOpen.mem_nhds hx,
    (h.regAt_smul a hu).eventuallyEq hs (congrArg (a • ·) e)]
    with y hy e' using (h.smul_bijective hy).1 e'

lemma divide {U : Opens X} (hle : U ≤ basic p a) (hs : t.RegOn U s) :
    ∃ r, t.RegOn U r ∧ ∀ x ∈ U, a • r x = s x := by
  choose! r hr using fun x hx ↦ (h.smul_bijective (hle hx)).2 (s x)
  refine ⟨r, fun x hx ↦ h.regAt_of_smul (hle hx) ((hs hx).congr ?_), hr⟩
  filter_upwards [U.isOpen.mem_nhds hx] with y hy using (hr y hy).symm

end AffineModel
end QC

/-! ## Models of sheaves on ringed spaces -/

universe u v w


/-! ## Affine opens of a ringed space -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Place
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Places and coordinates

Local model for resolution in characteristic zero: a smooth germ.
Every ring used in a test of equivalence will be geometric, i.e.,
the local ring at such a place. We give an elementary account of
order and marked ideals starting from any coordinate system;
here and in the next few files we concentrate on the local ring.

The `Place.A` synonym permits recovering the place automatically
in constructs like `Clean`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory

structure Place (k : Type) [Field k] [CharZero k] where
  X : Scheme.{0}
  x : X
  π : X ⟶ Sp k
  smooth : π.SmoothAt x

namespace Place

variable (P : Place k)

def A : Type := P.X.Os P.x

instance instCommRingA : CommRing P.A := inferInstanceAs (CommRing (P.X.Os P.x))
instance instIsLocalRingA : IsLocalRing P.A := inferInstanceAs (IsLocalRing (P.X.Os P.x))

abbrev m : Ideal P.A := IsLocalRing.maximalIdeal P.A

def scalar : k →+* P.A :=
  (P.π.pt (P.X.ptOs P.x)).toRingHom

variable {ι : Type}

def Coord (z : ι → P.A) : Prop := P.π.Coord P.x z
def Chart (z : ι → P.A) : Prop := P.π.Chart P.x z

abbrev Diff : Type := P.scalar.Tangent (RingHom.id _)


lemma scalar_eq :
    P.scalar = ((P.π.mapOs P.x).comp ((Sp k).ptOs (P.π P.x)).toRingHom : k →+* P.A) := by
  unfold scalar
  rw [Scheme.pt_ptOs, Sp.toRingHom_map]

variable {P} {z : ι → P.A} {κ : Type}

lemma coord_empty [IsEmpty ι] (z : ι → P.A) : P.Coord z :=
  Scheme.Hom.coord_empty.mpr P.smooth

end Place

variable {P : Place k} {H C : Ideal P.A} {c : ℕ} {ι : Type}

/-- Ideal of a smooth center of codimension `c`.
True for all `c` for the unit ideal. -/
def Clean (H : Ideal P.A) (c : ℕ) : Prop :=
  H ≠ ⊤ → ∃ z : Fin c → P.A, P.Coord z ∧ gen z = H

def Neat (H : Ideal P.A) : Prop := ∃ c, Clean H c

lemma Clean.neat (h : Clean H c) : Neat H := ⟨_, h⟩

lemma Place.Coord.clean_fin {z : Fin c → P.A} (hz : P.Coord z) : Clean (gen z) c :=
  fun _ => ⟨z, hz, rfl⟩

lemma clean_top : Clean (P := P) ⊤ c := fun h => (h rfl).elim

lemma clean_bot : Clean (P := P) ⊥ 0 :=
  fun _ => ⟨_, P.coord_empty 0, gen_empty _⟩

/-- Differential preserves ideal. -/
def Logs (δ : P.Diff) (H : Ideal P.A) : Prop :=
  ∀ ⦃x⦄, x ∈ H → δ x ∈ H

/-! ## Exchange -/

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Filtration
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Order in a clean flag

On a smooth subspace, consider order along a smaller smooth center.
We work in the ambient ring, representing the subspace by
its ideal `H` and the center by `C`. Here we define the filtration,
prove differential detection by the elementary Euler identity, and
prepare to show that order is additive.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P : Place k} {H C I J : Ideal P.A} {a b : P.A} {n m : ℕ}

def fil (H C : Ideal P.A) (n : ℕ) : Ideal P.A :=
  H ⊔ C ^ n

structure Sharp (H C : Ideal P.A) (n : ℕ) (a : P.A) : Prop where
  mem : a ∈ fil H C n
  notMem : a ∉ fil H C (n+1)

structure Flag (H C : Ideal P.A) : Prop where
  left : Neat H
  right : Neat C
  le : H ≤ C


/-! ## Euler's identity -/

/-! ## Products

Very roughly, a symbol killed in a product can be squared so as to
kill a derivative of the other factor, whose degree is lower.
Iterating, some power kills a nonzero scalar, so must vanish
(we check multiplication by scalars separately). This reduces to
excluding nilpotents, which we also do by induction.
-/

/-! ## Separation and primality -/

/-! ## Order of an ideal -/

/-- Exact order `n`. -/
structure Grade (H C : Ideal P.A) (n : ℕ) (I : Ideal P.A) : Prop where
  le : I ≤ fil H C n
  not_le : ¬ I ≤ fil H C (n+1)

/-! ## Order one -/

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Modulo
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Calculation modulo an ideal

Congruence of ideals after adding another (`Same`), and Cartier
ideals on a subspace (`Cuts`). We will use these to organize the
arithmetic of controlled transforms and monomial factors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {R : Type} [CommRing R] {H G I J I' J' : Ideal R}

variable {E : Ideal R} {a t : R}

/-- An ambient principal ideal that cuts out a divisor modulo H. -/
def Cuts (H E : Ideal R) : Prop :=
  (∃ e, van e = E) ∧ H.quotBy E ≤ H

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Move
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local moves

A single permissible modification of the ambient space,
as seen between two places. For testing purposes this can
also be passive (`C = ⊤`), increasing dimension or localizing.

Here we study the strict transform (`strict`) of a subspace
containing the center and the way clean flags transform.
Compatibility with a given resolution problem will be
additional conditions on the center, not baked into `Move`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

structure Move (P Q : Place k) where
  C : Ideal P.A
  φ : P.A →+* Q.A
  neat : Neat C
  scalar : φ.comp P.scalar = Q.scalar
  passive : C = ⊤ → ∀ {ι : Type} [Finite ι] {z}, P.Coord z → Q.Coord (φ ∘ z : ι → Q.A)
  isLocal : C ≠ ⊤ → IsLocalHom φ
  changeCoord : C ≠ ⊤ → ∀ {ι κ : Type} [Finite ι] [Finite κ]
    {z : ι → P.A} {w : κ → P.A}, P.Coord (Sum.elim z w) → gen z = C →
    ∃ (i : ι) (v : ι → Q.A),
      Q.Coord (Sum.elim v (φ ∘ w)) ∧ van (v i) = C.map φ ∧ φ (z i) = v i ∧
      ∀ j, j ≠ i → φ (z j) = v i * v j

namespace Move

variable {P Q : Place k} (s : Move P Q)
  {H I J K : Ideal P.A} {c d : ℕ}

def E : Ideal Q.A := s.C.map s.φ

def strict (H : Ideal P.A) : Ideal Q.A :=
  (H.map s.φ).quotBy s.E


/-! ## Controlled transform -/

def ctrl (H : Ideal P.A) (n : ℕ) (I : Ideal P.A) : Ideal Q.A :=
  (s.strict H ⊔ I.map s.φ).quotBy (s.E ^ n)

/-- Transformation law (doesn't require adding the subspace ideal). -/
def Carries (H : Ideal P.A) (n : ℕ) (I : Ideal P.A) (I' : Ideal Q.A) : Prop :=
  Same (s.strict H) (I.map s.φ) (s.E ^ n * I')

variable {n m : ℕ} {I' J' : Ideal Q.A}

lemma le_ctrl : s.strict H ≤ s.ctrl H n I :=
  le_sup_left.trans Ideal.le_quotBy

/-! ## Compatibility with clean orders -/

end Move

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Border
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normal crossings border

We use a label for each hypersurface of the border. An elementary
step retains all labels (as strict transforms) and appends a new
label for the exceptional divisor, even when empty. In particular
we have an unambiguous notion of the old border.

When studying a resolution problem carried by a smooth subspace,
some labels are frozen: the subspace is contained in those walls
and transverse to the rest. Centers can be thought of as the
same sort of subspace.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

@[ext]
structure Border (P : Place k) where
  n : ℕ
  wall : ℕ → Ideal P.A
  past : ∀ i, n ≤ i → wall i = ⊤
  clean : ∀ T : Finset ℕ, Clean (T.sup wall) T.card

variable {P Q : Place k} {H C I J : Ideal P.A} {c d : ℕ}
  {F S T : Finset ℕ} {i : ℕ}

namespace Border

variable (B : Border P)

def labels : Finset ℕ := Finset.range B.n

def zone (T : Finset ℕ) : Ideal P.A := T.sup B.wall

lemma zone_empty : B.zone ∅ = ⊥ := rfl

open Classical in
def active : Finset ℕ := B.labels.filter fun i => B.wall i ≠ ⊤

/-- Open stratum (no border). -/
def Bare : Prop := ∀ i, B.wall i = ⊤

end Border

variable {B : Border P}

/-- Transverse to all strata away from an excluded set F of labels. -/
def Meets (B : Border P) (F : Finset ℕ) (H : Ideal P.A) (c : ℕ) : Prop :=
  ∀ T, Disjoint F T → Clean (H ⊔ B.zone T) (c + T.card)

/-- The subspace fits into the border with frozen labels F. -/
structure Fits (B : Border P) (F : Finset ℕ) (H : Ideal P.A) (c : ℕ) : Prop where
  labels : F ⊆ B.labels
  le : B.zone F ≤ H
  meets : Meets B F H c

namespace Meets

lemma clean (h : Meets B F H c) : Clean H c := by
  simpa only [B.zone_empty, sup_bot_eq, Finset.card_empty, add_zero] using h ∅ (by simp)

end Meets

namespace Fits

lemma clean (h : Fits B F H c) : Clean H c := h.meets.clean

lemma neat (h : Fits B F H c) : Neat H := h.clean.neat

end Fits

/-! ## Crossing a border with a move -/

namespace Border

def after (B : Border P) (s : Move P Q) (S : Finset ℕ) (i : ℕ) : Ideal Q.A :=
  if i = B.n then s.E
  else if i ∈ S then s.strict (B.wall i)
  else (B.wall i).map s.φ

def Center (B : Border P) (S : Finset ℕ) (C : Ideal P.A) : Prop :=
  ∃ c, Fits B S C c


namespace Center

lemma neat (h : B.Center S C) : Neat C := h.choose_spec.neat

end Center

end Border

structure Cross (B : Border P) (B' : Border Q) (s : Move P Q) (S : Finset ℕ) : Prop where
  center : B.Center S s.C
  next : B'.n = B.n + 1
  wall : B'.wall = B.after s S

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Derivative
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Derivative ideals

Build derivative ideals relative to a clean space, for the coefficient
step of resolution. They detect order; also a division lemma along
a hypersurface of contact.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P : Place k} {H C I J : Ideal P.A} {a b : P.A}
  {n m : ℕ} {δ : P.Diff}

def D (H I : Ideal P.A) : Ideal P.A :=
  I ⊔ Ideal.span {b | ∃ δ : P.Diff, Logs δ H ∧ ∃ a ∈ I, δ a = b}

def jets (H : Ideal P.A) (n : ℕ) : Ideal P.A → Ideal P.A :=
  (D H)^[n]

/-! ## Division lemma -/

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Lift
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lifting derivations through moves

If `e` is exceptional, the multiple `e δ` of each derivation lifts.
This gives the two inclusions needed for the coefficient-ideal step:

* transforming derivatives gives part of the derivative ideal
  for the transformed problem;
* differential containments between adjacent coefficient levels
  persist in lifted directions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {H C I J K : Ideal P.A}
  {δ : P.Diff} {δ' : Q.Diff}

structure DiffIn (δ : P.Diff) (I J : Ideal P.A) : Prop where
  le : I ≤ J
  send : ∀ ⦃a⦄, a ∈ I → δ a ∈ J

namespace Move

variable (s : Move P Q)

structure Lifts (e : Q.A) (δ : P.Diff) (δ' : Q.Diff) : Prop where
  exceptional : van e = s.E
  eq : ∀ a, δ' (s.φ a) = e * s.φ (δ a)

end Move

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Problem
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The resolution game at a place

A problem records two ideals: ambient equations for a smooth subspace,
and a marked ideal on it (represented upstairs). Two problems are
equivalent if they have the same permissible centers and this remains
true after any sequence of permissible moves.

This local formulation means we need only elementary places and moves,
even though the equivalence ultimately serves a global glueing role.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

@[ext]
structure Problem (P : Place k) (m : ℕ+) where
  H : Ideal P.A
  I : Ideal P.A
  le : H ≤ I

variable {P Q : Place k} {m n : ℕ+}
  {B : Border P} {B' : Border Q} {c : ℕ} {F S : Finset ℕ}
  {p : Problem P m} {q : Problem P n} {s : Move P Q}
  {C : Ideal P.A}

namespace Problem

variable (p)

/-- The order condition along a center. -/
structure Accept (C : Ideal P.A) : Prop where
  le : p.H ≤ C
  order : p.I ≤ fil p.H C m

/-- We are on the cosupport. -/
abbrev Hit := p.Accept P.m

def turn (s : Move P Q) : Problem Q m where
  H := s.strict p.H
  I := s.ctrl p.H m p.I
  le := s.le_ctrl

variable {p}

def Simple (p : Problem P m) : Prop := p.H ≠ ⊤ → ¬ p.I ≤ fil p.H P.m (m+1)

/-- Exact test case: an actual smooth ideal raised to the marking power. -/
structure Pure (p : Problem P m) (W : Ideal P.A) : Prop where
  neat : Neat W
  le : p.H ≤ W
  eq : p.I = fil p.H W m

/-- Auxiliary constraint on centers used by the algorithm. -/
def Shield (p : Problem P m) (B : Border P) (C : Ideal P.A) : Prop :=
  B.Bare → C ≠ ⊤ → ∀ W, p.Pure W → C = W

end Problem

abbrev Simulation (k : Type) [Field k] [CharZero k] (m n : ℕ+) :=
  ∀ {P : Place k}, Border P → Problem P m → Problem P n → Prop

structure IsBisim (R : Simulation k m n) : Prop where
  accept : ∀ ⦃P B p q⦄, @R P B p q →
    ∀ ⦃S C⦄, B.Center S C → (p.Accept C ↔ q.Accept C)
  turn : ∀ ⦃P B p q⦄, @R P B p q →
    ∀ ⦃Q : Place k⦄ ⦃B' : Border Q⦄ ⦃s S⦄,
      Cross B B' s S → p.Accept s.C → R B' (p.turn s) (q.turn s)

def Similar (B : Border P) (p : Problem P m) (q : Problem P n) : Prop :=
  ∃ R : Simulation k m n, IsBisim R ∧ R B p q

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Probe
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probing a problem

This file and `Axis` implement the Hironaka trick: a similarity
forces equality of orders on the cosupport, at least when dimensions
and marks agree. We isolate the two geometric inputs as `Probes`.

Here we analyze the terminal phase of the probe: testing order
along a wall, in units of the mark. In `Axis` we build up a wall
of sufficiently high order.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {s : Move P Q}
  {H C I T : Ideal P.A} {c n : ℕ}

/-- Adding a variable with zero section T. -/
structure Move.Line (s : Move P Q) (T : Ideal Q.A) : Prop where
  passive : s.C = ⊤
  clean : ∀ ⦃H c⦄, Clean H c → Clean (H.map s.φ ⊔ T) (c+1)
  reflects : ∀ (H : Ideal P.A), (H.map s.φ ⊔ T).comap s.φ ≤ H

/-- Blowing up along C and observing at the strict transform of H.
Here C has codimension one more than H. -/
structure Move.Watch (s : Move P Q) (H C : Ideal P.A) : Prop where
  center : s.C = C
  reflects : (s.strict H ⊔ s.E).comap s.φ ≤ C

structure Probes (k : Type) [Field k] [CharZero k] : Prop where
  line : ∀ P : Place k, ∃ Q, ∃ s : Move P Q, ∃ T, s.Line T
  watch : ∀ {P : Place k} {H C T : Ideal P.A}, Clean T 1 → C = H ⊔ T →
    Neat H → Cuts H T → Neat C → C ≠ ⊤ →
    ∃ Q, ∃ s : Move P Q, s.Watch H C


end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Axis
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probing along an axis

We prove invariance of order under similarity, by adding a line
and repeatedly blowing up along the zero point on the axis.
Everything works also starting with a permissible center
instead of the closed point of the germ: order along the
center is invariant too.

Here is the count. Suppose p has order at least r+1, while
q has order at least r, with r at least the mark m.
After N blows there is a wall with p in order at least
N(r+1-m), a multiple of m if N was. Thus q is also in that
order by peeling the wall. This forces q's residual (after
removing a factor of degree N(r-m)) into order at least r+1
if N was chosen large. Working back down, control of derivative
ideals now gives order at least r+1 for q itself.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q} {s : Move P Q}
  {L C T I J : Ideal P.A} {F S : Finset ℕ} {c l d n : ℕ}
  {m : ℕ+} {p q : Problem P m}

namespace Axis

/-- p in residual order at least m+d after n steps. L is
the axis, T the transverse wall ideal (initially the zero section),
I the residual ideal. -/
structure Along (p : Problem P m) (L T I : Ideal P.A) (d n : ℕ) : Prop where
  le : p.H ≤ L
  factor : Same p.H p.I (T ^ (n*d) * I)
  order : I ≤ fil p.H L ((m:ℕ)+d)


end Axis

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Bound
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded problems

Assign weights to border labels, zero on the frozen ones.
A problem with bound r has a factorization with this border
monomial, the residual ideal having order at most r on the
cosupport.

Suitably controlled moves update this factorization, with the
residual ideal transforming at any marking subject to compatibility.
We will use this calculation both when lowering the bound and
later when stripping off monomials.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}

def weight (w : ℕ → ℕ) (S : Finset ℕ) : ℕ := ∑ i ∈ S, w i

/-- Weight condition on frozen labels. -/
def NullWeights (w : ℕ → ℕ) (F : Finset ℕ) : Prop := ∀ i ∈ F, w i = 0

def reweight (w : ℕ → ℕ) (n : ℕ) (S : Finset ℕ) (m a : ℕ) : ℕ → ℕ :=
  Function.update w n (weight w S + a - m)

def Border.mon (B : Border P) (w : ℕ → ℕ) : Ideal P.A :=
  ∏ i ∈ B.labels, B.wall i ^ w i

variable {H : Ideal P.A}

namespace Problem

def residual (p : Problem P m) (B : Border P) (w : ℕ → ℕ) : Ideal P.A :=
  p.I.quotBy (B.mon w)

structure Bound (p : Problem P m) (B : Border P) (F : Finset ℕ) (c : ℕ)
    (w : ℕ → ℕ) (r : ℕ) : Prop where
  fit : Fits B F p.H c
  null : NullWeights w F
  divides : p.I ≤ p.H ⊔ B.mon w
  low : p.Hit → ¬ p.residual B w ≤ fil p.H P.m (r+1)

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Contact
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Permitted centers and contact

The goal is to obtain a problem which is not Bad, using only Permitted
centers. The gentle mode is used with mark 1 and asks for a transverse
section at the end instead of empty cosupport. In this mode centers
must avoid points with a transverse section.

Simple problems admit a contact section; we allow an exceptional set of
labels for transversality, which will shrink.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

/-- Square of the maximal ideal on the deepest stratum, modulo H. -/
def Border.deep (B : Border P) (H : Ideal P.A) : Ideal P.A :=
  fil (H ⊔ B.zone B.active) P.m 2

namespace Problem

variable (p)

/-- This point needs improvement. -/
def Bad (B : Border P) (gentle : Prop) : Prop :=
  p.Hit ∧ (gentle → p.I ≤ B.deep p.H)

structure Permitted (B : Border P) (gentle : Prop) (C : Ideal P.A) : Prop where
  accept : p.Accept C
  shield : p.Shield B C
  bad : C ≠ ⊤ → p.Bad B gentle

def topJet : Ideal P.A := jets p.H ((m:ℕ)-1) p.I

def Contact (B : Border P) (R : Finset ℕ) (c : ℕ) : Prop :=
  ∃ t ∈ p.topJet, Meets B R (p.H ⊔ van t) (c+1)

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Coefficient
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficient descent

The lower dimensional problem determined by a section t of maximal
contact. For descent from mark m use the jets of orders j = 0 to m−1
with markings m−j; combine them with common mark m!.

We give a direct differential proof of equivalence. The coefficient
system itself needn't transform exactly as jets. We keep auxiliary
ideals K(j) that do transform exactly; they stay contained in jets,
and are related by a derivation transverse to the section. That is
enough both to test by restriction and to continue.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

def big (m : ℕ+) : ℕ+ := ⟨_, Nat.factorial_pos m⟩

def copies (m : ℕ+) (j : ℕ) : ℕ := (big m:ℕ) / ((m:ℕ)-j)

namespace Problem

variable {K : ℕ → Ideal P.A} {q : Problem P (big m)} {t : P.A} {j : ℕ}

/-- Weighted sum with marking big m. -/
def combined (m : ℕ+) (K : ℕ → Ideal P.A) : Ideal P.A :=
  (Finset.range m).sup fun j => K j ^ copies m j

def coeff (p : Problem P m) (V : Ideal P.A) : Problem P (big m) where
  H := p.H ⊔ V
  I := (p.H ⊔ V) ⊔ combined m (fun j => jets p.H j p.I)
  le := le_sup_left

/-- Certificate that q still represents coefficient descent from p. -/
structure Expansion (p : Problem P m) (q : Problem P (big m)) where
  neat : Neat p.H
  neat' : Neat q.H
  t : P.A
  mem : t ∈ p.topJet
  eq : q.H = p.H ⊔ van t
  K : ℕ → Ideal P.A
  first : K 0 = p.I
  formula : q.I = q.H ⊔ combined m K
  sub : ∀ j < (m:ℕ), K j ≤ jets p.H j p.I
  diff : q.H ≠ ⊤ → ∃ δ : P.Diff, Logs δ p.H ∧ IsUnit (δ t) ∧
    ∀ (j : ℕ), j+1 < (m:ℕ) → DiffIn δ (K j) (K j ⊔ K (j+1))

def Expands (p : Problem P m) (q : Problem P (big m)) : Prop := Nonempty (Expansion p q)

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Geom
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

def site {x : X} (h : π.SmoothAt x) : Place k := ⟨X, x, π, h⟩

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Companion
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The companion problem

At a positive bound r, we create a new problem asking to
lower that bound. The companion tests both the original
ideal at the original marking and the residual ideal at r.
Using intrinsicness of order it is compatible with similarity.
Crucially it is simple, since the residual ideal already has
order at most r on the cosupport.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}
  {r : ℕ+}

namespace Problem

def companion (p : Problem P m) (B : Border P) (w : ℕ → ℕ)
    (r : ℕ+) : Problem P (m*r) where
  H := p.H
  I := p.H ⊔ (p.I ^ (r:ℕ) ⊔ p.residual B w ^ (m:ℕ))
  le := le_sup_left

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Start
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The initial center

Eventually the jet ideal is either the subspace ideal or the unit ideal.
This stabilization is open and, for sufficiently high jet level, transfers
across similarity. At a common such level the jet ideal is a well-defined
permissible center, and the transforms over it have bounded order.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

namespace Problem

variable {r : ℕ}

def start (p : Problem P m) (r : ℕ) : Ideal P.A := jets p.H r p.I

def Ready (p : Problem P m) (r : ℕ) : Prop := p.start r = p.H ∨ p.start r = ⊤

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Strip
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Endgame for bounded problems

If a set T of nonfrozen labels has weight at least m,
its stratum within the subspace H is an intrinsic permissible center.
At final bound zero, we can strip away such strata until there are none.
In gentle mode we use final bound one; T may be taken of size one and
the move along a codimension one stratum preserves linear terms.
This file gives the local calculus for these steps.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}

open Classical in
def stop (gentle : Prop) : ℕ := if gentle then 1 else 0

structure Heavy (m : ℕ+) (F : Finset ℕ) (w : ℕ → ℕ) (T : Finset ℕ) : Prop where
  disjoint : Disjoint F T
  weight_ge : (m:ℕ) ≤ weight w T

namespace Problem

def stratum (p : Problem P m) (B : Border P) (T : Finset ℕ) : Ideal P.A :=
  p.H ⊔ B.zone T

variable {r t : ℕ}

/-! ## Termination measure for stripping -/

structure Hot (p : Problem P m) (B : Border P) (F : Finset ℕ)
    (w : ℕ → ℕ) (t : ℕ) (T : Finset ℕ) : Prop where
  heavy : Heavy m F w T
  ge : ∀ i ∈ T, t ≤ w i
  proper : p.stratum B T ≠ ⊤

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Wall
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clearing a wall

To upgrade a contact across an old border label, cut by
that wall (adding its marked power), then descend the cut
problem via coefficient expansion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

namespace Problem

def cut (p : Problem P m) (B : Border P) (i : ℕ) : Problem P m where
  H := p.H
  I := p.I ⊔ (B.wall i) ^ (m:ℕ)
  le := p.le.trans le_sup_left

def wallCoeff (p : Problem P m) (B : Border P) (i : ℕ) : Problem P (big m) :=
  (p.cut B i).coeff (B.wall i)

structure Wall (p : Problem P m) (B : Border P) (i : ℕ)
    (q : Problem P (big m)) : Prop where
  space : q.H = p.H ⊔ B.wall i
  expands : (p.cut B i).Expands q

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Wedge_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exterior powers: auxiliary API

We use Mathlib's exterior powers `⋀[R]^n M` behind a semireducible
wrapper `Wedge R n M`, to reduce the cost of typeclass inference
and kernel checking. We re-export basic API; see `Wedge.wedge` for
the generator map (named `ιMulti` in Mathlib).

We additionally give
* `Wedge.induction` and `Wedge.ext` (also for semilinear maps),
* `Wedge.congr` and semilinear variants of `map` and `lift`,
* `Wedge.mul`: the wedge product as a bilinear map, with flexible indices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Wedge

variable {R : Type*} [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]
  {S : Type*} [CommRing S] {σ : R →+* S}
  {P : Type*} [AddCommGroup P] [Module S P]
  {Q : Type*} [AddCommGroup Q] [Module S Q]
  {a b n : ℕ}

lemma ext {f g : Wedge R n M →ₛₗ[σ] P}
    (h : ∀ v, f (wedge R n v) = g (wedge R n v)) :
    f = g := by
  apply LinearMap.ext
  intro x
  induction x using Wedge.induction with
  | zero => rw [map_zero, map_zero]
  | ι => exact h _
  | add _ _ a b => rw [map_add, map_add, a, b]
  | smul _ _ a => rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, a]

lemma map_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Function.Surjective (map n f) :=
  exteriorPower.map_surjective hf

@[simp] lemma zeroEquiv_wedge (v : Fin 0 → M) : zeroEquiv R M (wedge R 0 v) = 1 :=
  exteriorPower.zeroEquiv_ιMulti v

@[simp] lemma oneEquiv_wedge (v : Fin 1 → M) : oneEquiv R M (wedge R 1 v) = v 0 :=
  exteriorPower.oneEquiv_ιMulti v

end Wedge
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Wedge_Basis
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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
def basis [LinearOrder ι] (n : ℕ) (b : Basis ι R M) :
    Basis (powersetCard ι n) R (Wedge R n M) :=
  b.exteriorPower n

lemma basis_apply [LinearOrder ι] (b : Basis ι R M) (s : powersetCard ι n) :
    basis n b s = wedge R n (b ∘ powersetCard.ofFinEmbEquiv.symm s) :=
  exteriorPower.basis_apply ..

lemma basis_top_apply (b : Basis (Fin n) R M) (s : powersetCard (Fin n) n) :
    basis n b s = wedge R n b := by
  have : Subsingleton (powersetCard (Fin n) n) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [powersetCard.card]; simp)).1
  rw [Subsingleton.elim s (powersetCard.ofFinEmbEquiv ((OrderIso.refl _).toOrderEmbedding)), basis_apply,
    Equiv.symm_apply_apply]
  rfl

lemma ext_top (b : Basis (Fin n) R M) {S : Type*} [CommRing S] {N : Type*}
    [AddCommGroup N] [Module S N] {σ : R →+* S} {f g : Wedge R n M →ₛₗ[σ] N}
    (h : f (wedge R n b) = g (wedge R n b)) :
    f = g :=
  (basis n b).ext fun _ ↦ by rwa [basis_top_apply]
def volume (b : Basis (Fin n) R M) : Wedge R n M ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap (lift b.det) (LinearMap.toSpanSingleton _ _ (wedge R n b))
    (LinearMap.ext_ring (by simp [Basis.det_self]))
    (ext_top b (by simp [Basis.det_self]))

@[simp] lemma volume_wedge (b : Basis (Fin n) R M) (v : Fin n → M) :
    volume b (wedge R n v) = b.det v :=
  lift_wedge ..

@[simp] lemma volume_symm_apply (b : Basis (Fin n) R M) (r : R) :
    (volume b).symm r = r • wedge R n b := rfl

end OAI.NumberTheory.Transcendence.Wedge
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MatrixApprox_PiKronecker
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

variable [DecidableEq ι]

theorem piKronecker_split (A : ∀ i, Matrix (μ i) (ν i) R) (i) :
    piKronecker A =
      (kronecker (A i) (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  ext
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i

theorem piKronecker_update (A : ∀ i, Matrix (μ i) (ν i) R) (i B) :
    piKronecker (update A i B) =
      (kronecker B (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  rw [piKronecker_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update A i B j) = (fun j : {j // j ≠ i} => A j) from
      funext fun j => update_of_ne j.prop ..]

end

/-! ## Tensor coordinates -/

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MumfordTate_Refine_Sign
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Oriented cubes

Sign convention: deleting i from a has sign (-1)^(number of j < i in a).
This convention identifies axis splitting with a mapping cone,
after twisting the upper face (vertices containing i) by the
same signs.
-/

section
noncomputable section
open CategoryTheory Opposite
namespace OAI.NumberTheory.Transcendence.Cube

variable {ι : Type}


variable [LinearOrder ι]

theorem δ_support {a b : Cube ι} (h : δ a b ≠ 0) : ∃ i ∈ a.unop, erase a i = b := by
  obtain ⟨i,hi,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,hi, of_not_not (fun n ↦ hn (ite_eq_right n))⟩

theorem subset_of_δ {a b : Cube ι} (h : δ a b ≠ 0) : b.unop ⊆ a.unop := by
  obtain ⟨i,_,rfl⟩ := δ_support h
  exact erase_subset _ _

theorem card_of_δ {a b : Cube ι} (h : δ a b ≠ 0) : a.unop.card = b.unop.card + 1 := by
  obtain ⟨i,hi,rfl⟩ := δ_support h
  exact (Finset.card_erase_add_one hi).symm

/-! ## Splitting off one axis -/

variable {i : ι}

theorem δ_lower_upper (a b : Cube (Rest i)) :
    δ ((lower i).obj a) ((upper i).obj b) = 0 :=
  of_not_not fun n ↦ lower_missing a (subset_of_δ n (upper_here b))

theorem δ_upper_mul (a b : Cube (Rest i)) :
    δ ((upper i).obj a) ((upper i).obj b) * twist b = twist a * (-δ a b) := by
  unfold δ
  rw [sum_upper, erase_hinge, ite_eq_right (upper_ne_lower _ _).symm, zero_add,
    Finset.sum_mul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  simp only [erase_upper, (upper_injective i).eq_iff]
  by_cases e : erase a j = b
  · rw [ite_eq_left e, ite_eq_left e]
    subst b
    have h := sign_swap ((upper_mem j a).mpr hj) (upper_here a) j.2
    rw [erase_upper, erase_hinge, sign_lower] at h
    exact h
  · simp [e]

theorem twist_mul_δ_upper (a b : Cube (Rest i)) :
    twist a * δ ((upper i).obj a) ((upper i).obj b) = (-δ a b) * twist b := by
  rw [← mul_one (δ _ _), ← twist_sq b, ← mul_assoc (δ ..), δ_upper_mul,
    ← mul_assoc, ← mul_assoc, twist_sq, one_mul]

end OAI.NumberTheory.Transcendence.Cube
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_PeriodRelations_Nagata_Ideal
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

lemma factor_principal {R : Type} [CommRing R] [IsLocalRing R] {I J : Ideal R}
    (h : PrincipalCartier (I * J)) : PrincipalCartier I := by
  have hn := h.not_le_maximal_mul
  rw [Ideal.mul_le] at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,hn⟩ := hn
  have le : I * J ≤ Ideal.span {a * b} := by
    by_contra e
    exact hn (h.le_maximal_mul ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mul_mem_mul ha hb)) e (Ideal.mem_span_singleton_self _))
  obtain ⟨ha', hb'⟩ := mul_mem_nonZeroDivisors.mp (h.of_le_span le)
  refine ⟨a, ha', le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ha)⟩
  intro x hx
  obtain ⟨c,e⟩ := Ideal.mem_span_singleton.mp (le (Ideal.mul_mem_mul hx hb))
  exact Ideal.mem_span_singleton.mpr ⟨c,
    (mul_cancel_right_mem_nonZeroDivisors hb').mp (e.trans (mul_right_comm ..))⟩

/-! ## A two-open cover after blow-up -/

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_PeriodRelations_Nagata_Denominators
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

lemma pr_fg (a : Γ(X, ⊤)) : (pr a).FG :=
  fun _ => Ideal.FG.map (Submodule.fg_span_singleton a) _

section

variable {J : Type}

lemma generators [IsAffine X] [IsAffine Y] (f : Y ⟶ X) [LocallyOfFiniteType f] :
    ∃ S : Finset Γ(Y, ⊤), Generates f (fun j : S => j.val) := by
  have h := f.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) (by simp)
  rw [Hom.appLE_top] at h
  let := f.appTop.hom.toAlgebra
  change Algebra.FiniteType Γ(X, ⊤) Γ(Y, ⊤) at h
  obtain ⟨⟨S,hS⟩⟩ := h
  refine ⟨S, fun R hs ha b => ?_⟩
  have hb : b ∈ Algebra.adjoin Γ(X, ⊤) (S : Set Γ(Y, ⊤)) := hS.ge Algebra.mem_top
  exact Algebra.adjoin_induction (p := fun x _ => x ∈ R) (fun x hx => hs ⟨x,hx⟩)
    ha (fun _ _ _ _ => R.add_mem) (fun _ _ _ _ => R.mul_mem) hb

end

/-- Principalizing K suffices to lift locally under a point of the
strict transform over y. -/
def GoodAt (f : Y ⟶ X) (K : X.IdealSheafData) (y : Y) : Prop :=
  ∀ {T Z : Scheme} (p : T ⟶ X) (v : Z ⟶ T) (q : Z ⟶ Y), v ≫ p = q ≫ f →
    (K.comap p).IsCartier → (K.comap (v ≫ p)).IsCartier →
    ∀ z, q z = y → LocalLift f p (v z)

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_PeriodRelations_Nagata_Modification
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Opening up a morphism

An elementary special case of flattening; `prepare` makes a modification
an open immersion after blowing up. No noetherian or finite presentation
assumption is needed.
-/

section

open AlgebraicGeometry CategoryTheory Limits Filter Topology
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

noncomputable section

variable {X Y Z T : Scheme.{0}}

lemma GoodAt.of_chart {f : Y ⟶ X} {K : X.IdealSheafData} {A : X.Opens} {B : Y.Opens}
    (g : (B : Scheme) ⟶ A) (e : g ≫ A.ι = B.ι ≫ f)
    (h : ∀ b, GoodAt g (K.comap A.ι) b) (y : Y) (hy : y ∈ B) :
    GoodAt f K y := by
  intro T Z p v q w hc hc' z hz
  let W := q ⁻¹ᵁ B
  let V := p ⁻¹ᵁ A
  obtain ⟨q',eq⟩ := factor_open (W.ι ≫ q) B (fun b => b.2)
  have e₁ : (W.ι ≫ v) ≫ p = (q' ≫ g) ≫ A.ι := by
    rw [Category.assoc, w, Category.assoc, e, ← Category.assoc q', eq, Category.assoc]
  obtain ⟨v',ev⟩ := factor_open (W.ι ≫ v) V (fun b => by
    change p _ ∈ A
    rw [← Hom.comp_apply, e₁, Hom.comp_apply]
    exact ((q' ≫ g) b).2)
  let z' : (W : Scheme) := ⟨z, show q z ∈ B by rwa [hz]⟩
  have w' : v' ≫ (p ∣_ A) = q' ≫ g := by
    rw [← cancel_mono A.ι, Category.assoc, morphismRestrict_ι, ← e₁,
      ← Category.assoc, ev]
  obtain ⟨S,i,_,⟨s,hs⟩,r,er⟩ := h _ _ _ _ w' (by
    rw [← IdealSheafData.comap_comp, morphismRestrict_ι, IdealSheafData.comap_comp]
    exact hc.comap _) (by
    rw [← IdealSheafData.comap_comp, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, ev, Category.assoc, IdealSheafData.comap_comp]
    exact hc'.comap _) z' rfl
  refine ⟨S,i ≫ V.ι,inferInstance,⟨s,?_⟩,r ≫ B.ι,?_⟩
  · rw [Hom.comp_apply, hs, ← Hom.comp_apply, ev]; rfl
  · rw [Category.assoc, ← e, ← Category.assoc, er, Category.assoc,
      morphismRestrict_ι, Category.assoc]

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_PeriodRelations_Nagata_Graph
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Attaching a neighbor and constructing an open extension

If U admits a compactification and is glued in a separated fashion to V along W,
we can "attach" V: i.e., make a choice of compactification containing, as an open,
a modification of V, whose overlap with U is exactly W. Take a graph closure
and apply preparation.

Separating U from this attached open after a further blow-up gives an open extension.
This is a neighborhood A of U in a compactification, with a closed core in A
cutting out U ∖ W on U, such that the same gluing with V works with U replaced
by A.
-/

section

open AlgebraicGeometry CategoryTheory Limits Filter Topology
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

noncomputable section

variable {X Y Z T : Scheme.{0}}

variable {U V W P S : Scheme.{0}}

lemma ext_dense [Y.IsSeparated] (r : T ⟶ X) [IsSchemeTheoreticallyDominant r] {f g : X ⟶ Y}
    (h : r ≫ f = r ≫ g) : f = g :=
  IsSchemeTheoreticallyDominant.ext (terminal.from _) (by ext) r h

lemma Graph.pull [X.IsSeparated] {i : W ⟶ U} {j : W ⟶ V} {a : U ⟶ X} {b : V ⟶ X}
    (sq : IsPullback i j a b) : Graph i j := by
  intro Y Z r _ w u v e f
  exact sq.exists_lift u v (ext_dense r (by simp only [← Category.assoc,e,f]; simp [sq.w]))

lemma Graph.proper (i : W ⟶ U) (j : W ⟶ V) [U.IsSeparated]
    [IsOpenImmersion i] [IsProper j] : Graph i j := by
  let p := terminal.from U
  let q := terminal.from V
  let k : W ⟶ pullback p q := pullback.lift i j (by ext)
  have l : k ≫ pullback.fst _ _ = i := pullback.lift_fst ..
  have r : k ≫ pullback.snd _ _ = j := pullback.lift_snd ..
  have : IsImmersion (k ≫ pullback.fst _ _) := by rw [l]; infer_instance
  have := IsImmersion.of_comp k (pullback.fst ..)
  have : IsProper (k ≫ pullback.snd _ _) := by rw [r]; infer_instance
  have := IsProper.of_comp k (pullback.snd ..)
  have : IsClosedImmersion k := ⟨⟨k.isEmbedding,k.isClosedMap.isClosed_range⟩⟩
  intro X Y d _ w a b e f
  obtain ⟨z,hz⟩ := IsSchemeTheoreticallyDominant.exists_lift d (pullback.lift a b (by ext)) w k
    (by ext1 <;> simp [pullback.lift_fst,pullback.lift_snd,l,r,e,f])
  exact ⟨z, by rw [← l, ← Category.assoc, hz, pullback.lift_fst],
    by rw [← r, ← Category.assoc, hz, pullback.lift_snd]⟩

lemma to_range [X.IsSeparated] (w : W ⟶ X) [IsOpenImmersion w]
    [IsSchemeTheoreticallyDominant w] [QuasiCompact w] (L : X.Opens)
    (h : ∀ {Y : Scheme} (r : Y ⟶ L) [IsSchemeTheoreticallyDominant r]
       (u : Y ⟶ W), r ≫ L.ι = u ≫ w → ∃ z : (L : Scheme) ⟶ W, r ≫ z = u) :
    L ≤ w.opensRange := by
  have := IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict w L).flip
  obtain ⟨z,e⟩ := h _ _ (morphismRestrict_ι w L)
  have ez : z ≫ w = L.ι := ext_dense (w ∣_ L) (by rw [← Category.assoc, e, morphismRestrict_ι])
  exact fun x hx => ⟨z ⟨x,hx⟩, congrArg (fun a : (L : Scheme) ⟶ X => a ⟨x,hx⟩) ez⟩

lemma Bridge.closure [X.IsSeparated] {i : W ⟶ U} {j : W ⟶ V} {c : U ⟶ P}
    [IsOpenImmersion c] [IsOpenImmersion j] (g : Graph i j)
    {w : W ⟶ X} [IsOpenImmersion w] [IsSchemeTheoreticallyDominant w] [QuasiCompact w]
    {k : X ⟶ P} {t : X ⟶ V} (l : w ≫ k = i ≫ c) (r : w ≫ t = j) : Bridge i j c w k t := by
  refine ⟨l,r,le_antisymm (to_range w _ ?_) (into l),
    le_antisymm (to_range w _ ?_) (into (r.trans (Category.id_comp _).symm))⟩
  · intro Y d _ u e
    let L := k ⁻¹ᵁ c.opensRange
    obtain ⟨a,ea⟩ := factor (L.ι ≫ k) c fun x => x.2
    have eb : d ≫ L.ι ≫ t = u ≫ j := by rw [← Category.assoc,e,Category.assoc,r]
    obtain ⟨z,-,ez⟩ := g d u a _ (by rw [← cancel_mono c,Category.assoc,ea,
      ← Category.assoc,e,Category.assoc,l,Category.assoc]) eb
    exact ⟨z,by rw [← cancel_mono j,Category.assoc,ez,eb]⟩
  · intro Y d _ u e
    let L := t ⁻¹ᵁ j.opensRange
    obtain ⟨z,ez⟩ := factor (L.ι ≫ t) j fun x => x.2

    exact ⟨z,by rw [← cancel_mono j,Category.assoc,ez,← Category.assoc,e,Category.assoc,r]⟩

lemma bridge [S.IsSeparated] [V.IsSeparated] [CompactSpace W] {i : W ⟶ U} {j : W ⟶ V}
    {c : U ⟶ P} [IsOpenImmersion c] [IsOpenImmersion j] (g : Graph i j)
    {π : P ⟶ S} [IsProper π] {v : V ⟶ S} (e : (i ≫ c) ≫ π = j ≫ v) :
    ∃ (R : Scheme) (w : W ⟶ R) (_ : IsOpenImmersion w) (k : R ⟶ P) (t : R ⟶ V),
      IsProper t ∧ k ≫ π = t ≫ v ∧ Bridge i j c w k t := by
  let f := pullback.lift _ _ e
  have : IsImmersion (f ≫ pullback.snd _ _) := by rw [pullback.lift_snd]; infer_instance
  have := IsImmersion.of_comp f (pullback.snd ..)
  have := sep (pullback.snd π v)
  have := sep f.imageι
  refine ⟨_,f.toImage,inferInstance,f.imageι ≫ pullback.fst _ _,f.imageι ≫ pullback.snd _ _,
    inferInstance,by simp only [Category.assoc,pullback.condition],
    .closure g (by rw [Hom.toImage_imageι_assoc,pullback.lift_fst])
      (by rw [Hom.toImage_imageι_assoc,pullback.lift_snd])⟩

/-! ## Building the common modification

After constructing the open extension A on the U side, use the attachment lemma
the other way around to get a bridge, open in a compactification of V,
with a proper map to A. We can arrange that this map is an iso over the
collar (complement in A of the core), by preparing it there.
-/

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_PeriodRelations_Nagata_Gluing
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Contracting one side of the common modification

Glue along the collar and check properness. This gives the union
lemma for compactifications.
-/

section

open AlgebraicGeometry CategoryTheory Limits Filter Topology
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

noncomputable section

variable {X Y Z T : Scheme.{0}}

variable {U V W P S : Scheme.{0}}

lemma closed_local (f : X ⟶ Y) [Mono f] (L : Y.Opens)
    (h : ∀ {T Z : Scheme} (r : T ⟶ Z) [IsSchemeTheoreticallyDominant r]
      (x : T ⟶ X) (y : Z ⟶ Y), r ≫ y = x ≫ f → (∀ z, y z ∈ L) →
        ∃ i : Z ⟶ X, i ≫ f = y) :
    IsClosedImmersion (f ∣_ L) := by
  let g := f ∣_ L
  obtain ⟨i,ei⟩ := h g.toImage (f ⁻¹ᵁ L).ι (g.imageι ≫ L.ι)
    (by rw [Hom.toImage_imageι_assoc]; exact morphismRestrict_ι f L)
    (fun z => (g.imageι z).2)
  obtain ⟨j,l,m⟩ := (isPullback_morphismRestrict f L).exists_lift _ _ ei.symm
  have : IsIso g.toImage := ⟨j,
    by rw [← cancel_mono (f ⁻¹ᵁ L).ι, Category.assoc,m, Category.id_comp,
      ← cancel_mono f, Category.assoc, ei, Hom.toImage_imageι_assoc]; exact morphismRestrict_ι f L,
    by rw [← cancel_mono g.imageι, Category.assoc, Hom.toImage_imageι, Category.id_comp]; exact l⟩
  change IsClosedImmersion g; rw [← g.toImage_imageι]; infer_instance

lemma diag_local (f : X ⟶ S) {i : W ⟶ U} {j : W ⟶ V} {a : U ⟶ X} {b : V ⟶ X}
    [IsOpenImmersion a] [IsOpenImmersion b] (sq : IsPullback i j a b) (g : Graph i j)
    {x : (pullback f f : Scheme)} (l : pullback.fst f f x ∈ Set.range a) (r : pullback.snd f f x ∈ Set.range b) :
    ∃ L, x ∈ L ∧ IsClosedImmersion ((pullback.diagonal f) ∣_ L) := by
  refine ⟨pullback.fst f f ⁻¹ᵁ a.opensRange ⊓ pullback.snd f f ⁻¹ᵁ b.opensRange,
    ⟨l,r⟩, closed_local _ _ ?_⟩
  intro T Z d _ t y e hy
  obtain ⟨u,eu⟩ := factor (y ≫ pullback.fst ..) a (fun z => (hy z).1)
  obtain ⟨v,ev⟩ := factor (y ≫ pullback.snd ..) b (fun z => (hy z).2)
  obtain ⟨w,l,r⟩ := sq.exists_lift (d ≫ u) (d ≫ v) (by
    rw [Category.assoc, Category.assoc, eu, ev, ← Category.assoc, ← Category.assoc d y, e]; simp)
  obtain ⟨k,rfl,rfl⟩ := g d w u v l.symm r.symm
  refine ⟨(k ≫ i) ≫ a, pullback.hom_ext (by simpa using eu) ?_⟩
  simpa [sq.w] using ev

lemma Union.sep [U.IsSeparated] [V.IsSeparated] {i : W ⟶ U} {j : W ⟶ V}
    {a : U ⟶ X} {b : V ⟶ X} [IsOpenImmersion a] [IsOpenImmersion b]
    (h : Union i j a b) (g : Graph i j) (f : X ⟶ S) : IsSeparated f := by
  constructor
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
  have self {T} (a : T ⟶ X) [Mono a] : IsPullback (𝟙 T) (𝟙 T) a a :=
    .of_horiz_isIso_mono ⟨rfl⟩
  intro x
  rcases h.cov (pullback.fst f f x) with l|l <;> rcases h.cov (pullback.snd f f x) with r|r
  · exact diag_local f (self a) (Graph.proper (𝟙 _) (𝟙 _)) l r
  · exact diag_local f h.pb g l r
  · exact diag_local f h.pb.flip (Graph.flip g) l r
  · exact diag_local f (self b) (Graph.proper (𝟙 _) (𝟙 _)) l r

variable {Q A B : Scheme.{0}}

/-- Contract Q along the given proper map on B. The result is still proper,
absorbs A and is locally unchanged off the inverse image of the core.
We record this last conclusion as preservation of any open subspace V there. -/
lemma contract [S.IsSeparated] [A.IsSeparated] {α : A ⟶ S} [LocallyOfFiniteType α]
    {C : A.Opens} (core : Core α C)
    {k : B ⟶ Q} [IsOpenImmersion k] {t : B ⟶ A} [IsProper t] [IsIso (t ∣_ C)]
    {π : Q ⟶ S} [IsProper π] (e : k ≫ π = t ≫ α)
    (c : V ⟶ Q) [IsOpenImmersion c] (hc : k ⁻¹ᵁ c.opensRange ≤ t ⁻¹ᵁ C) :
    ∃ (N : Scheme) (a : A ⟶ N) (_ : IsOpenImmersion a) (n : Q ⟶ N) (s : N ⟶ S),
      IsProper s ∧ a ≫ s = α ∧ n ≫ s = π ∧
      k ≫ n = t ≫ a ∧ n ⁻¹ᵁ a.opensRange = k.opensRange ∧ IsOpenImmersion (c ≫ n) := by
  let L := t ⁻¹ᵁ C
  obtain ⟨D,eq,cov⟩ := outer k (π := π) (L := L) (by rw [e]; exact core.pull t)
  obtain ⟨j,ej⟩ := factor_open (L.ι ≫ k) D (fun z => eq.ge z.2)
  have := oi j D.ι (by rw [ej]; infer_instance)

  have old : Union L.ι j k D.ι := ⟨(IsOpenImmersion.isPullback j L.ι D.ι k ej.symm
    (by rw [Opens.opensRange_ι,Opens.opensRange_ι,eq])).flip,
    fun q => (cov q).imp_right (fun h => ⟨⟨q,h⟩,rfl⟩)⟩
  have := sep π
  have := sep D.ι
  have : IsOpenImmersion (L.ι ≫ t) := OpenOver.of_iso (inferInstance : IsIso (t ∣_ C))
  obtain ⟨N,a,d,_,_,h⟩ := glue (L.ι ≫ t) j
  obtain ⟨s,sa,sd⟩ := h.desc (u := α) (v := D.ι ≫ π) (by
    rw [Category.assoc, ← e, ← Category.assoc, ← ej, Category.assoc])
  have := h.lft s (by rw [sa]; infer_instance) (by rw [sd]; infer_instance)
  have := h.sep (Graph.flip (Graph.base (Graph.proper k t) old.pb.flip rfl)) s
  obtain ⟨n,nk,nd⟩ := old.desc ((Category.assoc L.ι t a).symm.trans h.pb.w)
  have ns : n ≫ s = π := old.ext
    (by rw [← Category.assoc,nk,Category.assoc,sa,e]) (by rw [← Category.assoc,nd,sd])

  have : UniversallyClosed s := by
    obtain ⟨Z,z,hz,r⟩ := core
    apply uc s (z ≫ a) n (by rw [Category.assoc,sa]; exact hz) (by rw [ns]; infer_instance)

    intro x
    rcases h.cov x with ⟨x,rfl⟩|⟨y,rfl⟩
    · by_cases hx : x ∈ C
      · obtain ⟨y,hy⟩ := (t ∣_ C).surjective ⟨x,hx⟩
        have he : t (L.ι y) = x := by
          rw [← Hom.comp_apply, ← morphismRestrict_ι, Hom.comp_apply,hy]; rfl
        exact .inr ⟨k (L.ι y), by rw [← Hom.comp_apply, nk, Hom.comp_apply, he]⟩
      obtain ⟨y,rfl⟩ := r.ge hx
      exact .inl ⟨y,rfl⟩
    exact .inr ⟨D.ι y,by rw [← Hom.comp_apply,nd]⟩
  refine ⟨_,a,inferInstance,n,s,⟨⟩,sa,ns,nk,le_antisymm ?_ (into nk),?_⟩
  · intro q hq
    rcases old.cov q with h | ⟨x,rfl⟩
    · exact h
    change (D.ι ≫ n) x ∈ a.opensRange at hq
    rw [nd] at hq
    exact (range_pb old.pb).ge ((range_pb h.pb).le hq)
  · have l : k ⁻¹ᵁ c.opensRange ≤ k ⁻¹ᵁ D := hc.trans eq.ge
    obtain ⟨v,ev⟩ := factor_open c D (fun x =>
      (cov (c x)).elim (by rintro ⟨b,hb⟩; rw [← hb]; exact l ⟨x,hb.symm⟩) id)
    have := oi v D.ι (by rw [ev]; infer_instance)
    rw [← ev,Category.assoc,nd]; infer_instance

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Layout_Restrictions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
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

/-- Exponential units (base two). We test only nonempty finite formats. -/
structure Profile where
  ρ {X : Type} (L : Layout Plane X) (T : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (T) : 0 ≤ ρ L T
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U} :
    L.Res T M U → ρ M U ≤ ρ L T
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (T) :
    ρ (Layout.pi L) (tpi T) = ∏ i, ρ (L i) (T i)
  weak (s : Finset Plane) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X), L.supp ⊆ s →
    ∀ {I} [Fintype I] [Nonempty I] (T : I → X → ℂ), ∃ i,
      ρ L (∑ i, T i) ≤ ρ L (T i) * 2 ^ (c * bits I)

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

def log (L : Layout Plane X) (T : X → ℂ) := Real.logb 2 (v.ρ L T)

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

lemma shared_ne (J I : Type) [Nonempty I] : shared J I ℂ ≠ 0 := fun h => by
  simpa [shared] using congrFun h (fun _ => Classical.arbitrary I)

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

abbrev fiber (f : Fin n → I) := {g // wordType g = wordType f}

abbrev word (t : I → X → ℂ) (f : Fin n → I) := tpi (fun j => t (f j))

def weight (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) (f : Fin n → I) :=
  v.ρ (L.pow n) (word t f) * 2 ^ (v.overhead s * bits (fiber f))

omit [Finite X] [Nonempty X] in
lemma pow_words (t : I → X → ℂ) (n : ℕ) :
    tpow (∑ i, t i) n = ∑ f, word t f := by
  funext x
  simp [word, Fintype.prod_sum]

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
-- module Solutions.OAIQ843VT.Transcendence_PeriodRelations_Score_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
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

/-- Additive score: sum of per-site contributions (and a constant). -/
def IsScore (L : Layout S X) (s : X → ℝ) : Prop :=
  L.Pure (fun x => Multiplicative.ofAdd (s x))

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

/-- A price witnessed by a pure mask and lower bound on its scores. -/
def Hit (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ)
    (r : ℝ) : Prop :=
  ∃ (M : X → ℂ) (c : ℝ), L.Pure M ∧
    (∀ x, M x ≠ 0 → c ≤ s x) ∧ r = v.ρ L (T * M) * Real.exp c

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

lemma Hit.nonneg (h : Hit v L T s r) : 0 ≤ r := by
  obtain ⟨M, c, -, -, rfl⟩ := h
  exact mul_nonneg (v.nonneg ..) (Real.exp_pos _).le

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

end OAI.NumberTheory.Transcendence.PeriodRelations.Score
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_PeriodRelations_Score_Sectors
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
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

lemma sect_local :
    (L.pow n).Local (Layout.shared (fun k : Keys L => k.1.1) (Fin (n+1))) (sect L) :=
  Layout.local_pi fun k => (sect_at k).local_atom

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

theorem mask_pure (K : Type) [CommMonoidWithZero K] (q : Sector L n) :
    (L.pow n).Pure (mask K q) :=
  Layout.pure_eq sect_local ((L.pow n).local_const _ q)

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

lemma piece_le_map (v : Profile) (hs : IsScore L s) (f : S → Plane)
    (q : Sector L n) (T : X → ℂ) :
    v.ρ ((L.map f).pow n) (piece q T) * Real.exp (total s n (sample q)) ≤
      rate v (L.map f) T s ^ n := by
  rw [← rate_pow]
  apply mask_le_rate
  · simpa only [Layout.pow, Layout.map_pi] using (mask_pure ℂ q).map f
  · exact fun _ hx => (total_mask hs hx).ge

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
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_Cube_Grid
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset
open scoped Classical BigOperators

variable {ι : Type}

@[simp] lemma step_self (i : ι) (k : ℕ) : step i k i = k := ite_eq_left rfl

lemma step_le (i : ι) (k : ℕ) (j : ι) : step i k j ≤ k := by
  unfold step; split <;> simp

variable [Fintype ι] {m n : ℕ} {x y : ι → ℕ}

lemma grid_unit_step (hx : x ∈ grid ι n) (i : ι) : x + step i 1 ∈ box ι n :=
  mem_box.mpr fun j => (Nat.add_le_add_left (step_le i 1 j) _).trans (mem_grid.mp hx j)

/-! ### Parameters for the two meshes -/

variable (r b : Batch)

open Filter Topology

/-! ### Sites

The boundary (anchors plus remote test points) depends only on `r` and
will be fixed before `b` gets large. -/

variable (ι)
variable {ι}

variable {r b}

/-- The grid stencil. -/
def place (x : Tile ι r b) (i : ι) : Hidden ι r b :=
  ⟨x.val + step i 1, grid_unit_step x.property i⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_Cube_Displacement
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset CAT
open scoped Classical BigOperators RealInnerProductSpace unitInterval

variable {ι : Type} [Fintype ι]

structure Frame (v : ι → Vec) (r b : Batch) (t : ℝ) (X : Type) [MetricSpace X] where
  m : ℕ
  m_le : m ≤ N r b
  twice : N r b ≤ 2*m
  g : (ι → ℕ) → X
  F : ι → X
  tol : r.h ≤ t
  axis : ∀ x ∈ grid ι m, ∀ i,
    (N r b : ℝ) * dist (g x) (g (x + step i 1)) ≤ ‖v i‖ + t
  geo : ∀ x ∈ box ι m, ∀ i,
    |dist (g x) (F i) - dist (pos v (N r b) x) ((r.n:ℝ) • v i)| ≤ t
  span : ∀ i j, r.h * dist (F i) (F j) ≤ dist (v i) (v j) + t

namespace Frame

variable {v : ι → Vec} {r b : Batch} {t : ℝ} {X : Type} [MetricSpace X]
variable (D : Frame v r b t X) {x : ι → ℕ} (i j : ι)

def pot (i : ι) (x : ι → ℕ) : ℝ :=
  r.h * dist (D.g x) (D.F i) ^ 2

/-- Scaled progress towards `F j` in step `i`. -/
def progress (i j : ι) (x : ι → ℕ) : ℝ :=
  N r b * (D.pot j x - D.pot j (x + step i 1))

variable [Space X]

/-- Replacement sites: points on reference chords. -/
def y (x : ι → ℕ) (i : ι) : X := chord (D.g x) (D.F i) (time r b)

/-- Loss from replacement (scaled displacement). -/
def loss (x : ι → ℕ) (i : ι) : ℝ :=
  N r b * dist (D.g (x + step i 1)) (D.y x i)

/-- Pairwise distances, scaled back up. -/
def pair (x : ι → ℕ) (i j : ι) : ℝ :=
  N r b * dist (D.y x i) (D.y x j)

def skew (i j : ι) (x : ι → ℕ) : ℝ :=
  D.progress i i x + D.progress j j x - D.progress i j x - D.progress j i x

/-- Geometric error budget for the stencil at x. -/
def bill (x : ι → ℕ) : ℝ :=
  (∑ i, D.loss x i) + ∑ i, ∑ j, (D.pair x i j - dist (v i) (v j))^2

end Frame

/-! ## Discrete regularization

We have values on a fine grid in a CAT(0) space. If these values satisfy
axis Lipschitz bounds for steps of some dyadic length `l` then we can
smooth them to obtain the same Lip bounds on steps of length 1 (on a
trimmed grid). We use only midpoints to smooth. In effect these are
dyadic means over cubes of translates; to get the needed coupling under
translations, the means can be taken recursively by averaging the two
submeans for offsets even and odd on one axis.
-/

section Regularize

variable {X : Type} [MetricSpace X] [Space X]

/-- Axis Lip bounds at specified step lengths, allowing a padding also
determined by the lengths. -/
def Axis (m n : ℕ) (p : ι → ℝ) (h : ι → ℕ) (g : Mesh ι X) : Prop :=
  ∀ (i : ι) (x : ι → ℕ), (∀ j, (x + step i (h i)) j ≤ m + h j) →
    n * dist (g x) (g (x + step i (h i))) ≤ h i * p i

end Regularize

/-! ### Constructing frames given anchor data -/

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_TensorPrice_Tensor
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

end Obj

/-! ### Wires and labels -/

/-! ### Base change -/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_Cube_Scaffold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] (r b : Batch)

variable (K ι)

variable {K ι r b}

/-! ### Smoothing controls prices -/

def stencil {ι X : Type} (g : Mesh ι X) (x : ι → ℕ) : ι → X :=
  fun i => g (x + step i 1)

open CAT

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_ThermalPrice_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

variable {t : ℝ}

/-- Address a price coordinate. -/
structure Coord where
  X : Type
  [fin : Finite X]
  [ne : Nonempty X]
  layout : Layout Plane X
  val : X → ℂ

attribute [instance] Coord.fin Coord.ne

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_ThermalPrice_Move
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

/-- Cold price (nat log), default 0 -/
def ice {X : Type} (v : Profile) (L : Layout Plane X) (x : X → ℂ) : ℝ :=
  Real.log (v.ρ L x)

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_ThermalPrice_Height
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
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
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_TensorHeight_Obstruction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_TensorHeight_Signs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor

variable {S X Y : Type} [Fintype X] [Fintype Y]

/-- Span the constant-one tensor by `n` pure integral tensors,
each contracting on a given stack. -/
def SignExpansion (L : Layout S X) (n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (f : I → X → ℂ),
    ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = 1) ∧
      ∀ j, L.Pure (d j) ∧
        ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_TensorHeight_Powers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

/-- Overhead for polynomially many terms. -/
def charge (d n : ℕ) : ℝ :=
  d * bits (Fin (n+1))

/-! ### Bonds and their liquidity -/

universe u

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_TensorPrice_Duality
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

section ShortEntry

variable {x y : K} {a b : ℝ}

lemma ShortEntry.sum [Fintype I] (f : I → K) (h : ∀ i, ShortEntry a (f i)) :
    ShortEntry (bits I + a) (∑ i, f i) := by
  intro k
  refine ⟨IsIntegral.sum _ (fun i _ => (h i k).1), fun σ => ?_⟩
  rw [map_sum,Real.rpow_add (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ ∑ _ : I, (2:ℝ)^a :=
      (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (h i k).2 σ)
    _ = _ * _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits I) (by positivity)

end ShortEntry

/-! ### Alphabet combinatorics -/

/-! ### Product of tickets -/

/-! ### Exact-cost tickets -/

/-! ### Descending support on positive words -/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_WireGeometry_LogPrice
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_TensorPrice_Labels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

lemma bits_two : bits (Fin 2) = 1 := by norm_num [bits]

/-! ### Shared selection -/

/-! ### The power unit and comparison -/

/-! ### Motion

Given separating functions that work concurrently as local
observables in the old and new layouts, ship all of them.
-/

/-! ### Sharp shared-label summation -/

/-! ### Wire laws in the complex case -/
open WireGeometry

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_TensorPrice_Square
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

/-- Rectangle 3×4 so diagonals are 5. -/
def put : S → Plane :=
  ![!₂[0,0], !₂[3,0], !₂[3,4], !₂[0,4]]

end Square

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm

open MvPolynomial

variable {σ R : Type*}

scoped instance instNormedCommRingMvPolynomial_solutions [NormedCommRing R] : NormedCommRing (MvPolynomial σ R) where
  __ := (inferInstance : SeminormedCommRing (MvPolynomial σ R))
  eq_of_dist_eq_zero {p q} h := by
    rw [dist_eq_norm] at h
    apply sub_eq_zero.mp
    ext d
    rw [MvPolynomial.coeff_zero]
    exact norm_eq_zero.mp ((norm_coeff_le d (p - q)).trans_eq h |>.antisymm (norm_nonneg _))

end OAI.NumberTheory.Transcendence.MvPolynomialNorm
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_PolyAction_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution matrices

For fixed input and output lists of monomials, a polynomial substitution defines
a matrix. Rows correspond to output monomials, columns to input monomials; entries
are coefficients. Thus matrices act covariantly on evaluation columns (when closed
on the chosen lists). Affine specialization `affMat` indexes all monomials with a
total degree cutoff. We use ordinary monomials, not divided by factorials; for
instance the evaluation column always has coefficient 1 in degree zero.

This file has definitions and basics of the index `Mon`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ : Type*} {d : ℕ}

namespace Mon

instance instInhabited : Inhabited (Mon σ d) := ⟨0⟩

end Mon

open MvPolynomial

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_PolyAction_Coords
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates and monomial evaluation

Basic conversions between polynomials of total degree ≤ d and coordinate vectors
indexed by `Mon σ d`; evaluation on these vectors is dot product with `evalVec d x`.

We include the option-variable description useful for homogenization and for the
monomial count.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {d : ℕ}

variable {R S : Type*}

open MvPolynomial

variable [CommSemiring R] [CommSemiring S]

/-- Coordinates up to degree `d`; ignores higher terms. -/
def coeffVec (d : ℕ) : MvPolynomial σ R →ₗ[R] (Mon σ d → R) where
  toFun p m := coeff m.val p
  map_add' p q := by funext m; simp [coeff_add_apply]
  map_smul' a p := by funext m; simp

variable [Finite σ]

/-- Polynomial from coordinates. -/
def fromCoeffs : (Mon σ d → R) →ₗ[R] MvPolynomial σ R where
  toFun c := ∑ m, monomial m.val (c m)
  map_add' c b := by simp [Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_SpectralBooks_Fermion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/Fermion

/-! # The energy grading of integral fermionic states -/

namespace Fermion

open Finset

/-- Twice the fermionic energy; each occupied mode `i` costs `2*i+1`. -/
def weight (S : State) : ℕ := ∑ i ∈ S, (2*i + 1)

theorem mode_lt_weight {S : State} {i : ℕ} (hi : i ∈ S) : i < weight S := by
  have h := Finset.single_le_sum (f := fun j : ℕ ↦ 2*j+1) (fun _ _ ↦ Nat.zero_le _) hi
  unfold weight
  omega

theorem card_le_weight (S : State) : S.card ≤ weight S := by
  simpa only [weight, sum_const, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := S) (f := fun _ : ℕ ↦ 1) (g := fun j ↦ 2*j+1)
      (fun i _ ↦ by omega)

/-- The finite list of all states below an integer bound on doubled energy.
A negative bound gives the empty list. -/
def states (B : ℤ) : Finset State := ((range B.toNat).powerset).filter (fun S ↦ (weight S : ℤ) ≤ B)

@[simp] theorem mem_states {S : State} {B : ℤ} : S ∈ states B ↔ (weight S : ℤ) ≤ B := by
  simp only [states, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h i hi
  apply mem_range.mpr
  exact (mode_lt_weight hi).trans_le (by omega)

abbrev Label (H : ℕ) := ↥((states H).erase ∅)

@[simp] theorem empty_mem_states_nat (H : ℕ) : ∅ ∈ states (H : ℤ) := by
  simp [weight]

theorem label_weight_le {H : ℕ} (i : Label H) : weight i.val ≤ H := by
  have h := mem_states.mp (Finset.mem_of_mem_erase i.property)
  exact_mod_cast h

end Fermion

end

section -- Fermion/FermionFactor

/-!
# Factoring the coefficients of the integral crossing identity

The two orders of the field product factor through different energy cutoffs.
A shared index records the cardinality and doubled energy of the second block,
the multiplier monomial, and the intermediate state. This gives an explicit
cubic polynomial overhead.
-/

noncomputable section
namespace Fermion

open Finset
open scoped BigOperators Classical

abbrev ModeMatrix := State → ℤ → State → State → ℤ

abbrev PlusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H+2*s))
abbrev MinusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H-2*s))

/-- The integral coefficient of the field supercommutator, with both sums
over their allowed intermediate energies. The multiplier vanishes for `a>L`. -/
def CoefficientIdentity (C : State → State → ℤ) (Y : ModeMatrix) : Prop :=
  ∀ (H E : ℕ) (s : ℤ) (i j : Label H) (_ : i.val.card = j.val.card)
    (α β : ↥(states (E : ℤ))),
    let L := order (weight i.val) (weight j.val)
    C i.val j.val * (if α = β then 1 else 0) =
      ∑ a : Fin (H+1), multiplier L a *
        ((∑ k : PlusStates H E s,
            Y i.val (-s-1-L+a) α.val k.val * Y j.val (s-a) k.val β.val) -
          (-1)^(i.val.card*j.val.card) * ∑ k : MinusStates H E s,
            Y j.val (s-a) α.val k.val * Y i.val (-s-1-L+a) k.val β.val)

end Fermion

end

end

section -- Fermion/PascalTriangular

/-! # The energy filtration of the exterior Pascal matrix -/

namespace Fermion

open Finset Matrix

/-- A principal minor is lower triangular with every diagonal entry equal to one. -/
@[simp] theorem pascalMinor_self (I : Finset ℕ) : pascalMinor I I = 1 := by
  classical
  unfold pascalMinor stateMinor
  rw [dite_eq_left rfl]
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    change i < j at hij
    simp [Nat.choose_eq_zero_of_lt ((I.orderEmbOfFin rfl).strictMono hij)]

end Fermion

end

section -- Fermion/WickModes

/-! # Integer matrix elements of the normal-ordered fermion fields

In a normal product the first differentiated field can create on the output
state, or pass through the remaining fields and delete on the input state.
This recurrence computes every coefficient using only finite sums of integers.
-/

namespace Fermion

open Finset
open scoped BigOperators

/-- Sign for creation or deletion in the ordered basis of finite mode sets. -/
def wedgeSign (r : ℕ) (S : State) : ℤ := (-1) ^ (S.filter (· < r)).card

/-- Coefficients of the normal product for an ordered list of Hasse derivatives.
The row is the output state and the column is the input state. -/
def listMode : List ℕ → ℤ → State → State → ℤ
  | [], b, α, β => if b = 0 ∧ α = β then 1 else 0
  | j :: l, b, α, β =>
      (∑ r ∈ α, (r.choose j : ℤ) * wedgeSign r α *
        listMode l (b-r+j) (α.erase r) β) +
      (-1) ^ l.length * ∑ r ∈ β, negativeChoose r j * wedgeSign r β *
        listMode l (b+r+1+j) α (β.erase r)

/-- The coefficient of `z^b` in the field indexed by the increasing mode list `I`. -/
def blockMode (I : State) := listMode (I.sort (· ≤ ·))

end Fermion

end

section -- Fermion/FermionCutoff

/-!
# Finite truncations of the fermionic coefficient identity

For each multiplier monomial the matrix product in one order uses an
intermediate state of doubled energy at most `E+H+2s`. The reversed order
uses at most `E+H-2s`. These estimates apply directly to the integral field
coefficients, including cutoffs below zero.
-/

namespace Fermion

open Finset Filter
open scoped BigOperators

/-- The entrywise field identity after a sufficiently large finite cutoff
on occupied modes. The threshold may depend on the specific coefficients. -/
def TruncatedIdentity : Prop :=
  ∀ (i j α β : State) (_ : i.Nonempty) (_ : i.card = j.card) (s : ℤ),
    let L := order (weight i) (weight j)
    ∀ᶠ N : ℕ in atTop,
      pairing i j * (if α = β then 1 else 0) =
        ∑ a ∈ range (L+1), multiplier L a *
          ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
            (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
              blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

end Fermion

end

section -- Fermion/WickPolynomial

/-! # Laurent polynomial entries of mixed normal products

Evaluate the first formal variable at one and the second at the Laurent indeterminate.
For fixed input and output states, a creation at the left can use only an output mode,
and a deletion at the right can use only an input mode. The resulting Laurent polynomial
does not depend on the truncation once these two states fit inside the cutoff.
-/

noncomputable section
namespace Fermion

open LaurentPolynomial

/-- The mixed two-block normal product between basis states, as a finite polynomial. -/
def mixedNormal : List FieldLabel → State → State → LaurentPolynomial ℤ
  | [], α, β => if α = β then 1 else 0
  | f :: l, α, β =>
    (∑ r ∈ α, creationCoeff f r * C (wedgeSign r α) * mixedNormal l (α.erase r) β) +
    (-1) ^ l.length * ∑ r ∈ β,
      annihilationCoeff f r * C (wedgeSign r β) * mixedNormal l α (β.erase r)

/-- The only possible Laurent exponent of a monochromatic normal product. -/
def modeDegree (l : List ℕ) (α β : State) : ℤ :=
  ((weight α : ℤ) - weight β - listWeight l) / 2

end Fermion

end

end

section -- Fermion/FermionBalanced

/-! # Energy conservation in the truncated crossing identity -/

namespace Fermion

open Finset
open scoped BigOperators

/-- The finite supercommutator entry, including its binomial multiplier. -/
noncomputable def truncatedRhs (i j α β : State) (s : ℤ) (N : ℕ) : ℤ :=
  let L := order (weight i) (weight j)
  ∑ a ∈ range (L+1), multiplier L a *
    ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
      (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
        blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

end Fermion

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_SpectralBooks_Energy
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Asymptotic state counts and dimensions

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- EnergyStates

/-! # Finite fermionic energy states and their partition function

Modes have energies `i + 1/2` and may each be occupied at most once. Expanding the
product over modes gives the sum of Boltzmann weights over finite states.
-/

open Finset Real

noncomputable section

/-- All the states of energy at most the real threshold `H`. -/
def fermionStates (H : ℝ) : Finset (Finset ℕ) := Fermion.states ⌊2 * H⌋

/-- The cumulative state count `D(H)` of the crossing construction. -/
def fermionCount (H : ℝ) : ℕ := (fermionStates H).card

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_SpectralBooks_Wick
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Abstract Wick expansion, reversal and CAR

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/Fock

/-! # Finite fermion creation and annihilation matrices

The basis vectors are ordered subsets of the modes below a finite cutoff.
Inserting or erasing a mode has the sign of sorting it past the smaller occupied modes.
-/

namespace Fermion

open Finset
open scoped BigOperators

variable (K : Type*) [CommRing K] {N : ℕ}

/-- Exterior multiplication by the basis vector at mode `r`. -/
def creation (r : Fin N) : Matrix (FockState N) (FockState N) K := Matrix.of fun α β ↦
  if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0

/-- Contraction against the basis vector at mode `r`. -/
def annihilation (r : Fin N) : Matrix (FockState N) (FockState N) K := (creation K r).transpose

end Fermion

end

section -- Fermion/WickFinite

/-! # Finite exterior-algebra matrices for the Laurent fields -/

noncomputable section
namespace Fermion

/-- Creation part of a differentiated field with modes below `N`. -/
def creationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, creationCoeff f r.val • creation (LaurentPolynomial ℤ) r

/-- Annihilation part of a differentiated field with modes below `N`. -/
def annihilationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, annihilationCoeff f r.val • annihilation (LaurentPolynomial ℤ) r

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_SpectralBooks_Extraction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Identity and coefficient extraction

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/WickNormalMatrix

/-! # Stabilization of normal products on finite Fock spaces -/

noncomputable section
namespace Fermion

open Finset LaurentPolynomial

/-- The increasing word of divided derivatives for a single block at one variable. -/
def fieldWord (side : Bool) (I : State) : List FieldLabel :=
  (I.sort (· ≤ ·)).map (Prod.mk side)

/-- The matrix of a normal block in the cutoff Fock space. -/
def fieldMatrix (N : ℕ) (side : Bool) (I : State) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (fieldWord side I)

end Fermion

end

end

section -- Fermion/FermionLaurent

/-! # The equal-energy Laurent coefficient of the finite fermionic supercommutator -/

namespace Fermion

open Filter LaurentPolynomial

/-- The two truncated product expansions at a fixed equal-energy pair of
states. The states are held fixed while the occupied-mode cutoff goes to infinity. -/
def LaurentCrossingIdentity : Prop :=
  ∀ (i j a b : State), i.Nonempty → i.card = j.card → weight a = weight b → ∀ s : ℤ,
    ∀ᶠ N : ℕ in atTop, ∀ (α β : FockState N), α.val = a → β.val = b →
      (((1 - T 1) ^ order (weight i) (weight j)) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1 : LaurentPolynomial ℤ)^(i.card*j.card) *
            ((fieldMatrix N true j * fieldMatrix N false i) α β))).coeff s =
        pairing i j * (if a = b then 1 else 0)

end Fermion

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_DSLLogic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: Boolean calculus

This file provides composition rules for `Bit` and `Test`, quantifiers over
a finite type (or finset), and the indexing rules (`pull`, `comp`, `extend`).
Case splits combine potentially partial witnesses (`by_cases`, `cover`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}

/-! ### Parallel derivations -/

/-! ### Change of indexing set -/

/-! ### Decisions -/

/-! ### Structured labels -/

namespace Codec

variable {c : Codec α} {d : Codec β} {x y : σ → α}

/-! ### Repacking -/

/-! ### Product -/

/-! ### Array -/

/-! ### Option -/

theorem Fast.option (h : c.Fast w k) : c.option.Fast w (3*k+1) where
  len_le := by
    rw [len_option]
    have := h.len_le
    omega
  test := by
    let v (u : c.option.idx → Bool) (i : c.idx) := u (.inr i)
    have hv : ∀ i, Bit w (coords c.option.idx) 0 (v · i) := fun _ => Bit.coord _
    have yes := h.check_input v hv
    have no := Test.all (fun i => (hv i).eq (.const (k:=0) false))
    have b := Bit.coord (I:=c.option.idx) (w:=w) (k:=0) (.inl ())
    refine ((b.test.ite yes no).congr ?_).mono ?_
    · intro u
      constructor
      · intro hu
        split at hu
        · obtain ⟨a,ha⟩ := hu
          refine ⟨some a, funext ?_⟩
          rintro (_|i)
          · exact (by symm; assumption : true = u (.inl ()))
          · exact congrFun ha i
        · rename_i h0
          refine ⟨none, funext ?_⟩
          rintro (_|i)
          · exact (Bool.eq_false_iff.mpr h0).symm
          · exact (hu i).symm
      · rintro ⟨(_|a),rfl⟩
        · rw [ite_eq_right (by intro h0; cases h0)]
          exact fun _ => rfl
        · rw [ite_eq_left (by rfl)]
          exact ⟨a,rfl⟩
    · have : Nat.card c.idx ≤ k := h.len_le
      omega

/-! ### Tagged sum -/

theorem Fast.sum (h : c.Fast w k) (g : d.Fast w l) :
    (c.sum d).Fast w (3*(k+l)+5) := by
  refine ((h.option.prod g.option).restrict (l:=1) ?_).mono (by omega)
  have hd := Easy.id (w:=w) (k:=0) (c.option.prod d.option)
  refine ((hd.fst.isSome.map₂ hd.snd.isSome (· != ·)).test).congr ?_
  rintro ⟨(_|a),(_|b)⟩
  · exact iff_of_false (by intro h'; cases h') (by rintro ⟨(_|_),he⟩ <;> cases he)
  · exact iff_of_true rfl ⟨.inr b,rfl⟩
  · exact iff_of_true rfl ⟨.inl a,rfl⟩
  · exact iff_of_false (by intro h'; cases h') (by rintro ⟨(_|_),he⟩ <;> cases he)

end Codec

/-! ### Array indexing on derived values -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_DiskBasic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

/-! ## Change of names -/

/-! ## Join

Given a family of maps with marked stubs, and a wiring of those stubs (an
involution of the combined stub set, again with fixed points allowed), join
the maps to a single map by connecting as indicated. -/

section Join

variable {I : Type} {V B : I → Type}
    (G : (i : I) → Map (V i))
    (stub : (i : I) → B i → Dart (V i))
    (hinj : ∀ i, Function.Injective (stub i))
    (hfix : ∀ i s, (G i).flip (stub i s) = stub i s)
    (φ : Sigma B → Sigma B)
    (hinv : Function.Involutive φ)

theorem joinFlip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    joinFlip G stub φ (embedDart i d) = embedDart i ((G i).flip d) :=
  dite_eq_right hd

def join : Map (Sigma V) where
  flip := joinFlip G stub φ
  involutive := by
    refine stub_cases stub ?_ ?_
    · intro s
      rw [joinFlip_stub G stub hinj, joinFlip_stub G stub hinj, hinv]
    · intro i d hd
      have he : (G i).flip d ∉ Set.range (stub i) := by
        rintro ⟨s,e⟩
        exact hd ⟨s, (G i).involutive.injective ((hfix i s).trans e)⟩
      rw [joinFlip_other _ _ _ _ _ hd, joinFlip_other _ _ _ _ _ he, flip_flip]

local notation "J" => join G stub hinj hfix φ hinv

theorem join_flip_stub (s : Sigma B) :
    (J).flip (embedStub stub s) = embedStub stub (φ s) :=
  joinFlip_stub G stub hinj φ s

theorem join_flip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    (J).flip (embedDart i d) = embedDart i ((G i).flip d) :=
  joinFlip_other G stub φ i d hd

theorem join_inner (i : I) {x y : V i} (h : (G i).Reach x y) : (J).Reach ⟨i,x⟩ ⟨i,y⟩ := by
  refine h.map _ ?_
  intro d
  by_cases hd : d ∈ Set.range (stub i)
  · obtain ⟨s,rfl⟩ := hd
    rw [hfix i s]
  · have := (J).reach_flip (embedDart i d)
    rw [join_flip_other _ _ _ _ _ _ _ _ hd] at this
    exact this

theorem join_reach_iff (conn : ∀ i, (G i).Preconn) (x y : Sigma V) :
    (J).Reach x y ↔ WiringReach φ x.1 y.1 := by
  constructor
  · have step : ∀ d, WiringReach φ d.1.1 ((J).flip d).1.1 := by
      refine stub_cases stub ?_ ?_
      · intro s
        rw [join_flip_stub]
        exact .tail .refl ⟨s.2,rfl⟩
      · intro i d hd
        rw [join_flip_other _ _ _ _ _ _ _ _ hd]
        exact .refl
    intro h
    exact h.induct (P := fun y => WiringReach φ x.1 y.1) .refl
      fun v p ih => Relation.ReflTransGen.trans ih (step (v,p))
  · obtain ⟨j,y⟩ := y
    change WiringReach φ x.1 j → _
    intro h
    induction h with
    | refl =>
      exact join_inner _ _ _ _ _ _ x.1 (conn x.1 x.2 y)
    | @tail i j _ e ih =>
      obtain ⟨s,rfl⟩ := e
      have k := (J).reach_flip (embedStub stub ⟨i,s⟩)
      rw [join_flip_stub] at k
      exact ((ih _).trans k).trans (join_inner _ _ _ _ _ _ _ (conn _ _ _))

theorem join_preconn_iff [∀ i, Nonempty (V i)] (conn : ∀ i, (G i).Preconn) :
    (J).Preconn ↔ ∀ i j, WiringReach φ i j :=
  ⟨fun h i j =>
    (join_reach_iff _ _ _ _ _ _ conn _ _).mp
      (h ⟨i,Classical.ofNonempty⟩ ⟨j,Classical.ofNonempty⟩),
   fun h x y => (join_reach_iff _ _ _ _ _ _ conn x y).mpr (h _ _)⟩

end Join

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_DiskCable
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cable assemblies

Genus control when gluing panels along the cables of the host architecture
(processors at vertices of the hypercube).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
open Map

variable (s : Scale)


theorem neighbor_induct {P : s.pid → Prop} (p : s.pid) (base : P p)
    (step : ∀ q i, P q → P (s.neighbor q i)) (q : s.pid) : P q := by
  suffices h : ∀ (t : Finset (Fin s.L)) (q : s.pid), (∀ i ∉ t, q i = p i) → P q from
    h Finset.univ q (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro q h
    rwa [show q = p by funext i; exact h i (by simp)]
  | @insert i t _ ih =>
    intro q h
    by_cases hq : q i = p i
    · refine ih q (fun j hj => ?_)
      by_cases e : j = i
      · exact e.symm ▸ hq
      · exact h j (by simp [hj,e])
    · rw [← s.neighbor_neighbor q i]
      apply step
      apply ih
      intro j hj
      by_cases e : j = i
      · subst j
        unfold neighbor
        rw [ite_eq_left rfl]
        revert hq
        cases q i <;> cases p i <;> simp
      · simpa [neighbor,e] using h j (by simp [hj,e])

theorem neighbor_const {α : Type*} (f : s.pid → α)
    (h : ∀ p i, f (s.neighbor p i) = f p) (p q : s.pid) : f p = f q :=
  s.neighbor_induct (P := (f p = f ·)) p rfl (fun x i ih => ih.trans (h x i).symm) q

variable {a : ℕ} {V : s.pid → Type}
    {G : (p : s.pid) → Map (V p)}
    {terminal : (p : s.pid) → V p → Option (Fin (a + s.L*s.n))}
    (hp : ∀ p, (G p).Panel (terminal p))

def joinCables : Map (Sigma V) :=
  Map.join G (s.cableStub hp) (s.cableStub_injective hp) (fun p _ => (hp p).flip_root _)
    s.cableFlip s.cableFlip_involutive


/-! A block of vectors summed over the entire width of a cable contributes
one linear test (on the horizontal component of the flow). With those
tests zero, the area decouples into contributions from the individual
cables, which cancel between the two ends. -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_DiskWindow
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution in panels

Choose disjoint connected windows in a panel and list the cut darts of
each window in an order satisfying the `Map.OpenLift` property (availability
of such an order is dealt with elsewhere). We show the map resulting from
replacing such windows by disks with corresponding boundary again satisfies
the disk identity. We work with a named family of windows and fixed wiring.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Window
open Map

variable {b : ℕ}


variable {I : Type} {k : I → ℕ}
    (W : ∀ i, Window b (k i))
    (φ : (Σ i, Fin (k i)) → (Σ i, Fin (k i))) (hinv : Function.Involutive φ)

def glue : Map (Σ i, (W i).V) :=
  Map.join (fun i => (W i).G) (fun i => (W i).stub)
    (fun i => (W i).inj) (fun i => (W i).fixed) φ hinv

theorem flip_stub (s : Σ i, Fin (k i)) :
    (glue W φ hinv).flip (embedStub W s) = embedStub W (φ s) :=
  Map.join_flip_stub ..

theorem flip_other (i : I) (d : Dart (W i).V) (hd : d ∉ Set.range (W i).stub) :
    (glue W φ hinv).flip (embedDart i d) = embedDart i ((W i).G.flip d) :=
  Map.join_flip_other _ _ _ _ _ _ _ _ hd

theorem flip_term (v : Σ i, (W i).V) (hv : terminals W v ≠ none) :
    (glue W φ hinv).flip (v,0) = (v,0) := by
  obtain ⟨i,v⟩ := v
  exact (flip_other W φ hinv i _ ((W i).sep v hv)).trans (by rw [(W i).term_fixed v hv])

theorem glue_preconn_iff :
    (glue W φ hinv).Preconn ↔ ∀ i j, WiringReach φ i j :=
  Map.join_preconn_iff _ _ _ _ _ _ (fun i => (W i).conn)

theorem flow_iff (r : Fin b → Σ i, (W i).V)
    (each : ∀ t, ∃! v, terminals W v = some t) (hr : ∀ t, terminals W (r t) = some t)
    (u : Dart (Σ i, (W i).V) → _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) (x : Fin b → _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) :
    ((glue W φ hinv).Flow (List.ofFn fun t => (r t, 0)) u ∧
      (fun t => u (r t,0)) = x) ↔
    ((∀ i, (W i).Admissible x (u ∘ embedDart (V := fun i => (W i).V) i)) ∧
      ∀ s, u (embedStub W (φ s)) = -u (embedStub W s)) := by
  have not_mem (i : I) (d : Dart (W i).V) :
      embedDart i d ∉ List.ofFn (fun t => (r t,0)) ↔
        (d.2 = 0 → (W i).terminal d.1 = none) := by
    rw [List.mem_ofFn]
    obtain ⟨v,p⟩ := d
    constructor
    · rintro h rfl
      cases he : (W i).terminal v with
      | none => rfl
      | some t =>
        have : r t = ⟨i,v⟩ := (each t).unique (hr t) he
        exact (h ⟨t, by rw [this]⟩).elim
    · rintro h ⟨t,he⟩
      have hp : p = 0 := congrArg Prod.snd he.symm
      have hv : r t = ⟨i,v⟩ := congrArg Prod.fst he
      have := hr t
      rw [hv, terminals, h hp] at this
      cases this
  constructor

  · rintro ⟨hu,rfl⟩
    constructor
    · intro i
      refine ⟨fun v => hu.sum ⟨i,v⟩, ?_, ?_⟩
      · intro d hd hn
        rw [Function.comp_apply, ← flip_other W φ hinv i d hd]
        exact hu.neg _ ((not_mem i d).mpr hn)
      · intro v t ht
        have : r t = ⟨i,v⟩ := (each t).unique (hr t) ht
        rw [this]
        rfl
    · rintro ⟨i,s⟩
      rw [← flip_stub W φ hinv]
      refine hu.neg _ ((not_mem i ((W i).stub s)).mpr fun hp => ?_)
      by_contra h
      exact (W i).sep _ h ⟨s, Prod.ext rfl hp⟩
  · rintro ⟨h,k1⟩
    refine ⟨⟨fun v => (h v.1).sum v.2, ?_⟩, funext fun t => (h _).val _ t (hr t)⟩
    refine Map.stub_cases (fun i => (W i).stub) ?_ ?_
    · intro s _
      rw [flip_stub]
      exact k1 s
    · intro i d hd hm
      rw [flip_other W φ hinv i d hd]
      exact (h i).neg _ hd ((not_mem i d).mp hm)

variable {W φ hinv}

/-- Simultaneously replacing windows preserves the panel condition. -/
theorem glue_subs [Finite I] {W' : ∀ i, Window b (k i)}
    (h : ∀ i, (W i).Subs (W' i))
    (hp : (glue W φ hinv).Panel (terminals W)) :
    (glue W' φ hinv).Panel (terminals W') := by
  have each (t : Fin b) : ∃! v, terminals W' v = some t := by
    obtain ⟨⟨i,v⟩,hv,hu⟩ := hp.each t
    obtain ⟨w, hw⟩ := ((h i).exists_iff t).mpr ⟨v,hv⟩
    refine ⟨⟨i,w⟩, hw, ?_⟩
    rintro ⟨j,y⟩ hy
    obtain ⟨x,hx⟩ := ((h j).exists_iff t).mp ⟨y,hy⟩
    have e : j = i := congrArg Sigma.fst (hu ⟨j,x⟩ hx)
    subst j
    congr 1
    exact (h i).unique (fun a b ha hb => by
      simpa using ((hu ⟨i,a⟩ ha).trans (hu ⟨i,b⟩ hb).symm)) y w hy hw
  refine ⟨(glue_preconn_iff ..).mpr ((glue_preconn_iff ..).mp hp.preconn),
    each, flip_term W' φ hinv, ?_⟩
  intro r hr u hu
  let x (t : Fin b) := u (r t,0)
  obtain ⟨hlocal, hwire⟩ := (flow_iff W' φ hinv r each hr u x).mp ⟨hu,rfl⟩
  choose v hadm hstub harea using fun i => (h i).pull (hlocal i)

  let u' (d : Dart (Σ i, (W i).V)) := v d.1.1 (d.1.2,d.2)
  have same (s : Σ i, Fin (k i)) : u' (embedStub W s) = u (embedStub W' s) := hstub s.1 s.2
  obtain ⟨hu', hx⟩ := (flow_iff W φ hinv hp.root hp.each hp.terminal_root u' x).mpr
    ⟨hadm, by simpa only [same] using hwire⟩
  calc
    totalArea u = totalArea u' := by
      let := Fintype.ofFinite I
      rw [totalArea_sigma, totalArea_sigma]
      exact Finset.sum_congr rfl (fun i _ => (harea i).symm)
    _ = _ := by
      rw [hp.disk u' hu', List.map_ofFn, List.map_ofFn, Function.comp_def, hx]
      rfl

end Window
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_GrammarSocket
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {K K' X : Type*} {V W : Type}

/-- All sockets contributed by a multiset of records. -/
def sockets (sock : X → Port → Socket K) (m : Multiset X) : Multiset (Socket K) :=
  m.bind fun x => Multiset.tab (sock x)

/-- Balance of the sockets of a multiset of records. -/
def Bal (sock : X → Port → Socket K) (m : Multiset X) : Prop :=
  InBal (sockets sock m)

theorem inBal_tab {I : Type*} [Finite I] (p : I → Socket K) :
    InBal (Multiset.tab p) ↔ ∃ g : I → I, Function.Involutive g ∧
      ∀ i, p (g i) = (p i).swap := by
  rw [InBal, Multiset.map_tab]
  refine ⟨fun h => Multiset.tab_involutive Prod.swap_swap h.symm, ?_⟩
  rintro ⟨g,hg,h⟩
  exact Multiset.tab_eq_iff.mpr ⟨hg.toPerm, fun i => (h i).symm⟩

theorem sockets_tab [Finite V] (sock : X → Port → Socket K) (f : V → X) :
    sockets sock (Multiset.tab f) = Multiset.tab (onPorts sock f) := by
  rw [sockets, Multiset.bind, Multiset.map_tab, Multiset.tab_prod (onPorts sock f)]
  rfl

theorem bal_tab [Finite V] {sock : X → Port → Socket K} {f : V → X} :
    Bal sock (Multiset.tab f) ↔ ∃ G : Map V, G.Match (onPorts sock f) := by
  rw [Bal, sockets_tab, inBal_tab]
  exact ⟨fun ⟨g,hg,h⟩ => ⟨⟨g,hg⟩, h⟩, fun ⟨G,h⟩ => ⟨_, G.involutive, h⟩⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_GrammarKnit
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A language of local rules generating disk maps

We call it a "knit." It will let us work with sums of many graphs
at once, with all data and consistency checks stored locally. We do
not form a quotient by graph isomorphism: everything starts with
multisets.

See `Spec` for its use.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- A knit on `b` terminals with an auxiliary index set `D`.
Graphs can be assembled from its records by pairing sockets. In
every nonempty such assembly having at most one root (terminal 0),
sockets are injective, and we get a valid panel. -/
structure Knit (b : ℕ) (D : Type) where
  /-- Record type. -/
  R : Type
  [finite : Finite R]
  terminal : R → Option (Fin b)
  bit : R → Bool
  /-- Socket alphabet. -/
  K : Type
  sock : R → Port → Socket K
  pos : 0 < b
  sound {V : Type} [Finite V] (hne : Nonempty V) (G : Map V) (f : V → R)
      (hm : G.Match (onPorts sock f))
      (hr : ((Multiset.tab f).map terminal).count (some ⟨0,pos⟩) ≤ 1) :
      Function.Injective (onPorts sock f) ∧ G.Panel (terminal ∘ f)
  /-- Additive statistics. -/
  charge : R → D → ℤ
  /-- A temperature for the compression algorithm; to users of compression,
  this field is just some unknown function. -/
  heat : R → ℕ

attribute [instance] Knit.finite

namespace Knit

variable {b : ℕ} {D : Type} (L : Knit b D)

/-- Number of roots (terminal 0). -/
def roots (m : Multiset L.R) : ℕ :=
  (m.map L.terminal).count (some ⟨0, L.pos⟩)

/-- Multisets exposing the specified bits at terminals. -/
def Exposes (x : Fin b → Bool) (m : Multiset L.R) : Prop :=
  ∀ r ∈ m, ∀ i, L.terminal r = some i → L.bit r = x i

/-- Validity of a configuration at inputs x. -/
structure Valid (x : Fin b → Bool) (m : Multiset L.R) : Prop where
  bal : Bal L.sock m
  roots : L.roots m = 1
  exposes : L.Exposes x m

/-- Configurations with specified terminal bits. -/
@[ext] structure Cfg (x : Fin b → Bool) where
  rows : Multiset L.R
  valid : L.Valid x rows

/-- Total statistics. -/
def cost (m : Multiset L.R) : D → ℤ :=
  (m.map L.charge).sum

variable {L} {x : Fin b → Bool} {m : Multiset L.R} {V : Type} [Finite V]

@[simp] theorem exposes_tab {f : V → L.R} :
    L.Exposes x (Multiset.tab f) ↔ ∀ v i, L.terminal (f v) = some i → L.bit (f v) = x i := by
  simp [Exposes]

theorem Valid.nonempty (h : L.Valid x m) {f : V → L.R}
    (hf : Multiset.tab f = m) : Nonempty V := by
  have hcount := h.roots
  rw [Knit.roots, ← hf, Multiset.map_tab, Multiset.count_tab] at hcount
  obtain ⟨⟨v, _⟩⟩ := (Nat.card_pos_iff.mp (Nat.one_pos.trans_eq hcount.symm)).1
  exact ⟨v⟩

/-- Any configuration builds precisely one panel (given a tabulation). -/
theorem Valid.sound (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m)
    {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    Function.Injective (onPorts L.sock f) ∧ G.Panel (L.terminal ∘ f) := by
  subst m
  exact L.sound (h.nonempty rfl) G f hm h.roots.le

theorem Valid.exists_match (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    ∃ G : Map V, G.Match (onPorts L.sock f) := by
  subst m
  exact bal_tab.mp h.bal

theorem Valid.sock_inj (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    Function.Injective (onPorts L.sock f) := by
  obtain ⟨_,hm⟩ := h.exists_match hf
  exact (h.sound hf hm).1

theorem Valid.inj (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    Function.Injective f := by
  intro v w h'
  have : ((v,0) : Dart V) = (w,0) := h.sock_inj hf (by simp [onPorts, h'])
  exact congrArg Prod.fst this

theorem Valid.nodup (h : L.Valid x m) : m.Nodup := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  exact Multiset.nodup_tab.mpr (h.inj rfl)

instance instFintypeCfg : Fintype (L.Cfg x) := by
  letI := Fintype.ofFinite L.R
  have : Finite (L.Cfg x) :=
    Finite.of_injective (fun c => (⟨c.rows, c.valid.nodup⟩ : Finset L.R))
      fun _ _ h => Cfg.ext (congrArg Finset.val h)
  exact Fintype.ofFinite _

theorem roots_eq_of_panel {f : V → L.R} {G : Map V} (hp : G.Panel (L.terminal ∘ f)) :
    L.roots (Multiset.tab f) = 1 := by
  rw [roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v, hv, huniq⟩ := hp.each ⟨0,L.pos⟩
  exact ⟨⟨fun a b => Subtype.ext ((huniq a a.2).trans (huniq b b.2).symm)⟩, ⟨⟨v,hv⟩⟩⟩

theorem existsUnique_valid (hb : Bal L.sock m) (hroot : L.roots m ≤ 1) (hne : m ≠ 0) :
    ∃! x, L.Valid x m := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := bal_tab.mp hb
  have hV : Nonempty V := by
    exact Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (by simpa [← Multiset.card_eq_zero] using hne))
  obtain ⟨_,hp⟩ := L.sound hV G f hm hroot
  refine ⟨(fun i => L.bit (f (hp.root i))), ⟨hb, roots_eq_of_panel hp, ?_⟩, ?_⟩
  · rw [exposes_tab]
    intro v i hv
    rw [hp.eq_root hv]
  · intro x hx
    funext i
    exact (exposes_tab.mp hx.exposes _ i (hp.terminal_root i)).symm

end Knit

/-- Kit = knit with sign weights. -/
structure Kit (b : ℕ) (D : Type) extends Knit b D where
  wt : R → ℤ
  cheap : ∀ r, |wt r| ≤ 1

def Kit.weight {b : ℕ} {D : Type} (L : Kit b D) (m : Multiset L.R) : ℤ :=
  (m.map L.wt).prod

variable {D I : Type} [Fintype I] {b : I → ℕ}
  (bundle : ∀ i, Kit (b i) D) (C : CostGate D)

open Classical in
/-- Scalar assembled from compressed slabs after fixing all exposed bits. -/
def bundleValue (x : ∀ i, Fin (b i) → Bool) (j : ℤ) : ℝ :=
  ∑ c : ∀ i, (bundle i).Cfg (x i),
    let cost := ∑ i, (bundle i).cost (c i).rows
    if C.Accept j cost then
      (2:ℝ) ^ C.exponent j cost * ((∏ i, (bundle i).weight (c i).rows : ℤ) : ℝ)
    else 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_GrammarSpec
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Disk compression for the crossing obstruction

This part adapts the framed-map compression and diagonal theorem in
*Exponential approximate stabilizer rank and Pauli tests for product states*.
Compare the earlier planar-map architecture under
`OAI/LinearAlgebra/SpectralBooks`. Two changes:
* The patch rule is modular here (numerics adapted from
  *Robust Euclidean tensor costs and coefficient lower bounds for arithmetic circuits*).
* We use a grammar generating open disk maps via balanced multisets of finite local
  records. This gives a particularly simple interface on the computation side,
  without isomorphism classes or multiplicity factors.

This file states the compression theorem. It is a pointwise statement, for any tuple
of small disk maps ("slabs") and any setting of all their terminal bits, and for *one*
external dyadic factor on the whole tuple. It applies even if the tuple is assembled
from terms in some larger sum. The compressed data works for all such evaluations
(only a bound on the total number of terminals is fixed).
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Disk slab: signed sum on a fixed graph. -/
structure Slab (b : ℕ) where
  V : Type
  [finite : Finite V]
  G : Map V
  terminal : V → Option (Fin b)
  panel : G.Panel terminal
  rule : V → LocalRule
  bit : (v : V) → (rule v).state → Bool

attribute [instance] Slab.finite

namespace Slab

variable {b : ℕ} (s : Slab b)

structure Small (n w : ℕ) : Prop where
  size : Nat.card s.V ≤ n
  small (v : s.V) : (s.rule v).Small w

open Classical in
/-- Signed path count at fixed bits. -/
def value (x : Fin b → Bool) : ℤ :=
  ∑ᶠ u : ∀ v, (s.rule v).state,
    if s.G.Match (LocalRule.messages s.rule u) ∧
        (∀ v i, s.terminal v = some i → s.bit v (u v) = x i)
    then ∏ᶠ v, (s.rule v).wt (u v)
    else 0

end Slab

namespace Grammar

/-- Record and socket encodability. -/
structure Tiny {b : ℕ} {D : Type} (L : Kit b D) (width height : ℕ) : Prop where
  records : Nat.card L.R ≤ 2^width
  finiteKey : Finite L.K
  alphabet : Nat.card L.K ≤ 2^width
  charge (r : L.R) (d : D) : |L.charge r d| ≤ 2^height

/-- Result of compressing a library of slabs. -/
structure Compression (s : Scale) (z t : ℕ) {A : Type} {b : A → ℕ}
    (S : ∀ a, Slab (b a)) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  costGate : CostGate D
  slope (d : D) : |costGate.slope d| ≤ 1
  limit (d : D) : |costGate.limit d| ≤ s.D
  kit (a : A) : Kit (b a) D
  tiny (a : A) : Tiny (kit a) (s.B (t+100)) (s.B 1)
  near {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
      Near (err (s.N * s.B z * s.B 1))
        ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
        (bundleValue (fun i => kit (a i)) costGate x j)
  bounds {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0)
      (c : ∀ i, (kit (a i)).Cfg (x i)) :
      let cost := ∑ i, (kit (a i)).cost (c i).rows
      costGate.Accept j cost →
        (∑ i, (c i).rows.card ≤ s.N * s.B z * s.B 1) ∧
        -(s.D:ℤ) ≤ costGate.exponent j cost ∧ costGate.exponent j cost ≤ 0

attribute [instance] Compression.finite

end Grammar

/-- For small slabs (size `B p`, width `B t`), compress into a kit whose records
use `B (t+100)` bits. In any contraction of a tuple, with
total terminals ≤ M = N * B z, the tuple of kits approximates the result
(up to even integers and tiny errors) using at most M * B 1 records in total
per term of the expansion, across all slabs. -/
def HasCompression : Prop :=
  ∀ p z t : ℕ, 100 ≤ t →
    ∃ T : ℕ, ∀ (s : Scale), T ≤ s.T →
      ∀ {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a))
        (_ : ∀ a, 0 < b a)
        (_ : ∀ a, (S a).Small (s.B p) (s.B t)),
      Nonempty (Grammar.Compression s z t S)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_Final
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Modular tensor diagonal: final step

The contradiction needs no optimization of parameters: both phases work
pointwise at every sufficiently large scale and preserve dependence on the
entire input (compression itself may be nonconstructive). Thus after doing
both phases we can set the input by diagonalization.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

def PhaseA : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ F : Host s, F.Fast →
      ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, Near (1/4) (F.val x) (A.val x)

def CompressionImpliesPhaseA : Prop := HasCompression → PhaseA

def CompressionImpliesPhaseB : Prop := HasCompression → PhaseB

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_GrammarProject
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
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

namespace Knit

/-- Area potential, additively summed over records (temperature is its log). -/
def mass (L : Knit b D) (base : ℕ) (m : Multiset L.R) : ℕ :=
  (m.map fun r => base ^ L.heat r).sum

/-- A projection. -/
structure Proj (U L : Knit b D) where
  forget : U.R → L.R
  terminal (r : U.R) : L.terminal (forget r) = U.terminal r
  bit (r : U.R) : L.bit (forget r) = U.bit r
  charge (r : U.R) : L.charge (forget r) = U.charge r
  heat (r : U.R) : L.heat (forget r) = U.heat r
  compatible {r s : U.R} {i j : Port}
    (h : U.sock r i = (U.sock s j).swap) :
    L.sock (forget r) i = (L.sock (forget s) j).swap

namespace Proj

variable {U L : Knit b D} {V : Type} (p : U.Proj L)

theorem matches_of {G : Map V} {f : V → U.R} (h : G.Match (onPorts U.sock f)) :
    G.Match (onPorts L.sock (fun v => p.forget (f v))) :=
  fun d => p.compatible (h d)

variable {x : Fin b → Bool}

theorem bal_of {m : Multiset U.R} (h : Bal U.sock m) :
    Bal L.sock (m.map p.forget) := by
  obtain ⟨W, _, f, rfl⟩ := Multiset.exists_tab m
  obtain ⟨_, hG⟩ := bal_tab.mp h
  rw [Multiset.map_tab, bal_tab]
  exact ⟨_, p.matches_of hG⟩

@[simp] theorem cost_map (m : Multiset U.R) :
    L.cost (m.map p.forget) = U.cost m := by
  simp [cost, p.charge]

@[simp] theorem mass_map (base : ℕ) (m : Multiset U.R) :
    L.mass base (m.map p.forget) = U.mass base m := by
  simp [mass, p.heat]

@[simp] theorem roots_map (m : Multiset U.R) :
    L.roots (m.map p.forget) = U.roots m := by
  simp [roots, p.terminal]

@[simp] theorem exposes_map (m : Multiset U.R) :
    L.Exposes x (m.map p.forget) ↔ U.Exposes x m := by
  simp [Exposes, p.terminal, p.bit]

theorem valid_iff {m : Multiset U.R} :
    U.Valid x m ↔ Bal U.sock m ∧ L.Valid x (m.map p.forget) := by
  constructor
  · rintro ⟨h, hr, he⟩
    exact ⟨h, p.bal_of h, by simpa, by simpa⟩
  · rintro ⟨h, -, hr, he⟩
    exact ⟨h, by simpa using hr, by simpa using he⟩

def cfg (c : U.Cfg x) : L.Cfg x :=
  ⟨c.rows.map p.forget, (p.valid_iff.mp c.valid).2⟩

@[simp] theorem rows_cfg (c : U.Cfg x) : (p.cfg c).rows = c.rows.map p.forget := rfl

/-- Lift assignments over one graph realization correspond bijectively
to the configurations over the projected one. -/
theorem equiv_fiber [Finite V] (c : L.Cfg x) {f : V → L.R} (hf : Multiset.tab f = c.rows)
    {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    ∃ e : {g : V → U.R // (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)} ≃
           {u : U.Cfg x // p.cfg u = c},
       ∀ g, (e g).1.rows = Multiset.tab g.1 := by
  have hv (g : V → U.R) (hg : ∀ v, p.forget (g v) = f v) :
      U.Valid x (Multiset.tab g) ↔ G.Match (onPorts U.sock g) := by
    rw [p.valid_iff, Multiset.map_tab, funext hg, hf,
      and_iff_left c.valid, bal_tab]
    refine ⟨?_, fun h => ⟨G,h⟩⟩
    rintro ⟨H,h⟩
    have hp := p.matches_of h
    rw [funext hg] at hp
    rwa [hm.unique hp (c.valid.sock_inj hf)]
  refine ⟨Equiv.ofBijective (fun g => ⟨⟨_, (hv _ g.2.1).mpr g.2.2⟩, ?_⟩) ?_, fun _ => rfl⟩
  · rename_i g
    apply Cfg.ext
    change (Multiset.tab _).map _ = _
    rw [Multiset.map_tab, funext g.2.1, hf]
  · constructor
    · intro g g' h
      apply Subtype.ext
      apply Multiset.tab_ext (c.valid.inj hf) g.2.1 g'.2.1
      exact congrArg (fun u => (Subtype.val u).rows) h
    · rintro ⟨u,hu⟩
      have : u.rows.map p.forget = Multiset.tab f :=
        (congrArg Cfg.rows hu).trans hf.symm
      obtain ⟨g,hg,hf'⟩ := Multiset.exists_tab_of_map_eq this
      exact ⟨⟨g,hf',(hv _ hf').mp (hg.symm ▸ u.valid)⟩, Subtype.ext (Cfg.ext hg)⟩

theorem bijective_cfg
    (h : ∀ (W : Type) [Finite W] (G : Map W) (f : W → L.R),
      L.Valid x (Multiset.tab f) → G.Match (onPorts L.sock f) →
      ∃! g, (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)) :
    Function.Bijective (p.cfg (x := x)) := by
  have unique (c : L.Cfg x) : ∃! u, p.cfg u = c := by
    obtain ⟨W, _, f, hf⟩ := Multiset.exists_tab c.rows
    obtain ⟨G,hm⟩ := c.valid.exists_match hf
    obtain ⟨e,_⟩ := p.equiv_fiber c hf hm
    obtain ⟨g,hg,huniq⟩ := h W G f (hf.symm ▸ c.valid) hm
    refine ⟨(e ⟨g,hg⟩).1, (e ⟨g,hg⟩).2, fun u hu => ?_⟩
    obtain ⟨g',hg'⟩ := e.surjective ⟨u,hu⟩
    exact congrArg Subtype.val (hg'.symm.trans (congrArg e (Subtype.ext (huniq _ g'.2))))
  exact ⟨fun _ _ hh => (unique _).unique hh rfl, fun c => (unique c).exists⟩

end Proj
end Knit

namespace Kit

/-- A value-preserving refinement of a kit. -/
structure Refines (U L : Kit b D) extends U.toKnit.Proj L.toKnit where
  wt (r : U.R) : L.wt (forget r) = U.wt r
  bijective (x : Fin b → Bool) : Function.Bijective (toProj.cfg (x := x))

namespace Refines

@[simp] theorem weight_map {U L : Kit b D} (p : U.Refines L) (m : Multiset U.R) :
    L.weight (m.map p.forget) = U.weight m := by
  simp [weight, p.wt]

end Refines

end Kit

/-! ## Economical coding of sockets -/

/-- Equivalence of socket markings. -/
def SameMatches {X K K' : Type} (s : X → Port → Socket K)
    (t : X → Port → Socket K') : Prop :=
  ∀ {x i y j}, s x i = (s y j).swap ↔ t x i = (t y j).swap

theorem SameMatches.match_iff {X K K' V : Type} {s : X → Port → Socket K}
    {t : X → Port → Socket K'} (h : SameMatches s t)
    {G : Map V} {f : V → X} :
    G.Match (onPorts s f) ↔ G.Match (onPorts t f) :=
  ⟨fun hf d => h.mp (hf d), fun hf d => h.mpr (hf d)⟩

/-! ## Numerical layers -/

def Socket.pair {K L : Type} (s : Socket K) (t : Socket L) : Socket (K × L) :=
  ((s.1, t.1), (s.2, t.2))

theorem Socket.pair_swap {K L : Type} {a c : Socket K} {b d : Socket L} :
    pair a b = (pair c d).swap ↔ a = c.swap ∧ b = d.swap := by
  simp [pair, Prod.ext_iff]
  tauto

/-- A two-layer kit. Bottom layer is the structure; the remaining
freedom is the choice of local states on that structure. -/
structure Deck (b : ℕ) (D : Type) extends Knit b D where
  rule : R → LocalRule
  cheap (r : R) (s : (rule r).state) : |(rule r).wt s| ≤ 1

namespace Deck

variable (L : Deck b D)

def full : Kit b D where
  R := (r : L.R) × (L.rule r).state
  terminal w := L.terminal w.1
  bit w := L.bit w.1
  K := L.K × ℕ
  sock w i := Socket.pair (L.sock w.1 i) ((L.rule w.1).msg w.2 i)
  pos := L.pos
  sound := by
    intro V _ hne G f hm hr
    let g (v : V) := (f v).1
    have hm' : G.Match (onPorts L.sock g) := fun d => (Socket.pair_swap.mp (hm d)).1
    obtain ⟨hi,hp⟩ := L.sound hne G g hm' (by simpa [g] using hr)
    refine ⟨?_, hp⟩
    intro d e h
    exact hi (congrArg (fun p => (p.1.1,p.2.1)) h)
  charge w := L.charge w.1
  heat w := L.heat w.1
  wt w := (L.rule w.1).wt w.2
  cheap w := L.cheap _ _

def proj : L.full.toKnit.Proj L.toKnit where
  forget w := w.1
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible h := (Socket.pair_swap.mp h).1

variable {V : Type}

theorem match_full {G : Map V} {f : V → L.full.R} :
    G.Match (onPorts L.full.sock f) ↔
      G.Match (onPorts L.sock fun v => (f v).1) ∧
      G.Match (LocalRule.messages (fun v => L.rule (f v).1) fun v => (f v).2) := by
  unfold Map.Match
  rw [← forall_and]
  exact forall_congr' fun d => Socket.pair_swap

variable {x : Fin b → Bool}

/-- Aggregate weight at a structural configuration. -/
def weight (c : L.Cfg x) : ℤ :=
  ∑ᶠ u : {u // L.proj.cfg u = c}, L.full.weight u.1.rows

end Deck

/-! ## Disintegration over projected configurations -/

open Classical

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_GrammarZipper
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Programming assemblies of windows

We have a collection of connected windows with sockets on their boundaries.
We want to assemble windows (allowing repeated copies) subject to boundary
balance. This can itself be done in a soup language. Turn each window into
many records (one per vertex); we program the sockets so that every window
necessarily appears as a unit.

We prove:

* Pack the records of given window types, with multiplicity; if boundary balance
  holds, choose a wiring on boundaries, glue, and match all sockets.
* Conversely every balanced multiset is of this form.
* If moreover one doesn't repeat a window type, and boundary sockets are
  injective, then so are all sockets.

We also factor a configuration's numerical weight over a glued family.

These are abstract formulations of the "zipper" for diagonal compression.
See `Replace` for application to windows substituting for others in a disk.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Function

variable {K X V W I : Type} {b : ℕ}

/-- Transfer soundness across presentations. -/
theorem Map.Match.transfer [Finite V] [Finite W] {G : Map V} {H : Map W}
    {sock : X → Port → Socket K} {f : V → X} {g : W → X}
    (hf : G.Match (onPorts sock f)) (hg : H.Match (onPorts sock g))
    (he : Multiset.tab f = Multiset.tab g) {terminal : X → Option (Fin b)}
    (hi : Injective (onPorts sock f)) (hp : G.Panel (terminal ∘ f)) :
    Injective (onPorts sock g) ∧ H.Panel (terminal ∘ g) := by
  obtain ⟨e, he⟩ := Multiset.tab_eq_iff.mp he.symm
  replace he := funext he
  subst g
  have hi' : Injective (onPorts sock f ∘ onDart e) := by
    refine hi.comp ?_
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    simpa [onDart] using h
  have h := hf.rename e.symm
  rw [hg.unique h hi']
  exact ⟨hi', hp.rename e.symm⟩

/-- A socket contributed by just one kind of record at just one port
measures how many times that record occurs. -/
theorem sockets_count [DecidableEq K] [DecidableEq X] (m : Multiset X)
    {sock : X → Port → Socket K} {x : X} {p : Port}
    (hx : ∀ y q, sock y q = sock x p → y = x ∧ q = p) :
    (sockets sock m).count (sock x p) = m.count x := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  rw [sockets_tab, Multiset.count_tab, Multiset.count_tab]
  exact Nat.card_congr {
    toFun d := ⟨d.1.1,(hx _ _ d.2).1⟩
    invFun i := ⟨(i.1,p), by simp [onPorts, i.2]⟩
    left_inv d := Subtype.ext (Prod.ext rfl (hx _ _ d.2).2.symm)
    right_inv _ := rfl
  }

theorem Bal.count_eq [DecidableEq X] {sock : X → Port → Socket K}
    {m : Multiset X} (h : Bal sock m) {x y : X} {p q : Port}
    (hx : ∀ z i, sock z i = sock x p → z = x ∧ i = p)
    (hy : ∀ z i, sock z i = sock y q → z = y ∧ i = q)
    (he : sock y q = (sock x p).swap) :
    m.count x = m.count y := by
  classical
  rw [← sockets_count m hx, ← sockets_count m hy, he, inBal_count.mp h]

/-- Matching on an index set. -/
def Fits (φ : I → I) (s : I → Socket K) : Prop := ∀ i, s (φ i) = (s i).swap

namespace Window

variable {k : I → ℕ}
open Map (embedDart)

def Inside {n : ℕ} (w : Window b n) (s : Dart w.V → Socket K) : Prop :=
  ∀ d, d ∉ Set.range w.stub → s (w.G.flip d) = (s d).swap

/-- Case analysis on a dart. -/
theorem dart_cases {n : ℕ} (w : Window b n) {P : Dart w.V → Prop}
    (hs : ∀ i, P (w.stub i)) (ho : ∀ d, d ∉ Set.range w.stub → P d) (d) : P d := by
  by_cases h : d ∈ Set.range w.stub
  · obtain ⟨_,rfl⟩ := h
    exact hs _
  · exact ho d h

theorem flip_out {n : ℕ} (w : Window b n) {d : Dart w.V}
    (hd : d ∉ Set.range w.stub) : w.G.flip d ∉ Set.range w.stub := by
  rintro ⟨s,h⟩
  exact hd ⟨s, by simpa [w.fixed] using congrArg w.G.flip h⟩

variable (w : ∀ i, Window b (k i))

theorem embedStub_injective : Injective (embedStub w) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have : i = j := congrArg (fun d => d.1.1) h
  subst j
  congr 1
  apply (w i).inj
  simpa [embedStub, Map.embedStub, embedDart, onDart, Prod.ext_iff] using h

/-- Identify a recognizable boundary. -/
theorem stub_bijective {p : Dart (Vert w) → Prop}
    (hp : ∀ i d, p (embedDart i d) ↔ d ∈ Set.range (w i).stub) :
    ∃ e : Stubs k ≃ Subtype p, ∀ s, ↑(e s) = embedStub w s := by
  refine ⟨Equiv.ofBijective (fun s => ⟨embedStub w s, (hp _ _).mpr ⟨_,rfl⟩⟩) ?_,
    fun _ => rfl⟩
  refine ⟨fun _ _ h => embedStub_injective w (congrArg Subtype.val h), ?_⟩
  rintro ⟨⟨⟨i,v⟩,p'⟩,h⟩
  obtain ⟨s,he⟩ := (hp i (v,p')).mp h
  exact ⟨⟨i,s⟩, Subtype.ext (congrArg (embedDart (V := fun i => (w i).V) i) he)⟩

theorem inBal_boundary [Finite I] {s : Dart (Vert w) → Socket K}
    (p : Socket K → Prop) (hp : ∀ k, p k.swap ↔ p k)
    (h : ∀ i d, p (s (embedDart i d)) ↔ d ∈ Set.range (w i).stub)
    (hb : InBal (Multiset.tab s)) :
    InBal (Multiset.tab (s ∘ embedStub w)) := by
  classical
  have bdy := hb.filter p hp
  rw [Multiset.filter_tab] at bdy
  obtain ⟨e,he⟩ := stub_bijective w (p := p ∘ s) h
  convert bdy using 1
  all_goals try with_reducible_and_instances rfl
  exact Multiset.tab_eq_iff.mpr ⟨e, fun i => congrArg s (he i).symm⟩

theorem match_glue_iff (φ : Stubs k → Stubs k) (hinv : Involutive φ)
    (s : Dart (Vert w) → Socket K) :
    (glue w φ hinv).Match s ↔
      (∀ i, (w i).Inside (s ∘ inc w i)) ∧ Fits φ (s ∘ embedStub w) := by
  constructor
  · intro h
    constructor
    · intro i d hd
      simpa only [flip_other w φ hinv i d hd] using! h (embedDart i d)
    · intro p
      simpa only [flip_stub] using! h (embedStub w p)
  · rintro ⟨hi,hf⟩
    refine Map.stub_cases (fun i => (w i).stub) ?_ ?_
    · intro p
      rw [flip_stub]
      exact hf p
    · intro i d hd
      rw [flip_other _ _ _ _ _ hd]
      exact hi i d hd

end Window

namespace Grammar.Zipper

open Window

variable {T : Type} {k : T → ℕ} (w : ∀ t, Window b (k t))
  (edge : ∀ t, Fin (k t) → Socket K)

/-- All records of a given window type. A record *is* a type-vertex pair. -/
def rows (t : T) : Multiset (Vert w) := Multiset.tab (Sigma.mk t)

def external (s : Socket K) : Socket (Key w K) := (.inr s.1, .inr s.2)

theorem external_injective : Injective (external w (K := K)) := by
  simp [Injective, external]

open Classical in
def socket (t : T) (d : Dart (w t).V) : Socket (Key w K) :=
  if h : d ∈ Set.range (w t).stub then
    external w (edge t h.choose)
  else
    (.inl (inc w t d), .inl (inc w t ((w t).G.flip d)))

def sock (r : Vert w) (p : Port) : Socket (Key w K) :=
  socket w edge r.1 (r.2,p)

theorem socket_stub (t : T) (i : Fin (k t)) :
    socket w edge t ((w t).stub i) = external w (edge t i) := by
  have h : (w t).stub i ∈ Set.range (w t).stub := ⟨_,rfl⟩
  rw [socket, dite_eq_left h, (w t).inj h.choose_spec]

theorem inside (t : T) : (w t).Inside (socket w edge t) := by
  intro d hd
  simp [socket, hd, (w t).flip_out hd]

theorem socket_unique (t : T) (d : Dart (w t).V) (hd : d ∉ Set.range (w t).stub)
    (r : Vert w) (p : Port)
    (h : sock w edge r p = socket w edge t d) :
    r = ⟨t,d.1⟩ ∧ p = d.2 := by
  rw [socket, dite_eq_right hd, sock, socket] at h
  split at h
  · simp [external] at h
  · have he := Sum.inl.inj (congrArg Prod.fst h)
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem count_eq [DecidableEq (Vert w)] {m : Multiset (Vert w)}
    (h : Bal (sock w edge) m) (t : T) (v v' : (w t).V) :
    m.count ⟨t,v⟩ = m.count ⟨t,v'⟩ := by
  refine ((w t).conn v v').const (fun v => m.count ⟨t,v⟩) ?_
  refine (w t).dart_cases (fun i => by rw [(w t).fixed]) ?_
  intro d hd
  exact h.count_eq (socket_unique w edge t d hd)
    (socket_unique w edge t _ ((w t).flip_out hd)) (inside w edge t d hd)

section
open Classical

theorem count_flat (m : Multiset T) (r : Vert w) :
    (m.bind (rows w)).count r = m.count r.1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.cons_bind, Multiset.count_add, ih, add_comm,
        Multiset.count_cons, Nat.add_right_inj, rows, Multiset.count_tab]
    obtain ⟨s,v⟩ := r
    split
    · rename_i h
      change s = t at h
      subst s
      simp
    · rename_i h
      have : t ≠ s := Ne.symm h
      simp [this]

@[simp] theorem pack_flat (m : Multiset T) : pack w (m.bind (rows w)) = m := by
  rw [Multiset.ext]
  intro t
  rw [count_pack, count_flat]
  rfl

theorem flat_pack {m : Multiset (Vert w)} (h : Bal (sock w edge) m) :
    (pack w m).bind (rows w) = m := by
  rw [Multiset.ext]
  rintro ⟨t,v⟩
  rw [count_flat, count_pack]
  exact count_eq w edge h t _ _

end

/-! ### Presenting a family -/

variable (f : I → T)

abbrev windows (i : I) : Window b (k (f i)) := w (f i)

abbrev present (v : Vert (windows w f)) : Vert w := ⟨f v.1,v.2⟩

theorem tab_present [Finite I] :
    Multiset.tab (present w f) = (Multiset.tab f).bind (rows w) := by
  rw [Multiset.tab_sigma, Multiset.bind, Multiset.map_tab]
  rfl

abbrev stubs (s : Stubs (fun i => k (f i))) := edge (f s.1) s.2

theorem sock_stub (s) :
    onPorts (sock w edge) (present w f) (embedStub (windows w f) s) =
      external w (stubs edge f s) :=
  socket_stub ..

theorem matches_glue {φ : Stubs (fun i => k (f i)) → Stubs (fun i => k (f i))}
    (hinv : Involutive φ) (hφ : Fits φ (stubs edge f)) :
    (glue (windows w f) φ hinv).Match (onPorts (sock w edge) (present w f)) := by
  rw [match_glue_iff]
  refine ⟨fun i => inside w edge (f i), ?_⟩
  intro s
  simp only [comp_apply, sock_stub, hφ s]
  rfl

theorem balanced [Finite I] :
    Bal (sock w edge) ((Multiset.tab f).bind (rows w)) ↔
      InBal (Multiset.tab (stubs edge f)) := by
  rw [← tab_present]
  constructor
  · rw [Bal, sockets_tab]
    intro h
    let p (s : Socket (Key w K)) : Prop := s.1.isRight ∧ s.2.isRight
    have hstub (i : I) (d : Dart (w (f i)).V) :
        p (socket w edge (f i) d) ↔ d ∈ Set.range (w (f i)).stub := by
      by_cases hd : d ∈ Set.range (w (f i)).stub <;> simp [socket, p, external, hd]
    rw [← inBal_map (external w) (fun _ => rfl) (external_injective w),
        Multiset.map_tab, ← funext (sock_stub w edge f)]
    exact inBal_boundary (windows w f) (s := onPorts (sock w edge) (present w f))
      p (fun _ => and_comm) hstub h
  · intro h
    obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp h
    exact bal_tab.mpr ⟨_,matches_glue w edge f hinv hφ⟩

theorem injective_present (hf : Injective f) : Injective (present w f) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have : i = j := hf (congrArg Sigma.fst h)
  subst j
  simpa [present] using h

theorem injective_sock (hf : Injective f) (hs : Injective (stubs edge f)) :
    Injective (onPorts (sock w edge) (present w f)) := by
  let s := onPorts (sock w edge) (present w f)
  have internal (i : I) (d : Dart (windows w f i).V)
      (hd : d ∉ Set.range (windows w f i).stub) (e : Dart (Vert (windows w f)))
      (he : s e = s (inc (windows w f) i d)) :
      e = inc (windows w f) i d := by
    obtain ⟨h₁,h₂⟩ := socket_unique w edge (f i) d hd _ _ he
    exact Prod.ext (injective_present w f hf h₁) h₂
  rw [Injective]
  refine Map.stub_cases (fun i => (windows w f i).stub) ?_
    (fun i d h e he => (internal i d h e he.symm).symm)
  intro x
  refine Map.stub_cases (fun i => (windows w f i).stub) ?_
    (fun i d h he => internal i d h _ he)
  intro y he
  rw [sock_stub, sock_stub] at he
  rw [hs (external_injective w he)]

end Grammar.Zipper

/-! ### Factorization of numerical values -/

namespace Window

variable {k : I → ℕ} (w : ∀ i, Window b (k i))

/-- Boundary messages of width `l`, compatible with the wiring. -/
@[ext] structure Boundary (φ : Stubs k → Stubs k) (l : ℕ) where
  msg : Stubs k → Socket ℕ
  fits : Fits φ msg
  small : ∀ s, (msg s).1 < 2^l ∧ (msg s).2 < 2^l

open Classical

/-- Open partition function on one window. -/
def part {n : ℕ} (W : Window b n) (r : W.V → LocalRule) : (Fin n → Socket ℕ) → ℤ :=
  W.G.partition r W.stub

end Window

/-! ### Terminal and cost statistics on assemblies -/

variable {Y D : Type}

section
variable (t : X → Option (Fin b)) (β : X → Bool)

theorem observations_tab [Finite V] (f : V → X) :
    observations t β (Multiset.tab f) =
      observations (t ∘ f) (β ∘ f) (Multiset.tab id) := by
  rw [← observations_map, Multiset.map_tab]
  rfl

end

namespace Knit

variable (L : Knit b D) {x : Fin b → Bool}

def obs (m : Multiset L.R) := observations L.terminal L.bit m

def terms (m : Multiset L.R) := (L.obs m).card

theorem roots_obs (m : Multiset L.R) :
    L.roots m = ((L.obs m).map Prod.fst).count ⟨0,L.pos⟩ :=
  (count_observations ..).symm

theorem exposes_obs (m : Multiset L.R) :
    L.Exposes x m ↔ ∀ i y, (i,y) ∈ L.obs m → y = x i := by
  simp only [obs, mem_observations]
  constructor
  · rintro h i y ⟨r,hr,he,rfl⟩
    exact h r hr i he
  · exact fun h r hr i he => h i _ ⟨r,hr,he,rfl⟩

theorem valid_obs (m : Multiset L.R) :
    L.Valid x m ↔ Bal L.sock m ∧
      ((L.obs m).map Prod.fst).count ⟨0,L.pos⟩ = 1 ∧
      ∀ i y, (i,y) ∈ L.obs m → y = x i := by
  rw [← roots_obs, ← exposes_obs]
  exact ⟨fun h => ⟨h.1,h.2,h.3⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem terms_zero (m : Multiset L.R) :
    L.terms m = 0 ↔ ∀ r ∈ m, L.terminal r = none := by
  rw [terms, obs, Multiset.card_eq_zero, observations_eq_zero]

end Knit

/-! ### Counting soups and tuples of soups -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_GrammarReplace
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Factorization of configurations through windows

A `CutDeck` is a deck (two-layer grammar) where local labels have already set up
a good partition into small parts. We want to perform surgery on whole parts,
modifying the numerical layer. Here we give the structural setup:

* A **descriptor** of one part is just a multiset of at most `cap` records.
  We require that these records can be laid out in a window: connected;
  `OpenLift` for the later surgery; boundary recognizable from socket keys;
  common part name realized at a leader vertex. Make fixed, arbitrary layout
  choices.
* Every structural configuration expands uniquely as a multiset of
  descriptors (and these are distinct).
* One can study such a configuration using an **exhibit**, where the parts
  are indexed and we have a wiring of their boundaries. The graph assembled
  from the chosen windows is a genuine realization of the configuration.
  In particular we get both quantitative bounds and a factorization of
  its numerical value.

The partitioning certificates are not external global choices. Any putative
assembly of part descriptions, as long as the outer sockets balance and the root
count is right, will already correspond to a genuine configuration, and will
already be its partition. No multiplicity or consistency correction is needed.

We then formalize the replacement step. A `Catalog` gives a finite list
of alternative windows per descriptor. We show how to build a new deck
representing all assemblies of the alternatives. Each new configuration
is uniquely an old configuration with one choice per part.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open Function Window

/-- Deck decorated with a good partition. -/
structure CutDeck (b : ℕ) (D : Type) (rate cap : ℕ) extends Deck b D where
  Id : Type
  name : R → Id
  part : R → Id
  peer : K → Id
  own (r : R) (p : Port) : peer (sock r p).1 = part r
  guarantee {V : Type} [Finite V] {x : Fin b → Bool} {f : V → R}
      (hv : toKnit.Valid x (Multiset.tab f))
      {G : Map V} (hm : G.Match (onPorts sock f)) :
    Injective (name ∘ f) ∧ Cut G (name ∘ f) (part ∘ f) rate cap

namespace CutDeck

variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
    (L : CutDeck b D rate cap)

def outer (s : Socket L.K) : Prop := L.peer s.1 ≠ L.peer s.2

/-- Layout of a part as a window. -/
structure Layout where
  k : ℕ
  W : Window b k
  row : W.V → L.R
  id : L.Id
  part (v : W.V) : L.part (row v) = id
  leader : ∃ v, L.name (row v) = id
  term (v : W.V) : W.terminal v = L.terminal (row v)
  small : Nat.card W.V ≤ cap
  cross (d : Dart W.V) : L.outer (onPorts L.sock row d) ↔ d ∈ Set.range W.stub
  inside : W.Inside (onPorts L.sock row)
  lift : W.G.OpenLift (List.ofFn W.stub)
  pos : (∀ v, W.terminal v = none) → 0 < k

@[ext] structure Desc where
  rows : Multiset L.R
  spec : ∃ a : L.Layout, Multiset.tab a.row = rows

variable {L}

namespace Desc

variable (d : L.Desc)

def layout : L.Layout := d.spec.choose

abbrev k := d.layout.k
abbrev W : Window b d.k := d.layout.W
abbrev row (v : d.W.V) : L.R := d.layout.row v

theorem tab_row : Multiset.tab d.row = d.rows := d.spec.choose_spec

/-- Boundary sockets. -/
def edge (s : Fin d.k) := onPorts L.sock d.row (d.W.stub s)

abbrev rule (v : d.W.V) : LocalRule := L.rule (d.row v)

abbrev size := d.rows.card
abbrev terms := L.terms d.rows
abbrev mass (q : ℕ) := L.mass q d.rows
abbrev cost := L.cost d.rows

theorem card : Nat.card d.W.V = d.size := by
  rw [size, ← d.tab_row, Multiset.card_tab]

theorem small : d.size ≤ cap := d.card ▸ d.layout.small

theorem size_pos : 0 < d.size := d.card ▸ Nat.card_pos

theorem terms_zero : d.terms = 0 ↔ ∀ v, d.W.terminal v = none := by
  rw [terms, Knit.terms_zero, ← d.tab_row]
  simp [W, row, d.layout.term]

theorem k_pos (h : d.terms = 0) : 0 < d.k :=
  d.layout.pos (d.terms_zero.mp h)

end Desc

instance instFiniteDesc : Finite L.Desc := (finite_card_soup (fun _ _ => Desc.ext) Desc.small).1

/-! ### Existence of decomposition -/

/-- Flatten a multiset of descriptors. -/
def flat (p : Multiset L.Desc) := p.bind Desc.rows

/-! ### Presenting an assembly -/

section

variable {I : Type} (d : I → L.Desc)

abbrev arity (i : I) := (d i).k

abbrev windows (i : I) : Window b (arity d i) := (d i).W

abbrev present (v : Vert (windows d)) : L.R := (d v.1).row v.2

theorem tab_present [Finite I] :
    Multiset.tab (present d) = flat (Multiset.tab d) := by
  rw [Multiset.tab_sigma, flat, Multiset.bind, Multiset.map_tab,
      ← funext (fun i => (d i).tab_row)]
  rfl

theorem terminal_present :
    L.terminal ∘ present d = terminals (windows d) :=
  funext fun v => (Desc.layout (d v.1)).term v.2 |>.symm

abbrev stubs (s : Stubs (arity d)) := (d s.1).edge s.2

theorem cross (i : I) (p : Dart (windows d i).V) :
    L.outer (onPorts L.sock (present d) (inc (windows d) i p)) ↔
      p ∈ Set.range (windows d i).stub :=
  (d i).layout.cross p

theorem glue_match {φ : Stubs (arity d) → Stubs (arity d)} (hinv : Involutive φ)
    (hφ : Fits φ (stubs d)) :
    (glue (windows d) φ hinv).Match (onPorts L.sock (present d)) :=
  (match_glue_iff ..).mpr ⟨fun i => (d i).layout.inside, hφ⟩

variable [Finite I]

theorem bal_flat :
    Bal L.sock (flat (Multiset.tab d)) ↔ InBal (Multiset.tab (stubs d)) := by
  rw [← tab_present]
  constructor
  · rw [Bal, sockets_tab]
    intro h
    exact inBal_boundary (windows d) (s := onPorts L.sock (present d))
      L.outer (fun _ => ne_comm) (cross d) h
  · intro h
    obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp h
    exact bal_tab.mpr ⟨_,glue_match d hinv hφ⟩

/-! ### Uniqueness of decomposition -/

theorem id_injective (hv : L.Valid x (flat (Multiset.tab d))) :
    Injective (fun i => (d i).layout.id) := by
  rw [← tab_present] at hv
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  have hinj := (L.guarantee hv hm).1
  intro i j he
  obtain ⟨u,hu⟩ := (d i).layout.leader
  obtain ⟨v,hv⟩ := (d j).layout.leader
  have : (⟨i,u⟩ : Vert (windows d)) = ⟨j,v⟩ := hinj ((hu.trans he).trans hv.symm)
  exact congrArg Sigma.fst this

theorem desc_injective (hv : L.Valid x (flat (Multiset.tab d))) : Injective d :=
  fun _ _ h => id_injective d hv (congrArg (fun d => d.layout.id) h)

open Classical in
theorem filter_flat (hv : L.Valid x (flat (Multiset.tab d))) (i : I) :
    (flat (Multiset.tab d)).filter (fun r => L.part r = (d i).layout.id) = (d i).rows := by
  rw [← tab_present, Multiset.filter_tab, ← (d i).tab_row]
  symm
  refine Multiset.tab_eq_iff.mpr ⟨Equiv.ofBijective
    (fun v => ⟨⟨i,v⟩,(d i).layout.part v⟩) ?_, fun _ => rfl⟩
  constructor
  · intro v w h
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · rintro ⟨⟨j,v⟩,he⟩
    have : j = i := id_injective d hv (((d j).layout.part v).symm.trans he)
    subst j
    exact ⟨v,rfl⟩

end

open Classical in
theorem mem_flat {p : Multiset L.Desc} (hv : L.Valid x (flat p)) (r : L.Desc) :
    r ∈ p ↔ (flat p).filter (fun a => L.part a = r.layout.id) = r.rows := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  rw [Multiset.mem_tab]
  constructor
  · rintro ⟨i,rfl⟩
    exact filter_flat d hv i
  · intro he
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp r.size_pos
    rw [← he, Multiset.mem_filter, ← tab_present, Multiset.mem_tab] at ha
    obtain ⟨⟨⟨i,v⟩,rfl⟩,ha⟩ := ha
    have : (d i).layout.id = r.layout.id := ((d i).layout.part v).symm.trans ha
    refine ⟨i,Desc.ext ?_⟩
    rw [← filter_flat d hv i, this, he]

theorem nodup {p : Multiset L.Desc} (hv : L.Valid x (flat p)) : p.Nodup := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  exact Multiset.nodup_tab.mpr (desc_injective d hv)

theorem unique {p q : Multiset L.Desc} (hv : L.Valid x (flat p))
    (he : flat p = flat q) : p = q := by
  have hq : L.Valid x (flat q) := he ▸ hv
  rw [Multiset.Nodup.ext (nodup hv) (nodup hq)]
  intro r
  rw [mem_flat hv, mem_flat hq, he]

/-! ### Exhibits -/

/-- A presentation by descriptors, together with wiring. -/
structure Exhibit (L : CutDeck b D rate cap) (c : L.Cfg x) where
  I : Type
  [finite : Fintype I]
  d : I → L.Desc
  rows : flat (Multiset.tab d) = c.rows
  φ : Stubs (arity d) → Stubs (arity d)
  inv : Involutive φ
  fits : Fits φ (stubs d)

attribute [instance] Exhibit.finite

namespace Exhibit

variable {c : L.Cfg x} (P : L.Exhibit c)

theorem valid : L.Valid x (flat (Multiset.tab P.d)) := P.rows.symm ▸ c.valid

theorem inj : Injective P.d := desc_injective P.d P.valid

theorem tab : Multiset.tab (present P.d) = c.rows :=
  (tab_present _).trans P.rows

theorem tab_unique {p : Multiset L.Desc} (hp : flat p = c.rows) :
    p = Multiset.tab P.d :=
  (unique P.valid (P.rows.trans hp.symm)).symm

abbrev disk : Map (Vert (windows P.d)) := glue (windows P.d) P.φ P.inv

theorem realized : P.disk.Match (onPorts L.sock (present P.d)) :=
  glue_match P.d P.inv P.fits

theorem panel : P.disk.Panel (terminals (windows P.d)) := by
  rw [← terminal_present]
  exact (c.valid.sound P.tab P.realized).2

theorem stubs_inj : Injective (stubs P.d) :=
  (c.valid.sock_inj P.tab).comp (embedStub_injective (windows P.d))

abbrev Data (l : ℕ) := Boundary P.φ l

end Exhibit

def Desc.value (d : L.Desc) : (Fin d.k → Socket ℕ) → ℤ :=
  d.W.part d.rule

/-! ## The catalog and its expansion in a new deck

A catalog lists alternative windows per descriptor, suitably decorated
(new local rules, new temperature, pay a charge once per window). All
alternatives are allowed independently.

The key result is `Catalog.equiv`: the configurations of our new deck
project onto a subset of old configurations; the fiber over *every*
old configuration, given an exhibit, is just the product of the alternative
lists. The weight of each new configuration factors over the same wiring.
-/

/-- A single alternative. -/
structure Alt (d : L.Desc) where
  W : Window b d.k
  subs : d.W.Subs W
  bit : W.V → Bool
  obs : observations W.terminal bit (Multiset.tab id) = L.obs d.rows
  heat : W.V → ℕ
  rule : W.V → LocalRule
  cheap (v : W.V) (s : (rule v).state) : |(rule v).wt s| ≤ 1
  e : ℤ

namespace Alt

variable {d : L.Desc} (a : Alt d)

def size := Nat.card a.W.V

def mass (q : ℕ) := (Multiset.tab fun v => q ^ a.heat v).sum

def value : (Fin d.k → Socket ℕ) → ℤ :=
  a.W.part a.rule

end Alt

structure Catalog (L : CutDeck b D rate cap) (E : Type) where
  count : L.Desc → ℕ
  alt : (d : L.Desc) → Fin (count d) → Alt d
  charge : (d : L.Desc) → Fin (count d) → (E → ℤ)

namespace Catalog

variable {E : Type} (C : L.Catalog E)

abbrev J (d : L.Desc) := Fin (C.count d)

abbrev Tag := (d : L.Desc) × C.J d

abbrev win (t : C.Tag) : Window b t.1.k := (C.alt t.1 t.2).W

abbrev edge (t : C.Tag) := t.1.edge

abbrev R := Vert C.win

def bit (r : C.R) := (C.alt r.1.1 r.1.2).bit r.2

def terminal (r : C.R) := (C.win r.1).terminal r.2

abbrev sock := Zipper.sock C.win C.edge

/-- Input expansion of a multiset of tags. -/
def before (p : Multiset C.Tag) := flat (p.map Sigma.fst)

/-- Output expansion. -/
def after (p : Multiset C.Tag) := p.bind (Zipper.rows C.win)

/-- Repackaging map (inverse of `after` on balanced records). -/
abbrev pack := Zipper.pack C.win

theorem bal_after (p : Multiset C.Tag) :
    Bal C.sock (C.after p) ↔ Bal L.sock (C.before p) := by
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  rw [after, sock, Zipper.balanced, before, Multiset.map_tab, bal_flat]

theorem obs_after (p : Multiset C.Tag) :
    observations C.terminal C.bit (C.after p) = L.obs (C.before p) := by
  rw [after, observations_bind, before, flat, Knit.obs, observations_bind,
      Multiset.bind_map]
  congr 1
  funext t
  rw [Zipper.rows, observations_tab]
  exact (C.alt _ _).obs

theorem pack_after (p : Multiset C.Tag) : C.pack (C.after p) = p :=
  Zipper.pack_flat ..

theorem after_pack {m : Multiset C.R} (h : Bal C.sock m) :
    C.after (C.pack m) = m :=
  Zipper.flat_pack _ _ h

/-- Soundness after expansion, reduced to the case where the input
expansion is already known valid. -/
theorem sound_valid {V : Type} [Finite V] {G : Map V} {g : V → C.R}
    (hm : G.Match (onPorts C.sock g))
    {I : Type} [Fintype I] (f : I → C.Tag)
    (he : C.after (Multiset.tab f) = Multiset.tab g)
    (hv : L.Valid x (C.before (Multiset.tab f))) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  let d (i : I) := (f i).1
  replace hv : L.Valid x (flat (Multiset.tab d)) := by
    rwa [before, Multiset.map_tab] at hv
  obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp ((bal_flat d).mp hv.bal)
  let P : L.Exhibit ⟨_,hv⟩ := ⟨I,d,rfl,φ,hinv,hφ⟩

  have hf : Injective f := fun _ _ h => P.inj (congrArg Sigma.fst h)
  rw [after, ← Zipper.tab_present] at he
  refine Map.Match.transfer
    (Zipper.matches_glue C.win C.edge f hinv hφ) hm he
    (Zipper.injective_sock C.win C.edge f hf P.stubs_inj) ?_
  change (glue (Zipper.windows C.win f) φ hinv).Panel (terminals _)
  exact glue_subs (W := windows d) (fun i => (C.alt _ _).subs) P.panel

theorem sound {V : Type} [Finite V] (hne : Nonempty V) (G : Map V) (g : V → C.R)
    (hm : G.Match (onPorts C.sock g))
    (hr : ((Multiset.tab g).map C.terminal).count (some ⟨0,L.pos⟩) ≤ 1) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  have hb := bal_tab.mpr ⟨_,hm⟩
  obtain ⟨p,hp⟩ : ∃ p, C.after p = Multiset.tab g := ⟨_,C.after_pack hb⟩
  have hb' := (C.bal_after p).mp (hp.symm ▸ hb)
  have hr' : L.roots (C.before p) ≤ 1 := by
    rw [Knit.roots_obs, ← C.obs_after p, hp, count_observations]
    exact hr
  have hn : C.before p ≠ 0 := by
    obtain ⟨v⟩ := hne
    have : g v ∈ C.after p := hp.symm ▸ Multiset.mem_tab.mpr ⟨_,rfl⟩
    obtain ⟨t,ht,_⟩ := Multiset.mem_bind.mp this
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp t.1.size_pos
    have : a ∈ C.before p :=
      (Multiset.mem_bind.mpr ⟨t.1,Multiset.mem_map.mpr ⟨t,ht,rfl⟩,ha⟩)
    intro h
    rw [h] at this
    simp at this
  obtain ⟨x,hv,_⟩ := Knit.existsUnique_valid hb' hr' hn
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  exact C.sound_valid hm f hp hv

open Classical in
/-- The expanded deck. A record is a vertex of a tagged window. -/
def output : Deck b E where
  R := C.R
  terminal := C.terminal
  bit := C.bit
  K := Zipper.Key C.win L.K
  sock := C.sock
  pos := L.pos
  sound := C.sound
  charge r := if r.2 = Classical.ofNonempty then C.charge r.1.1 r.1.2 else 0
  heat r := (C.alt r.1.1 r.1.2).heat r.2
  rule r := (C.alt r.1.1 r.1.2).rule r.2
  cheap r := (C.alt r.1.1 r.1.2).cheap r.2

theorem valid_after (p : Multiset C.Tag) :
    C.output.Valid x (C.after p) ↔ L.Valid x (C.before p) := by
  have he : C.output.obs (C.after p) = L.obs (C.before p) := C.obs_after p
  change C.output.toKnit.Valid x (C.after p) ↔ L.toDeck.toKnit.Valid x (C.before p)
  have hout := C.output.toKnit.valid_obs (x := x) (C.after p)
  have hin := L.toDeck.toKnit.valid_obs (x := x) (C.before p)
  refine hout.trans (Iff.trans ?_ hin.symm)
  exact and_congr (C.bal_after p) (he ▸ Iff.rfl)

/-- Send a new configuration to the old. -/
def back (u : C.output.Cfg x) : L.Cfg x :=
  ⟨C.before (C.pack u.rows), (C.valid_after _).mp ((C.after_pack u.valid.bal).symm ▸ u.valid)⟩

section

variable {c : L.Cfg x} (P : L.Exhibit c)

abbrev Choices := (i : P.I) → C.J (P.d i)

abbrev tag (j : C.Choices P) (i : P.I) : C.Tag := ⟨P.d i,j i⟩

abbrev tags (j : C.Choices P) := Multiset.tab (C.tag P j)

theorem before_tags (j : C.Choices P) : C.before (C.tags P j) = c.rows := by
  rw [before, tags, Multiset.map_tab]
  exact P.rows

/-- Expand an exhibit with a tuple of choices. -/
def expand (j : C.Choices P) : C.output.Cfg x :=
  ⟨C.after (C.tags P j), by
    rw [C.valid_after, C.before_tags]
    exact c.valid⟩

theorem back_expand (j : C.Choices P) : C.back (C.expand P j) = c := by
  apply Knit.Cfg.ext
  change C.before (C.pack (C.after (C.tags P j))) = _
  rw [C.pack_after, C.before_tags]

theorem lift_multiset {I X : Type} [Finite I] {Y : X → Type}
    {m : Multiset (Sigma Y)} {f : I → X}
    (h : m.map Sigma.fst = Multiset.tab f) :
    ∃ j : (i : I) → Y (f i), Multiset.tab (fun i => (⟨_,j i⟩ : Sigma Y)) = m := by
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq h
  rw [← funext hg]
  exact ⟨fun i => (g i).2, rfl⟩

theorem surj (u : C.output.Cfg x) (h : C.back u = c) : ∃ j, C.expand P j = u := by
  have e : (C.pack u.rows).map Sigma.fst = Multiset.tab P.d :=
    P.tab_unique (congrArg Knit.Cfg.rows h)
  obtain ⟨j,hj⟩ := lift_multiset e
  exact ⟨j,Knit.Cfg.ext ((congrArg C.after hj).trans (C.after_pack u.valid.bal))⟩

theorem injective : Injective (C.expand P) := by
  intro j k h
  have he : C.tags P j = C.tags P k := by
    rw [← C.pack_after (C.tags P j), ← C.pack_after (C.tags P k)]
    exact congrArg (fun u => C.pack u.rows) h
  have ht : C.tag P j = C.tag P k :=
    Multiset.tab_ext P.inj (p := Sigma.fst) (fun _ => rfl) (fun _ => rfl) he
  exact funext fun i => eq_of_heq (Sigma.mk.inj (congrFun ht i)).2

/-- No overcount, no undercount. -/
def equiv : C.Choices P ≃ {u // C.back u = c} :=
  Equiv.ofBijective (fun j => ⟨C.expand P j,C.back_expand P j⟩) ⟨
    fun _ _ h => C.injective P (congrArg Subtype.val h),
    fun u => (C.surj P u.1 u.2).imp fun _ h => Subtype.ext h⟩

end

/-! ### Accounting identities -/

end Catalog
end CutDeck

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_GrammarReset
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resetting a grammar

Introduce the quantitative invariants for a single grammar and the operation at
the start of each round. Most information is **demoted** to numerical state. We
retain only the "metadata" (structural parameters like temperature and additive
statistics like exponent) on the structural layer and add the local certificates
there. This keeps the structural layer extremely small: the *whole-part descriptions*
for surgery are then affordable.

The precise statement uses a `Kit.Refines` map from the new kit to the old one,
so this operation is exact. On the structural level we may have introduced
configurations with no numerical states, and for later surgery it's crucial to
certify *even those* as good panels with small cuts.

We also give initialization from a slab here.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open Function

variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}

/-- Per-kit invariant.

In particular, a record with temperature `h` is allowed width `(h+1)*w` in bits. -/
structure Well (U : Kit b D) (K w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : U.Cfg x) : c.rows.card ≤ n
  heat (r : U.R) : U.heat r ≤ K
  charge (r : U.R) (d : D) : |U.charge r d| ≤ Z
  records (h : ℕ) : Nat.card {r // U.heat r ≤ h} ≤ 2^((h+1)*w)

/-- Conditions needed for a round of surgery.

The basic width for clean records, `2*w`, will be the width used in the patch rule.
For liminal alternatives (high or low exponent), new temperatures will be large
upon replacement and we will spend several rounds cooling these back to zero
before applying any more replacements there. -/
structure Ready (L : CutDeck b D rate K) (w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : L.Cfg x) : c.rows.card ≤ n
  heat (r : L.R) : L.heat r ≤ K
  charge (r : L.R) (d : D) : |L.charge r d| ≤ Z
  vocabulary : (Nat.card L.R + 2)^K ≤ 2^w
  small (r : L.R) : (L.rule r).Small ((K+1)*(2*w))
  clean (r : L.R) (h : L.heat r = 0) : (L.rule r).Small (2*w)
  states (r : L.R) : Nat.card (L.rule r).state ≤ 2^((L.heat r + 1)*w)

section

variable [NeZero b] {U : Kit b D}

structure Reset (U : Kit b D) (rate K w Z n : ℕ) where
  well : Well U K w Z n
  cert : PanelCert n b
  sep : SepScheme n rate K
  send : U.R → Port → Socket ℕ
  same : SameMatches U.sock send
  max_send (r : U.R) (p : Port) :
    max (send r p).1 (send r p).2 < 2^((K+1)*(2*w))
  max_clean (r : U.R) (h : U.heat r = 0) (p : Port) :
    max (send r p).1 (send r p).2 < 2^(2*w)

namespace Reset

variable (p : Reset U rate K w Z n)

def profile (r : U.R) : Profile b D K Z :=
  (U.terminal r, U.bit r, ⟨_,Nat.lt_succ_of_le (p.well.heat r)⟩, fun d =>
    ⟨_, Finset.mem_Icc.mpr (abs_le.mp (p.well.charge r d))⟩)

abbrev Label := Profile b D K Z × p.cert.alphabet × p.sep.alphabet

def test (e : Env p.Label) : Prop :=
  p.cert.test (e.map fun l => (l.1.1,l.2.1)) ∧
  p.sep.test (e.map fun l => (p.cert.name l.2.1,l.2.2))

abbrev Tile := {e // p.test e}

abbrev data (r : p.Tile) : Profile b D K Z := r.1.self.1

def terminal (r : p.Tile) := (p.data r).1

def name (r : p.Tile) := p.cert.name r.1.self.2.1

def part (r : p.Tile) := p.sep.key r.1.self.2.2

abbrev sock (r : p.Tile) := r.1.sock

def rule (r : p.Tile) : LocalRule where
  state := {s : U.R // p.profile s = p.data r}
  msg s := p.send s.1
  wt s := U.wt s.1

variable {V : Type}

theorem realize {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f)) (v : V) :
    (f v).1 = G.env (fun u => (f u).1.self) v :=
  (Map.match_env (e := fun u => (f u).1)).mp hm v

theorem pass {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f)) (v : V) :
    p.test (G.env (fun u => (f u).1.self) v) :=
  p.realize hm v ▸ (f v).2

theorem sound [Finite V] (hne : Nonempty V)
    {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f))
    (hr : ((Multiset.tab f).map p.terminal).count (some 0) ≤ 1) :
    (Injective (onPorts p.sock f) ∧ G.Panel (p.terminal ∘ f)) ∧
    Injective (p.name ∘ f) ∧ Cut G (p.name ∘ f) (p.part ∘ f) rate K ∧
    Nat.card V ≤ n := by
  let t := p.terminal ∘ f
  let c (v : V) := (f v).1.self.2.1
  have hc (v : V) : p.cert.test (G.env (fun u => (t u,c u)) v) :=
    (p.pass hm v).1
  obtain ⟨v,hv⟩ := p.cert.rooted G t c hc (Classical.choice hne)
  rw [Multiset.map_tab, Multiset.count_tab, Finite.card_le_one_iff_subsingleton] at hr
  obtain ⟨hp,hi,hs⟩ := p.cert.sound G t
    ⟨v,hv,fun u hu => congrArg Subtype.val (hr.1 ⟨u,hu⟩ ⟨v,hv⟩)⟩ c hc
  refine ⟨⟨?_,hp⟩,hi,
    p.sep.cut G (p.name ∘ f) hi (fun u => (f u).1.self.2.2) (fun u => (p.pass hm u).2),
    hs⟩
  intro d e h
  have he := congrArg Prod.fst h
  exact Prod.ext
    (hi (congrArg (fun a => p.cert.name a.1.2.1) he))
    (congrArg (fun a : Dart p.Label => a.2) he)

theorem unique_lift [Finite V] {G : Map V} (a : V → Profile b D K Z)
    (hp : G.Panel (fun v => (a v).1)) (hs : Nat.card V ≤ n) :
    ∃! f : V → p.Tile, (∀ v, a v = p.data (f v)) ∧ G.Match (onPorts p.sock f) := by
  let t (v : V) := (a v).1
  obtain ⟨c,hc,uc⟩ := p.cert.valid G t hs hp
  have hi := (p.cert.sound G t (hp.each 0) c hc).2.1
  obtain ⟨s,hcert,us⟩ := p.sep.valid G _ hi
  let l (v : V) : p.Label := (a v,c v,s v)
  refine ⟨fun v => ⟨G.env l v,hc v,hcert v⟩,
    ⟨(fun _ => rfl), G.match_env_of l⟩, ?_⟩
  rintro f ⟨ha,hm⟩
  have he : (fun v => (f v).1.self.2.1) = c := uc _ (fun v => by
    unfold t
    rw [funext ha]
    exact (p.pass hm v).1)
  have he' : (fun v => (f v).1.self.2.2) = s := us _ (fun v => by
    rw [← he]
    exact (p.pass hm v).2)
  have : (fun v => (f v).1.self) = l :=
    funext fun v => Prod.ext (ha v).symm (Prod.ext (congrFun he v) (congrFun he' v))
  exact funext fun v => Subtype.ext ((p.realize hm v).trans (by rw [this]))

variable [Finite D]

def deck : CutDeck b D rate K where
  R := p.Tile
  terminal := p.terminal
  bit r := (p.data r).2.1
  K := Dart p.Label
  sock := p.sock
  pos := U.pos
  sound := fun hne _ _ hm hr => (p.sound hne hm hr).1
  charge r d := (p.data r).2.2.2 d
  heat r := (p.data r).2.2.1
  rule := p.rule
  cheap _ s := U.cheap s.1
  Id := Fin n
  name := p.name
  part := p.part
  peer k := p.sep.key k.1.2.2
  own _ _ := rfl
  guarantee := by
    intro _ _ _ _ hv _ hm
    obtain ⟨-,hi,hc,-⟩ := p.sound (hv.nonempty rfl) hm hv.roots.le
    exact ⟨hi,hc⟩

def proj : p.deck.full.toKnit.Proj U.toKnit where
  forget r := r.2.1
  terminal r := congrArg Prod.fst r.2.2
  bit r := congrArg (fun a => a.2.1) r.2.2
  charge r := congrArg (fun a d => (a.2.2.2 d).1) r.2.2
  heat r := congrArg (fun a => a.2.2.1.val) r.2.2
  compatible h := p.same.mpr (Socket.pair_swap.mp h).2

theorem full_ext {r s : p.deck.full.R} (hrt : r.1 = s.1)
    (hs : p.proj.forget r = p.proj.forget s) : r = s := by
  obtain ⟨r,a⟩ := r
  obtain ⟨s,b⟩ := s
  change r = s at hrt
  subst s
  exact congrArg _ (Subtype.ext hs)

def refines : p.deck.full.Refines U where
  toProj := p.proj
  wt _ := rfl
  bijective x := by
    apply p.proj.bijective_cfg
    intro V _ G f hv hm
    have hs := p.well.size ⟨_,hv⟩
    change (Multiset.tab f).card ≤ _ at hs
    rw [Multiset.card_tab] at hs
    obtain ⟨t,⟨ha,ht⟩,hu⟩ := p.unique_lift (p.profile ∘ f) (hv.sound rfl hm).2 hs
    refine ⟨(fun v => ⟨t v, f v, ha v⟩), ⟨(fun _ => rfl),
      p.deck.toDeck.match_full.mpr ⟨ht, (SameMatches.match_iff p.same).mp hm⟩⟩, ?_⟩
    rintro g ⟨hf,hg⟩
    have : (fun v => (g v).1) = t := hu _ ⟨
      (fun v => by rw [comp_apply, ← hf]; exact (g v).2.2),
      (p.deck.toDeck.match_full.mp hg).1⟩
    exact funext fun v => p.full_ext (congrFun this v) (hf v)

end Reset
end

/-! ## Initialization -/

namespace Init

variable (S : Slab b)

def socket (v : S.V) (i : Port) : Socket (Dart S.V) :=
  ((v,i), S.G.flip (v,i))

theorem socket_match : S.G.Match (onPorts (socket S) id) := by
  intro d
  simp [socket, onPorts]

theorem socket_inj : Injective (onPorts (socket S) id) :=
  fun _ _ h => congrArg Prod.fst h

theorem uniform [DecidableEq S.V] {m : Multiset S.V}
    (hm : Bal (socket S) m) (v w : S.V) :
    m.count v = m.count w := by
  have h1 {x : S.V} {i : Port} (y j) (e : socket S y j = socket S x i) :
      y = x ∧ j = i :=
    Prod.mk.inj (congrArg Prod.fst e)
  exact (S.panel.preconn v w).const (m.count ·)
    (fun d => hm.count_eq h1 h1 (socket_match S d))

theorem canonical (r : Fin b) {m : Multiset S.V} (hne : m ≠ 0)
    (hm : Bal (socket S) m) (hr : (m.map S.terminal).count (some r) ≤ 1) :
    m = Multiset.tab id := by
  classical
  obtain ⟨w,hw⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨v,hv,_⟩ := S.panel.each r
  have hup : m.count v ≤ 1 := by
    rw [Multiset.count_map] at hr
    have h := le_trans (Multiset.count_le_card v _) hr
    simpa [Multiset.count_filter, hv] using h
  rw [Multiset.ext]
  intro u
  have : m.count u = 1 := le_antisymm
    (le_trans (uniform S hm u v).le hup)
    (le_trans (Multiset.count_pos.mpr hw) (uniform S hm w u).le)
  rw [this, Multiset.count_tab]
  simp

abbrev R := (v : S.V) × (S.rule v).state

def sock (r : R S) (i : Port) :=
  Socket.pair (socket S r.1 i) ((S.rule r.1).msg r.2 i)

variable {V : Type}

theorem canonical_of [Finite V] (hne : Nonempty V) (r : Fin b)
    {G : Map V} {f : V → R S}
    (hm : G.Match (onPorts (sock S) f))
    (hr : ((Multiset.tab f).map (fun r => S.terminal r.1)).count (some r) ≤ 1) :
    (Multiset.tab f).map Sigma.fst = Multiset.tab id := by
  rw [Multiset.map_tab]
  apply canonical S r
  · rw [Ne, ← Multiset.card_eq_zero, Multiset.card_tab]
    exact Nat.card_pos.ne'
  · exact bal_tab.mpr ⟨G, fun d => (Socket.pair_swap.mp (hm d)).1⟩
  · simpa using hr

variable (hb : 0 < b) {n u : ℕ} (hs : S.Small n u)

def kit : Kit b Unit where
  R := R S
  terminal r := S.terminal r.1
  bit r := S.bit r.1 r.2
  K := Dart S.V × ℕ
  sock := sock S
  pos := hb
  sound := by
    intro V _ hne G f hm hr
    have h := canonical_of S hne ⟨0,hb⟩ hm hr
    rw [Multiset.map_tab] at h
    have pm : G.Match (onPorts (socket S) fun v => (f v).1) :=
      fun d => (Socket.pair_swap.mp (hm d)).1
    obtain ⟨hi,hp⟩ := (socket_match S).transfer pm h.symm (terminal := S.terminal)
      (socket_inj S) S.panel
    refine ⟨fun _ _ e => hi ?_,hp⟩
    exact congrArg (fun p : Socket (Dart S.V × ℕ) => (p.1.1,p.2.1)) e
  charge _ := 0
  heat _ := 0
  wt r := (S.rule r.1).wt r.2
  cheap r := (hs.small r.1).wt r.2

abbrev Assignment := (v : S.V) → (S.rule v).state

abbrev tile (a : Assignment S) (v : S.V) : R S := ⟨v,a v⟩

def Good (x : Fin b → Bool) (a : Assignment S) : Prop :=
  S.G.Match (LocalRule.messages S.rule a) ∧
    ∀ v i, S.terminal v = some i → S.bit v (a v) = x i

def gate : CostGate Unit := ⟨fun _ => 1, fun _ => 0, ()⟩

end Init

/-! ## Accounting across bundles -/

variable {I : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}

def volume {L : ∀ i, Knit (b i) D} (q : ℕ) (c : ∀ i, (L i).Cfg (x i)) : ℕ :=
  ∑ i, (L i).mass q (c i).rows

def bill {L : ∀ i, Knit (b i) D} (c : ∀ i, (L i).Cfg (x i)) : D → ℤ :=
  ∑ i, (L i).cost (c i).rows

/-- Resource accounting invariant on a bundle. The condition `P`
can impose a lower bound on the exponent. -/
def Budgeted (U : ∀ i, Kit (b i) D) (G : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ)
    (q N : ℕ) (P : ℤ → Prop) : Prop :=
  ∀ c : ∀ i, (U i).Cfg (x i), G.Accept j (bill c) →
    volume q c ≤ N ∧ P (G.exponent j (bill c))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_GrammarExpand
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The catalog for a compression round

Let the width parameter be `w`, and write `W = 2*w` for the patch width.

* Parts touching a terminal or having any positive temperature are left
  geometrically alone. They cool by one degree, with zero exponent increment.
* All others use the patch expansion. Deposit heat on the alternatives
  near either extreme of the exponent window. The logarithmic state
  count at temperature `h` stays within a bound linear in `(h+1)*w`.
* Introduce four new charges: volume before replacement, negative previous
  exponent coordinate, scaled low count, and new exponent. On accepted inputs
  of bounded volume the new gate then implements exactly the `Clip` filter.
* The volume accounting ensures shrinkage, to be applied when the high and
  low tails are sparse.

Here we set this up and check all the local bounds. Global (bundle) estimates
are handled separately.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open CutDeck

/-! ## Gate extension -/

variable {D : Type}

/-- Limits and slopes bounded; exponent coordinate always clips positive exponents. -/
structure GateOK (G : CostGate D) (S : ℕ) : Prop where
  slope (d : D) : |G.slope d| ≤ 1
  limit (d : D) : |G.limit d| ≤ S
  top : G.slope G.τ = 1
  zero : G.limit G.τ = 0

namespace Params

variable (p : Params)

def gate (w N : ℕ) (G : CostGate D) : CostGate (Extended D) where
  slope := four G.slope 0 (-1) 0 1
  limit := four G.limit N (p.L * patchBits w * N) N 0
  τ := .inr .exponent

def tariff (w : ℕ) (G : CostGate D) (old : D → ℤ) (m : ℕ) (e : ℤ) :=
  four old m (-old G.τ) (p.B * p.low w e) (old G.τ + e)

/-! ## Single-window bounds -/

variable {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

/-- Estimate on the volume coming from one part. -/
def allowance (d : U.Desc) (w : ℕ) (e : ℤ) : ℕ :=
  d.mass p.q + 4*p.a*p.K*d.terms + p.rate*d.k +
    p.damage * (p.low w e + p.high w e)

structure AltBounds (w : ℕ) {d : U.Desc} (a : Alt d) : Prop where
  lower : -(p.L:ℤ) * patchBits w ≤ a.e
  upper : a.e ≤ ((p.H:ℤ)+p.M) * patchBits w
  size : a.size ≤ 12 * d.size
  heat (v : a.W.V) : a.heat v ≤ p.K
  small (v : a.W.V) : (a.rule v).Small (p.bits w)
  states (v : a.W.V) :
    Nat.card (a.rule v).state ≤ 2^(1000 * (a.heat v + 1) * patchBits w)
  shrink : 4*p.a * a.mass p.q ≤ p.allowance d w a.e

/-! ## Catalog assembly -/

/-- Conditions relating an old deck, its catalog, and the gate. -/
structure Correct (w Z n : ℕ) (G : CostGate D) (A : U.Catalog (Extended D)) : Prop where
  ready : Ready U w Z n
  count (d : U.Desc) : A.count d ≤ 2^(2 * patchBits w)
  alt (d : U.Desc) (i : A.J d) : p.AltBounds w (A.alt d i)
  exact_expansion (d : U.Desc) (y : Fin d.k → Socket ℕ) :
    (d.value y : ℝ) = ∑ i : A.J d, (2:ℝ) ^ (A.alt d i).e * (A.alt d i).value y
  charge (d : U.Desc) (i : A.J d) :
    A.charge d i = p.tariff w G d.cost (d.mass p.q) (A.alt d i).e

/-! ## Updating local invariants -/

/-! ## Joint use of local bounds -/

end Params

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_GrammarStep
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A round on a bundle

All slabs use the same public gate and parameters. We analyze the catalog
outputs jointly; the volume filter in the new gate ensures we come from
old accepted structural configurations within the volume bound. In going
forward we can restrict to those inputs because any nonzero contribution
comes from a lift, on which the old volume bound is assumed. Even at
zero input weight (e.g. empty numerical lift), the clipped evaluation
holds for the whole fiber.

This file is also where we pay for unions over all data and configurations.
Finally we give the schedule for iterating, verify all asymptotic
inequalities, and assemble the compressor.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

namespace Step

open Classical CutDeck

variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D))
    {x : ∀ i, Fin (b i) → Bool}

/-- The fiber of new configurations over an old tuple. -/
abbrev Fiber (c : ∀ i, (L i).Cfg (x i)) :=
  (i : I) → {u // (A i).back u = c i}

variable {c : ∀ i, (L i).Cfg (x i)}
  (P : ∀ i, (L i).Exhibit (c i))

/-- Parts across all slabs. -/
abbrev Parts := (i : I) × (P i).I

abbrev desc (s : Parts P) := (P s.1).d s.2

abbrev J (s : Parts P) := (A s.1).J (desc P s)

abbrev Choices := ∀ s, J A P s

abbrev alt (s : Parts P) (t : J A P s) := (A s.1).alt _ t

def equiv : Choices A P ≃ Fiber A c :=
  (Equiv.piCurry (fun i s => J A P ⟨i,s⟩)).trans
    (Equiv.piCongrRight fun i => (A i).equiv (P i))

/-- The new tuple from choices. -/
abbrev nextTuple (z : Choices A P) (i : I) :=
  (A i).expand (P i) (fun s => z ⟨i,s⟩)

abbrev Data (w : ℕ) := ∀ i, (P i).Data (p.bits w)

end Step

/-! ## The round schedule -/

namespace Params

variable (p : Params)

/-- Area allowance per slab, after `r` rounds. -/
def area (m : ℕ) (s : Scale) (r : ℕ) := 12^r * s.B m

def width (t : ℕ) (s : Scale) (r : ℕ) := 4096^r * s.B (t+1)

def cap (t : ℕ) (s : Scale) (r : ℕ) := (p.K+2)^r * s.B (t+50)

def terminals (z : ℕ) (s : Scale) := s.N * s.B z

def quota (z : ℕ) (s : Scale) (r : ℕ) :=
  p.a^(s.T-r) * (terminals z s * s.B 1)

/-- All fixed-scale conditions we will need, on top of the graphical inputs
and patch and separator rules. The shrink factor will be `2^(m+1)`.
Depth, buffer (lower bound on charge cap), overhead of certificates
are checked at worst parameter settings. -/
structure Plan (m z t : ℕ) (s : Scale) (e : ℕ) : Prop where
  shrink : p.a = 2^(m+1)
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^(s.B t) ≤ 2^(s.B (t+1))
  basic : 12*p.K ≤ s.B (t+1)
  buffer : p.buffer (width t s s.T) ≤ s.B (t+50)
  depth : p.depth (width t s s.T) (p.quota z s 0) ≤ s.D
  labels :
    overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B (t+1))
  patch (w : ℕ) : s.B (t+1) ≤ w → p.CanPatch w
  dimensions : dim s.T ≤ s.B 1
  final_width : (p.K+1) * width t s s.T + 3 ≤ s.B (t+100)
  final_cap : p.cap t s s.T ≤ 2^(s.B 1)

variable (m z t : ℕ) (s : Scale)

/-! ## Iteration

All schedules depend only on parameters and round. We iterate simultaneously
over a library of slabs, but require the inequalities for *any* bundle from
that library.
-/

variable {X : Type} {b : X → ℕ}
  (S : ∀ x, Slab (b x))

structure Stage (r : ℕ) where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  G : CostGate D
  ok : GateOK G s.D
  U : ∀ x, Kit (b x) D
  well (x : X) : Well (U x) p.K (width t s r) (p.cap t s r) (area m s r)
  invariant {I : Type} [Fintype I] (a : I → X)
      (ha : ∑ i, b (a i) ≤ terminals z s)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (p.quota z s r)) ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => U (a i)) G x j) ∧
    Budgeted (fun i => U (a i)) G x j p.q (p.quota z s r)
      (if r = 0 then fun _ => True else fun v => -(s.D:ℤ) ≤ v)

attribute [instance] Stage.finite

/-! ## Comparing costs at large scales -/

open Filter

abbrev large : Filter Scale := comap Scale.T atTop

/-- Large-scale cost bound, exponentially many in a power of T. -/
def Cost (d : ℕ) (x : Scale → ℕ) : Prop :=
  ∀ᶠ s in large, x s ≤ 2^(s.T^d)

end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_HostNetwork
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

theorem xorBit_bit (j : Fin b) (i : Pos b) (t : ℕ) :
    (xorBit j i).val.testBit t = (i.val.testBit t ^^ decide (j.val = t)) := by
  simp [xorBit, partner, Nat.testBit_two_pow]

variable {σ : Type} {w k : ℕ} {S : Signals σ}

def partnerIndex (s : Scale) (h : ℕ) (j : Fin (s.L+h)) (i : Pos h) : Dir s × Pos h :=
  if hj : j.val < h then (none, xorBit ⟨_, hj⟩ i)
  else (some ⟨j.val-h, by omega⟩, i)

/-! ## Networks -/

structure Net (b : ℕ) (α : Type) where
  depth : ℕ
  dir : Fin depth → Fin b
  upd : Fin depth → Pos b → α → α → α
  run : Block b α → Fin (depth+1) → Block b α
  zero (x) : run x 0 = x
  succ (x) (t : Fin depth) (i : Pos b) :
    run x t.succ i = upd t i (run x t.castSucc i) (run x t.castSucc (xorBit (dir t) i))

namespace Net

def output (N : Net b α) (x : Block b α) : Block b α :=
  N.run x (Fin.last _)

variable (N : Net (s.L+h) α)

abbrev Trace := Fin (N.depth+1) → Block h α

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

def last (v : N.Trace) : Block h α := v (Fin.last _)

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

@[no_expose] def sorter (b : ℕ) (α : Type) [LinearOrder α] : Net b α where
  depth := (layers b).length
  dir t := ((layers b).get t).j
  upd t i x y := if ((layers b).get t).minSel i then min x y else max x y
  run := logbook
  zero := logbook_first
  succ x t i := congrFun (logbook_succ x t) i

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

theorem owe_xor_iff (i : Pos b) (t : Fin b) {j : ℕ} (hj : j ≤ t.val) :
    Owe (xorBit t i) j ↔ Owe i j := by
  unfold Owe
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [xorBit_bit, (ha.trans_le hj).ne']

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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_HostCargo
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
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

namespace Cargo

theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := sorter_depth ..
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le

end Cargo
end

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_HostVerify
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

variable {s}

abbrev States (s : Scale) := s.pid → State s

/-! ## Complexity of the local check -/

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

/-! ## Global cable compatibility -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_HostSimulate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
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

set_option maxRecDepth 4000000 in
def box (c : A.Coord) : Box s :=
  (A.threshold c,
   S.data.coord.patch (S.data.coord.intoFin
    (S.data.coord_fast.len_le.trans (by 
                                          exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))) c)

section

variable {σ : Type} {D : Signals σ} {q : σ → A.Coord → ℤ}
  (r : S.data.coord.Emissions (arityGate s) D (arity s) q (Fin (arity s)))

set_option maxRecDepth 4000000 in
def notes (a : σ) : Notes s :=
  fun j => (S.box (r.dst j a), ⟨r.amount j a, (r.small j a).trans
    (Nat.pow_le_pow_right (by decide) (by 
                                            exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))⟩)

end

/-! ## Legal payloads -/

/-! ## Complexity -/

/-! ## Input and packet correspondence -/

end Sim

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PhaseALoom
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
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

def Weavable (m : Multiset L.R) : Prop :=
  ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
    Multiset.tab f = m ∧ L.Woven G f

def Inputs (x : s.Input) (m : Multiset L.R) : Prop :=
  ((m.filter fun r => L.mark r).map L.label) = Multiset.tab fun p => (p, x p)

structure Checks (x : s.Input) (m : Multiset L.R) : Prop where
  inputs : L.Inputs x m
  charges : ∀ d, (m.map L.charge).sum d ≤ 0
  size : m.card ≤ s.loomCap
  lo : -(s.D : ℤ) ≤ (m.map L.exp).sum
  hi : (m.map L.exp).sum ≤ 0

structure Valid (x : s.Input) (m : Multiset L.R) : Prop extends L.Checks x m where
  weavable : L.Weavable m

/-! ## The corresponding soup

This soup is parameterized by the specific separator scheme and
the encoding of vertex labels as bounded names. -/

/-! ## Charges -/

/-! ## Sparsity -/

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PhaseABus
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Kit on a hypercube as a loom

Take a single compiled slab (a kit) for the local tensors of a host.
Unpack configurations of this kit placed at each processor. The goal
is one single loom for this large assembly.

* Vertex records are kit records stamped with a header (processor, input
  bit at that processor, pin).
* Besides carrying kit charges/exponents (with affine corrections), they
  mark inputs. We input the pid and bit via the root (terminal 0).
* The map weaves each kit, also matching across cables at terminals.
  In particular **cable data never needs to be named all at once**
  anywhere in this loom description.
* A configuration should describe a full "deal": a joint call (pin and
  wiring) and a kit configuration at each processor, satisfying the
  global cost gate.

This file implements the loom and bookkeeping on deals; correctness of
weaving is established separately.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

structure Bus (s : Scale) where
  D : Type
  [finite : Finite D]
  kit : Kit s.arity D
  gate : CostGate D

namespace Bus

attribute [instance] finite

variable {s : Scale} (B : Bus s)

/-! ## Loom definition -/

abbrev Record := s.Header × B.kit.R

def root : Fin s.arity := ⟨0,B.kit.pos⟩

def marked (t : B.kit.R) : Bool :=
  decide (B.kit.terminal t = some B.root)

theorem marked_iff (t : B.kit.R) : B.marked t = true ↔ B.kit.terminal t = some B.root :=
  decide_eq_true_iff

def bonus {α : Type} [Zero α] (f : s.Pin → α) (r : B.Record) : α :=
  if B.marked r.2 ∧ r.1.1 = s.origin then f r.1.2.2 else 0

def offset (i : s.Pin) (d : B.D) :=
  B.gate.slope d * s.shift i - B.gate.limit d

def Preamble (r : B.Record) : Prop :=
  ∀ a, B.kit.terminal r.2 = some (s.early a) → B.kit.bit r.2 = s.headerBit r.1 a

def Slot (d : Dart B.kit.R) (i : Fin s.L) (j : Fin s.n) : Prop :=
  B.kit.terminal d.1 = some (s.cable i j) ∧ d.2 = 0

def Fits (d d' : Dart B.kit.R) : Prop :=
  B.kit.sock d'.1 d'.2 = (B.kit.sock d.1 d.2).swap

def Internal (d d' : Dart B.kit.R) : Prop :=
  (¬∃ i j, B.Slot d i j) ∧ B.Fits d d'

def Bridge (d d' : Dart B.kit.R) (i : Fin s.L) : Prop :=
  (∃ j, B.Slot d i j ∧ B.Slot d' i j.rev) ∧
    B.kit.bit d.1 = B.kit.bit d'.1 ∧ B.Fits d d

abbrev forget (d : Dart B.Record) : Dart B.kit.R := (d.1.2, d.2)

def Linked (d d' : Dart B.Record) : Prop :=
  (B.Internal (B.forget d) (B.forget d') ∧ d'.1.1 = d.1.1) ∨
    ∃ i, B.Bridge (B.forget d) (B.forget d') i ∧
      d'.1.1.1 = s.neighbor d.1.1.1 i ∧
      d'.1.1.2.2 = d.1.1.2.2

abbrev loom : Loom s where
  R := B.Record
  test e := B.Preamble e.self ∧ ∀ u, B.Linked (e.self,u) (e.nbr u)
  mark r := B.marked r.2
  label r := (r.1.1, r.1.2.1)
  D := B.D
  charge r := B.kit.charge r.2 + B.bonus B.offset r
  exp r := B.bonus s.shift r + B.kit.charge r.2 B.gate.τ
  weight r := B.kit.wt r.2
  weight_bound _ := B.kit.cheap _

/-! ## Deals -/

abbrev Deal (x : s.Input) :=
  Σ c : s.Call, ∀ p, B.kit.Cfg (s.query x c p)

variable {x : s.Input}

def records (t : B.Deal x) : Multiset B.Record :=
  ∑ p, (t.2 p).rows.map (Prod.mk (s.header x t.1 p))

def cost (t : B.Deal x) :=
  ∑ p, B.kit.cost (t.2 p).rows

def Accepted (t : B.Deal x) : Prop :=
  B.gate.Accept (s.shift t.1.1) (B.cost t)

def exponent (t : B.Deal x) :=
  B.gate.exponent (s.shift t.1.1) (B.cost t)

def Bounded : Prop :=
  ∀ x (t : B.Deal x), B.Accepted t →
    (∑ p, (t.2 p).rows.card) ≤ s.loomCap ∧
    -(s.D : ℤ) ≤ B.exponent t ∧ B.exponent t ≤ 0

/-! ## Correctness condition

If deals always weave uniquely and conversely can be extracted from any
configuration, we get both regularity and correctness of evaluation. -/

structure Correct : Prop where
  neat (x : s.Input) (t : B.Deal x) :
    ∃ (V : Type) (_ : Finite V) (f : V → B.Record) (G : Map V),
      Multiset.tab f = B.records t ∧ B.loom.Neat G f
  extract (x : s.Input) (m : Multiset B.Record) :
    B.loom.Valid x m → ∃ t : B.Deal x, B.records t = m

end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PhaseALoomHost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local descriptions after wiring the kits

Small kits give fast looms (no knowledge of the internal construction
of the kits needed). We check local operations on bits:

* Any function of O(1) tile records can be done by table lookup.
* Headers are longer; the preamble test is a conjunction over positions.
* For linkage across a cable we also check the correct neighboring pid.
  It's fine to try all *axes*, not all *slots*. The raw slot index doesn't
  actually have to be extracted.
* Arithmetic on clipping parameters only needs modest bit budgets.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Bus

variable {s : Scale}

/-- The required Kit size bounds. -/
structure Small (B : Bus s) : Prop where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^(s.B 200)
  charge (r : B.kit.R) (d : B.D) : |B.kit.charge r d| ≤ 2^(s.B 1)
  slope (d : B.D) : |B.gate.slope d| ≤ 1
  limit (d : B.D) : |B.gate.limit d| ≤ s.D

variable {B : Bus s}

open Codec

set_option exponentiation.threshold 6000

abbrev recordCodec (B : Bus s) : Codec B.Record :=
  s.headerCodec.prod (tiny _)

end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PhaseAWeave
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.Refines.weight_map _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.cost_map _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.exposes_map _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.mass_map _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.roots_map _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.rows_cfg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correctness of weaving

From the local environment checks and the aggregate marking constraint
we recover a bundle of configurations, one per processor, consistent
with the input and with reverse matching across cables. Conversely,
every such bundle can be woven in this way; thanks to socket injectivity,
the weaving is unique and regular, with genus bound given by the cables.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Bus

variable {s : Scale} {B : Bus s}

theorem linked {V : Type} {G : Map V} {f : V → B.Record}
    (h : B.loom.Woven G f) (d : Dart V) :
    B.Linked (onDart f d) (onDart f (G.flip d)) :=
  (h d.1).2 d.2

theorem Linked.slot {d d' : Dart B.Record}
    (h : B.Linked d d') {i j} (hd : B.Slot (B.forget d) i j) :
    d'.1.1.1 = s.neighbor d.1.1.1 i ∧
    B.Slot (B.forget d') i j.rev ∧
    d'.1.1.2.2 = d.1.1.2.2 ∧ B.kit.bit d.1.2 = B.kit.bit d'.1.2 := by
  rcases h with h | ⟨i', ⟨⟨j', h₁,h₂⟩,hbit,_⟩,hpid,hpin⟩
  · exact (h.1.1 ⟨i,j,hd⟩).elim
  · have : (i,j) = (i',j') :=
      s.cableTerm_injective s.headerLen (Option.some.inj (hd.1.symm.trans h₁.1))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj this
    exact ⟨hpid,h₂,hpin,hbit⟩

/-! ## Extraction -/

structure Snapshot (B : Bus s) (x : s.Input) where
  V : Type
  [finite : Finite V]
  G : Map V
  f : V → B.Record
  woven : B.loom.Woven G f
  inputs : B.loom.Inputs x (Multiset.tab f)

namespace Snapshot

attribute [instance] finite

variable {x : s.Input} (S : Snapshot B x) (p : s.pid)

abbrev Local := {v : S.V // (S.f v).1.1 = p}
abbrev head (v : S.Local p) := (S.f v).1
abbrev tile (v : S.Local p) := (S.f v).2
def inner : Map (S.Local p) := S.G.induce _
abbrev terminal (v : S.Local p) := B.kit.terminal (S.tile p v)

theorem inner_flip (d : Dart (S.Local p)) :
    let d' := (S.inner p).flip d
    S.head p d'.1 = S.head p d.1 ∧ B.Fits (onDart (S.tile p) d) (onDart (S.tile p) d') := by
  dsimp only
  let a : Dart S.V := (d.1, d.2)
  have h : B.Linked (S.f d.1, d.2) (S.f (S.G.flip a).1, (S.G.flip a).2) := linked S.woven a
  unfold inner
  rcases h with ⟨hfit,hh⟩ | ⟨i,hbridge,hpid,_⟩
  · have hp : (S.f (S.G.flip a).1).1.1 = p := (congrArg Prod.fst hh).trans d.1.property
    rw [S.G.induce_flip_of_pos _ d hp]
    exact ⟨hh,hfit.2⟩
  · have hp : (S.f (S.G.flip a).1).1.1 ≠ p := by
      rw [show _ = s.neighbor ((S.f d.1).1.1) i from hpid, d.1.property]
      intro h
      simpa [Scale.neighbor] using congrFun h i
    rw [S.G.induce_flip_of_neg _ d hp]
    exact ⟨rfl,hbridge.2.2⟩

theorem inner_match :
    (S.inner p).Match (onPorts B.kit.sock (S.tile p)) :=
  fun d => (S.inner_flip p d).2

abbrev Rooted (v : S.Local p) := S.terminal p v = some B.root

theorem rooted :
    ∃ v : S.Local p, S.Rooted p v ∧ (S.head p v).2.1 = x p ∧
      ∀ w, S.Rooted p w → w = v := by
  let R := {v : S.V // B.marked (S.f v).2}
  have he :
      Multiset.tab (fun v : R => ((S.f v).1.1, (S.f v).1.2.1)) =
        Multiset.tab (fun q => (q, x q)) := by
    have := S.inputs
    rw [Loom.Inputs, Multiset.filter_tab, Multiset.map_tab] at this
    exact this
  obtain ⟨e,he⟩ := Multiset.tab_eq_iff.mp he
  let u := e.symm p
  have hu : e u = p := e.apply_symm_apply p
  have hu' := he u
  rw [hu] at hu'
  refine ⟨⟨u, congrArg Prod.fst hu'⟩, (B.marked_iff _).mp u.property, congrArg Prod.snd hu', ?_⟩
  intro w hw
  let v : R := ⟨w,(B.marked_iff _).mpr hw⟩
  have hv : e v = p := (congrArg Prod.fst (he v)).symm.trans w.property
  exact Subtype.ext (congrArg (fun w : R => w.val) (e.injective (hv.trans hu.symm)))

theorem roots : B.kit.roots (Multiset.tab (S.tile p)) = 1 := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v,hv,_,h⟩ := S.rooted p
  exact ⟨⟨fun a b => Subtype.ext ((h _ a.2).trans (h _ b.2).symm)⟩, ⟨⟨v,hv⟩⟩⟩

theorem panel : (S.inner p).Panel (S.terminal p) := by
  obtain ⟨v,_⟩ := S.rooted p
  exact (B.kit.toKnit.sound ⟨v⟩ _ _ (S.inner_match p) (S.roots p).le).2

def pin := (S.head p ((S.panel p).root B.root)).2.2

theorem head_eq (v : S.Local p) : S.head p v = (p, x p, S.pin p) := by
  have hc (w : S.Local p) : S.head p v = S.head p w :=
    ((S.panel p).preconn v w).const _ (fun d => (S.inner_flip p d).1.symm)
  obtain ⟨w,_,hb,_⟩ := S.rooted p
  exact Prod.ext v.property (Prod.ext
    (show (S.head p v).2.1 = x p from hc w ▸ hb)
    (congrArg (fun h => h.2.2) (hc _)))

def line : s.Cables :=
  fun i j => B.kit.bit (S.tile p ((S.panel p).root (s.cable i j)))

theorem pair (i : Fin s.L) (j : Fin s.n) :
    S.line p i j = S.line (s.neighbor p i) i j.rev ∧ S.pin (s.neighbor p i) = S.pin p := by
  let v := (S.panel p).root (s.cable i j)
  let a : Dart S.V := (v, 0)
  obtain ⟨hq,hs,hpin,hbit⟩ :=
    (linked S.woven a).slot ⟨(S.panel p).terminal_root (s.cable i j), rfl⟩
  change (S.f (S.G.flip a).1).1.1 = s.neighbor (S.f v).1.1 i at hq
  rw [v.property] at hq
  let w : S.Local (s.neighbor p i) := ⟨_,hq⟩
  have hw : w = (S.panel _).root (s.cable i j.rev) := (S.panel _).eq_root hs.1
  constructor
  · unfold line
    rw [← hw]
    exact hbit
  · change (S.head _ w).2.2 = (S.head _ v).2.2 at hpin
    rw [S.head_eq, S.head_eq] at hpin
    exact hpin

def call : s.Call :=
  ⟨S.pin s.origin, S.line, fun p i j => (S.pair p i j).1⟩

theorem head_call (v : S.Local p) : S.head p v = s.header x S.call p := by
  have e := s.neighbor_const S.pin (fun p i => (S.pair p i ⟨0,s.n_pos⟩).2) p s.origin
  rw [S.head_eq, e]
  rfl

theorem valid : B.kit.Valid (s.query x S.call p) (Multiset.tab (S.tile p)) := by
  refine ⟨bal_tab.mpr ⟨_,S.inner_match p⟩, S.roots p, Knit.exposes_tab.mpr ?_⟩
  intro v t hv
  unfold Scale.query
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  · rw [s.ask_early, Scale.invoke, ← S.head_call p v]
    exact (S.woven v).1 a hv
  · rw [s.ask_cable, (S.panel p).eq_root hv]
    rfl

def deal : B.Deal x := ⟨S.call, fun p => ⟨_, S.valid p⟩⟩

end Snapshot

/-! ## Building -/

variable {x : s.Input}

structure Run (t : B.Deal x) where
  V : s.pid → Type
  [finite (p : s.pid) : Finite (V p)]
  tile (p : s.pid) : V p → B.kit.R
  G (p : s.pid) : Map (V p)
  fits (p : s.pid) : (G p).Match (onPorts B.kit.sock (tile p))
  tab (p : s.pid) : Multiset.tab (tile p) = (t.2 p).rows

namespace Run

attribute [instance] finite

open Map

variable {t : B.Deal x} (r : Run t) (p : s.pid)

def f (v : Sigma r.V) : B.Record :=
  (s.header x t.1 v.1, r.tile v.1 v.2)

theorem panel : (r.G p).Panel (B.kit.terminal ∘ r.tile p) :=
  ((t.2 p).valid.sound (r.tab p) (r.fits p)).2

abbrev map : Map (Sigma r.V) := s.joinCables r.panel

abbrev plug (d : Dart (r.V p)) := onDart r.f (embedDart p d)

abbrev stub := s.cableStub r.panel p

end Run

end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Robust_BlockSpec
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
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


