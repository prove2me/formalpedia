-- Prove2me | Definitions.hex_20.hex_18.Def_OAIQ843VT031
-- name    : OAIQ843VT031
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T00:12:11.516161+00:00
-- url     : https://prove2.me/theorems/201881f8-fc68-5258-849b-c4ee7a9da7dc
-- title:
--   Definitions bundle OAIQ843VT031 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.truncated_height_inequality`, `OAI.NumberTheory.Vojta.height_bound_on_open` and `OAI.NumberTheory.Vojta.strong_bombieri_lang`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 743 declarations of OpenAI's Lean: 244 definitions, 17 inductive types or structures, 30 instances and 452 theorems. The definitions and types are `AlgebraicGeometry.Scheme.ODer`, `AlgebraicGeometry.Scheme.RelDerivation`, `AlgebraicGeometry.Scheme.RelDerivation.Universal`, `AlgebraicGeometry.Scheme.RelDerivation.post`, `AlgebraicGeometry.Scheme.dApp`, `AlgebraicGeometry.Scheme.modEquivalence`, `AlgebraicGeometry.Scheme.modFunctor`, `AlgebraicGeometry.Scheme.modSec`, `AlgebraicGeometry.Scheme.modStalk`, `AlgebraicGeometry.Scheme.modUnitIso`, `AlgebraicGeometry.Scheme.relativeDx`, `AlgebraicGeometry.Scheme.ringRealization`, `AlgebraicGeometry.Scheme.toRel`, `OAI.NumberTheory.Transcendence.AbSh.Acyclic`, `OAI.NumberTheory.Transcendence.AbSh.AcyclicFor`, `OAI.NumberTheory.Transcendence.AbSh.AcyclicOn`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.H`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.HOn`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.IsPush`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HLinear`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HOnLinear`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HLinear`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HOnLinear`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.cell`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.constSingle`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.descConstSingle`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.descSingle`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.flatCx`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.onSection`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.single`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.step`, `OAI.NumberTheory.Transcendence.AbSh.Cell`, `OAI.NumberTheory.Transcendence.AbSh.ExactOn`, `OAI.NumberTheory.Transcendence.AbSh.H`, `OAI.NumberTheory.Transcendence.AbSh.HOn`, `OAI.NumberTheory.Transcendence.AbSh.Hom.H`, `OAI.NumberTheory.Transcendence.AbSh.Hom.HOn`, `OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HLinear` and 221 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Geo_Cx_QisoLE`, `Transcendence_Geo_Cx_Semi`, `Transcendence_Geo_Cx_TowerExact`, `Transcendence_Geo_Log_RingForms`, `Transcendence_Geo_QC_Cohom`, `Transcendence_Geo_QC_Devissage`, `Transcendence_Geo_QC_DirectImage`, `Transcendence_Geo_Topos_AbCohom`, `Transcendence_Geo_Topos_AbExactOn`, `Transcendence_Geo_Topos_AbLES`, `Transcendence_Geo_Topos_AbSingle`, `Transcendence_Geo_Topos_AbStep`, `Transcendence_Geo_Topos_Cohomology`, `Transcendence_Geo_Topos_DiagramRG`, `Transcendence_Geo_Topos_Fiber`, `Transcendence_Geo_Topos_FromSections`, `Transcendence_Geo_Topos_GodAug`, `Transcendence_Geo_Topos_GodColumns`, `Transcendence_Geo_Topos_GodData`, `Transcendence_Geo_Topos_GodExact`, `Transcendence_Geo_Topos_Godement`, `Transcendence_Geo_Topos_Rpush`, `Transcendence_Geo_Topos_RpushExact`, `Transcendence_Geo_Topos_Semi`, `Transcendence_Geo_Topos_SingleColumns`, `Transcendence_Geo_Topos_SkySplit`, `Transcendence_Geo_Topos_Slice`, `Transcendence_Geo_Topos_Subcomplex`, `Transcendence_LogFam_DifferentialSheaf`, `Transcendence_ModSh_Comparison`, `Transcendence_RingSh_DirectImage`, `Transcendence_RingSh_SchemeModules`, `Transcendence_Sheets_Stalks`, `Transcendence_Site_Points`, `Transcendence_TopSite_Coverage`, `Transcendence_TopSite_FunctorComparison`, `Transcendence_ToposInterop_AbelianSheaves`, `Transcendence_ToposInterop_ChartMaps`, `Transcendence_ToposInterop_ExactStalks`.
--
--   **Imports.** It imports the bundles `OAIQ843VT026`, `OAIQ843VT027`, `OAIQ843VT028`, `OAIQ843VT029` and `OAIQ843VT030` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ843VT032`, `OAIQ843VT033` and `OAIQ843VT034`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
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
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Sheaf
import Definitions.hex_f6.hex_e1.Def_OAIQ843VT026
import Definitions.hex_29.hex_e6.Def_OAIQ843VT027
import Definitions.hex_d6.hex_f4.Def_OAIQ843VT028
import Definitions.hex_0b.hex_ac.Def_OAIQ843VT029
import Definitions.hex_2c.hex_a4.Def_OAIQ843VT030

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_TowerExact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.singleMap_f _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_add _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_mat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_vert _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cut.val_pull_incl _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_symm_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShift_cl _root_.OAI.NumberTheory.Transcendence.Cell.HShift_reindex _root_.OAI.NumberTheory.Transcendence.Cell.HShift_smul _root_.OAI.NumberTheory.Transcendence.Cell.HShift_symm_smul _root_.OAI.NumberTheory.Transcendence.Cell.cohEEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_hom_val _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_inv_val _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_hom_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_inv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_id _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.coneδ_smul _root_.OAI.NumberTheory.Transcendence.Cell.eShift_symm_val _root_.OAI.NumberTheory.Transcendence.Cell.eShift_val _root_.OAI.NumberTheory.Transcendence.Cell.ev_apply _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_fst_act _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_snd_act _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.peelHEquivLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullAdd_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.pull_add _root_.OAI.NumberTheory.Transcendence.Cell.pull_comp _root_.OAI.NumberTheory.Transcendence.Cell.pull_id _root_.OAI.NumberTheory.Transcendence.Cell.pull_neg _root_.OAI.NumberTheory.Transcendence.Cell.pull_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.pull_sub _root_.OAI.NumberTheory.Transcendence.Cell.pull_zero _root_.OAI.NumberTheory.Transcendence.Cell.pull_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.reindex_HShift _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.val_add _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_cohEEquiv_symm _root_.OAI.NumberTheory.Transcendence.Cell.val_cohFiberIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_inCone _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_reindex _root_.OAI.NumberTheory.Transcendence.Cell.val_smul _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.val_sum _root_.OAI.NumberTheory.Transcendence.Cell.val_toFiberCell _root_.OAI.NumberTheory.Transcendence.Cell.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.val_zsmul _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_base _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_arrow _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_left _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_right _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_id _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_map _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_obj _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.pack_unpack _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.unpack_pack _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp' _root_.OAI.NumberTheory.Transcendence.ZArrow.act_delta _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exactness and quasi-isomorphisms for product totalizations

* `Tower.exact_of_columns`, `Hom.qiso_tot` -- no boundedness hypotheses.
* `Tower.edge_low` -- if column cohomology vanishes below n, total
  cohomology in degree n maps isomorphically to the kernel of
  `HColumn 0 → HColumn 1`.
* More generally `edge_injective`, `edge_exact` under diagonal
  exactness on column cohomology.
* `qiso_aug_of_column_cohomology` -- exact augmented rows on column cohomology.
* `qiso_aug` -- exact augmented rows, columns uniformly bounded below.

For the first results we use completeness for the decreasing filtration
by columns. For the last we instead clear from high columns to low.
-/

section
noncomputable section

universe u v

namespace OAI.NumberTheory.Transcendence.Cx.Tower

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}}
  {T : Tower X} {U : Tower Y}
  {i j k : ℤ} {p q : ℕ}

/-! ## Clearing low columns -/

variable {x y : T.tot.E i}

lemma InFil.leading_class (hx : InFil p x) (hc : T.tot.Cycle x) :
    (T.d p).H _ ((X p).cl (eval p x)) = 0 := by
  have hy := hx.cycle hc
  rw [Cx.Hom.H_cl _ hy, cl_eq_zero (hy.map _)]
  exact bdry_d_eval hc p

/-! ## Edge and column criteria -/

variable (T)

variable {T}

/-! ## Clearing high columns -/

/-! ## Horizontal augmentations -/

section
variable {Z : Cx} (a : Z ⟶ₖ X 0) (w : (T.d 0).comp a = 0)

lemma qiso_aug {b : ℤ} (hb : ∀ p, (X p).IsGE b)
    (hi : ∀ i, Function.Injective (a.f i))
    (hz : ∀ i, Function.Exact (a.f i) ((T.d 0).f i))
    (he : ∀ p i, Function.Exact ((T.d p).f i) ((T.d (p+1)).f i)) :
    (T.aug a w).Qiso :=
  qiso_aug_finite a w (finiteDiagonal_of_isGE hb) hi hz he

end

/-! ## Horizontal and vertical homotopies -/

variable {f g : T.Hom U}

/-! ## Splittings -/

variable {Z : Cx}

namespace Splitting

variable {a : Z ⟶ₖ X 0} (H : T.Splitting a) (w : (T.d 0).comp a = 0)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma eval_homotopy_s (p : ℕ) (x : T.tot.E i) :
    eval p ((H.homotopy w).s _ x) =
      (X p).reindex (by 
                          exact (by rename_i ec_h0 ec_h1; exact (@id (@Eq Int (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg i (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) p)) (@Decidable.byContradiction (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p))) (Int.instDecidableEq (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p))) fun (a : Not (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub)
    (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)))) ↦ @Or.elim (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p))) (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) False (@Int.lt_or_gt_of_ne (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) a) (fun (h₁ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i
    (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p))
    (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i
    (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) h₁)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int
    (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))
    (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_1 i (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0)
    (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.trans Int (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Int.natCast_add p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int
    (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.add_congr (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_1 i (@Nat.cast Int instNatCastInt p) (@List.nil Int))) (@id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))
    (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk
    (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i
    (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))) fun (h₂ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible
    (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1)))))) h₂)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)
    (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int
    (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.trans Int (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Int.natCast_add p (@OfNat.ofNat Nat
    (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.add_congr (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_1 i (@Nat.cast Int instNatCastInt p) (@List.nil Int))) (@id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_1 i (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int
    (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i
    (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))
    (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))
    (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))))))))) ((H.s p).f _ (eval (p+1) x)) := by
  simp [homotopy, Homotopy.trans, Homotopy.ofEq, rowHomotopy]

include H

lemma qiso_aug : (T.aug a w).Qiso := by
  intro i
  refine Function.bijective_iff_has_inverse.mpr ⟨H.retractTot.H i, ?_, ?_⟩
  · intro z
    simpa [-retractTot_aug] using Cx.Hom.congr_H (H.retractTot_aug w) z
  · intro x
    simpa using DFunLike.congr_fun ((H.homotopy w).H_eq i).symm x

end Splitting
end OAI.NumberTheory.Transcendence.Cx.Tower
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_QisoLE
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.singleMap_f _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_add _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_mat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_vert _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cut.val_pull_incl _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_symm_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShift_cl _root_.OAI.NumberTheory.Transcendence.Cell.HShift_reindex _root_.OAI.NumberTheory.Transcendence.Cell.HShift_smul _root_.OAI.NumberTheory.Transcendence.Cell.HShift_symm_smul _root_.OAI.NumberTheory.Transcendence.Cell.cohEEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_hom_val _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_inv_val _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_hom_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_inv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_id _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.coneδ_smul _root_.OAI.NumberTheory.Transcendence.Cell.eShift_symm_val _root_.OAI.NumberTheory.Transcendence.Cell.eShift_val _root_.OAI.NumberTheory.Transcendence.Cell.ev_apply _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_fst_act _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_snd_act _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.peelHEquivLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullAdd_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.pull_add _root_.OAI.NumberTheory.Transcendence.Cell.pull_comp _root_.OAI.NumberTheory.Transcendence.Cell.pull_id _root_.OAI.NumberTheory.Transcendence.Cell.pull_neg _root_.OAI.NumberTheory.Transcendence.Cell.pull_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.pull_sub _root_.OAI.NumberTheory.Transcendence.Cell.pull_zero _root_.OAI.NumberTheory.Transcendence.Cell.pull_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.reindex_HShift _root_.OAI.NumberTheory.Transcendence.Cell.shift_d _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.val_add _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_cohEEquiv_symm _root_.OAI.NumberTheory.Transcendence.Cell.val_cohFiberIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_inCone _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_reindex _root_.OAI.NumberTheory.Transcendence.Cell.val_smul _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.val_sum _root_.OAI.NumberTheory.Transcendence.Cell.val_toFiberCell _root_.OAI.NumberTheory.Transcendence.Cell.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.val_zsmul _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_base _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_arrow _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_left _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_right _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_id _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_map _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_obj _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.pack_unpack _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.unpack_pack _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp' _root_.OAI.NumberTheory.Transcendence.ZArrow.act_delta _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quasi-isomorphisms through a degree

`f.QisoLE b` means isomorphism on cohomology up to and including b.

Tower comparison lemmas with diagonal hypotheses (using completed
product totalization, no boundedness condition).
-/

section

namespace OAI.NumberTheory.Transcendence.Cx

section

variable {X : Cx} {Y : Cx} {Z : Cx} {b : ℤ}

namespace Hom

/-- Quasi-isomorphism through degree b. -/
def QisoLE (f : X ⟶ₖ Y) (b : ℤ) : Prop :=
  ∀ i ≤ b, Function.Bijective (f.H i)

variable {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}

lemma Qiso.qisoLE (h : f.Qiso) (b : ℤ) : f.QisoLE b := fun i _ => h i

namespace QisoLE

lemma comp (hg : g.QisoLE b) (hf : f.QisoLE b) : (g.comp f).QisoLE b := by
  intro i hi; rw [comp_H]; exact (hg i hi).comp (hf i hi)

end QisoLE

end Hom

lemma fiber.H_zero_iff {i j : ℤ} (h : i+1=j) (f : X ⟶ₖ Y) :
    Subsingleton ((fiber f).H j) ↔ Function.Surjective (f.H i) ∧ Function.Injective (f.H j) :=
  ⟨fun hv => ⟨surj_of_exact_zero ((les f).right h) hv, inj_of_exact_zero ((les f).mid _) hv⟩,
   fun hs => zero_of_exact_surj_inj ((les f).right h) ((les f).left h) ((les f).mid j) hs.1 hs.2⟩

end

namespace Tower.Hom

open CategoryTheory

variable {X : ℕ → Cx} {Y : ℕ → Cx}
variable {T : Tower X} {U : Tower Y}
variable (f : T.Hom U)

lemma π_totFiber :
    f.fiber.π.comp f.totFiber.hom = Cx.fiber.map T.π U.π (π_tot f).symm := by
  ext
  all_goals simp

end Tower.Hom
end OAI.NumberTheory.Transcendence.Cx
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Semi
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.singleMap_f _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_add _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_mat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_vert _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cut.val_pull_incl _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_symm_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShift_cl _root_.OAI.NumberTheory.Transcendence.Cell.HShift_reindex _root_.OAI.NumberTheory.Transcendence.Cell.HShift_smul _root_.OAI.NumberTheory.Transcendence.Cell.HShift_symm_smul _root_.OAI.NumberTheory.Transcendence.Cell.cohEEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_hom_val _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_inv_val _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_hom_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_inv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_id _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.coneδ_smul _root_.OAI.NumberTheory.Transcendence.Cell.eShift_symm_val _root_.OAI.NumberTheory.Transcendence.Cell.eShift_val _root_.OAI.NumberTheory.Transcendence.Cell.ev_apply _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_fst_act _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_snd_act _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.peelHEquivLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullAdd_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.pull_add _root_.OAI.NumberTheory.Transcendence.Cell.pull_comp _root_.OAI.NumberTheory.Transcendence.Cell.pull_id _root_.OAI.NumberTheory.Transcendence.Cell.pull_neg _root_.OAI.NumberTheory.Transcendence.Cell.pull_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.pull_sub _root_.OAI.NumberTheory.Transcendence.Cell.pull_zero _root_.OAI.NumberTheory.Transcendence.Cell.pull_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.reindex_HShift _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.val_add _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_cohEEquiv_symm _root_.OAI.NumberTheory.Transcendence.Cell.val_cohFiberIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_inCone _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_reindex _root_.OAI.NumberTheory.Transcendence.Cell.val_smul _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.val_sum _root_.OAI.NumberTheory.Transcendence.Cell.val_toFiberCell _root_.OAI.NumberTheory.Transcendence.Cell.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.val_zsmul _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_base _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_arrow _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_left _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_right _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_id _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_map _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_obj _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.pack_unpack _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.unpack_pack _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp' _root_.OAI.NumberTheory.Transcendence.ZArrow.act_delta _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semicosimplicial complexes and totalization

`Cx.Semi (X : ℕ → Cx)` consists of the cofaces and relations.
Same data as standard functors from `SemiSimplexCategory`:
* `F.toFunctor`, `Semi.ofFunctor`, inverse on the nose.
* This indexed presentation keeps term types syntactically clean
  (e.g. `simp` on towers of products, fibers, and maps).
* `F.map` on all arrows is characterized by `map_δ`, `map_id`,
  `map_comp` (not definitional, use these lemmas).
* `Semi.Hom` and `Semi.Product` are natural chain maps and natural
  pairings (compatibility only required on faces).
* `F.tot` abbreviates `F.tower.tot`: product total with differential
  alternating sum of cofaces plus signed vertical differential.
  For quasi-isomorphisms and vanishing see TowerExact.
* For products on total complexes see AW.
-/

section
noncomputable section

open CategoryTheory Simplicial

universe u v w u' v' w'

namespace OAI.NumberTheory.Transcendence.Cx

@[ext] structure Semi (X : ℕ → Cx) where
  face {n} (i : Fin (n+2)) : X n ⟶ₖ X (n+1)
  face_face {n} {i j : Fin (n+2)} (h : i ≤ j) :
    (face j.succ).comp (face i) = (face i.castSucc).comp (face j)

namespace Semi

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}} {Z : ℕ → Cx.{w}}
  {X' : ℕ → Cx.{u'}} {Y' : ℕ → Cx.{v'}} {Z' : ℕ → Cx.{w'}}
  {F : Semi X} {G : Semi Y} {J : Semi Z}
  {F' : Semi X'} {G' : Semi Y'} {J' : Semi Z'}
  {m n p : ℕ} {i : ℤ}
  {R S : Type*} [Ring R] [Ring S]

section
variable (F)

def map (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : X m ⟶ₖ X n := Build.eval X F.face α

@[simp] lemma map_id : F.map (𝟙 ⦋n⦌ₛ) = _root_.OAI.NumberTheory.Transcendence.Cx.Hom.id _ := Build.eval_id ..

lemma map_comp (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (β : ⦋n⦌ₛ ⟶ ⦋p⦌ₛ) :
    F.map (α ≫ β) = (F.map β).comp (F.map α) :=
  Build.eval_comp X F.face F.face_face α β

@[simp] lemma map_δ (i : Fin (n+2)) : F.map (δ i) = F.face i :=
  ofFaces_map_δ X F.face F.face_face i

@[implicit_reducible] def toFunctor : SemiSimplexCategory ⥤ Cx where
  obj a := X a.len
  map α := F.map α
  map_id _ := F.map_id
  map_comp α β := F.map_comp α β

@[simp] lemma toFunctor_obj : F.toFunctor.obj ⦋n⦌ₛ = X n := rfl
@[simp] lemma toFunctor_map (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : F.toFunctor.map α = F.map α := rfl

end

section
variable (P : SemiSimplexCategory ⥤ Cx)

@[implicit_reducible] def ofFunctor : Semi (fun n => P.obj ⦋n⦌ₛ) where
  face i := P.map (δ i)
  face_face h := by rw [← comp_eq, ← comp_eq, ← P.map_comp, ← P.map_comp, δ_comp_δ h]

@[simp] lemma ofFunctor_face (i : Fin (n+2)) : (ofFunctor P).face i = P.map (δ i) := rfl

@[simp] lemma ofFunctor_map (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : (ofFunctor P).map α = P.map α := by
  induction α using hom_induction with
  | hid => rw [map_id, P.map_id]; rfl
  | step α i ih => rw [map_comp, ih, map_δ, ofFunctor_face, P.map_comp]; rfl

@[simp] lemma to_ofFunctor : (ofFunctor P).toFunctor = P :=
  CategoryTheory.Functor.ext (fun _ => rfl) (by rintro ⟨⟩ ⟨⟩ _; simp)

end

@[simp] lemma of_toFunctor (F : Semi X) : ofFunctor F.toFunctor = F := by
  ext
  simp

class IsLinear (F : Semi X) (R : Type*) [Ring R] [∀ n, (X n).Scalar R] : Prop where
  linear {n : ℕ} (i : Fin (n+2)) : (F.face i).Linear R

section
variable (F) [∀ n, (X n).Scalar R] [F.IsLinear R]

@[simp] lemma linear_face (i : Fin (n+2)) : (F.face i).Linear R := IsLinear.linear i

@[simp] lemma face_f_smul (a : Fin (n+2)) (r : R) (x : (X n).E i) :
    (F.face a).f _ (r • x) = r • (F.face a).f _ x := linear_face ..

end

attribute [local instance] scalarInt in
lemma linear_int (F : Semi X) : F.IsLinear ℤ where
  linear _ := Hom.linear_int _

/-! ## Tower -/

section
variable {A : Cx} {B : Cx}

@[simp] lemma alt_f (f : Fin n → (A ⟶ₖ B)) (i : ℤ) :
    (alt f).f i = alt (fun k => (f k).f i) :=
  map_alt ({toFun := fun g => g.f i, map_zero' := rfl, map_add' := fun _ _ => rfl} :
    (A ⟶ₖ B) →+ (A.E i →+ B.E i)) f

@[simp] lemma alt_H (f : Fin n → (A ⟶ₖ B)) (i : ℤ) :
    (alt f).H i = alt (fun k => (f k).H i) := by
  simpa only [Hom.HAdd_apply] using map_alt (Hom.HAdd A B i) f

end

lemma face_face_f (F : Semi X) {a b : Fin (n+2)} (h : a ≤ b) (x : (X n).E i) :
    (F.face b.succ).f i ((F.face a).f i x) =
      (F.face a.castSucc).f i ((F.face b).f i x) :=
  Hom.congr_f (F.face_face h) x

/-- Tower with horizontal differential alternating sum of cofaces. -/
@[implicit_reducible] def tower (F : Semi X) : Tower X where
  d _ := alt F.face
  d_d _ := by
    ext i x
    rw [Hom.comp_f, alt_f, AddMonoidHom.comp_apply, alt_apply]
    simp
    apply alt_alt
    exact fun _ _ h => F.face_face_f h x

lemma tower_d (F : Semi X) (n : ℕ) : F.tower.d n = alt F.face := rfl

lemma tower_d_zero (F : Semi X) : F.tower.d 0 = F.face 0 - F.face 1 := by
  simp [tower_d, alt_succ]

instance instIsLinearTowerOfIsLinear [∀ n, (X n).Scalar R] [F.IsLinear R] : F.tower.IsLinear R where
  linear _ := by intro i r x; simp [tower_d, alt_smul]

abbrev tot (F : Semi X) : Cx := F.tower.tot

/-! ## Morphisms -/

structure Hom (F : Semi X) (G : Semi Y) where
  app (n : ℕ) : X n ⟶ₖ Y n
  comm {n : ℕ} (i : Fin (n+2)) : (G.face i).comp (app n) = (app (n+1)).comp (F.face i)

namespace Hom

@[simp] lemma comm_f (f : F.Hom G) (a : Fin (p+2)) (x : (X p).E i) :
    (G.face a).f i ((f.app p).f i x) = (f.app (p+1)).f i ((F.face a).f i x) :=
  Cx.Hom.congr_f (f.comm a) x

@[simp] lemma comm_H (f : F.Hom G) (a : Fin (p+2)) (x : (X p).H i) :
    (G.face a).H i ((f.app p).H i x) = (f.app (p+1)).H i ((F.face a).H i x) := by
  simpa using Cx.Hom.congr_H (f.comm a) x

lemma app_injective : Function.Injective (app : Hom F G → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext]
lemma ext {α β : Hom F G} (h : ∀ a, α.app a = β.app a) : α = β :=
  app_injective (funext h)

def id (F : Semi X) : Hom F F where
  app _ := Cx.Hom.id _
  comm _ := rfl

def comp (β : Hom G J) (α : Hom F G) : Hom F J where
  app p := (β.app p).comp (α.app p)
  comm f := by rw [← Cx.Hom.comp_assoc, β.comm, Cx.Hom.comp_assoc, α.comm, ← Cx.Hom.comp_assoc]

@[simp] lemma id_app (p : ℕ) : (id F).app p = Cx.Hom.id _ := rfl
@[simp] lemma comp_app (β : Hom G J) (α : Hom F G) (p : ℕ) :
    (β.comp α).app p = (β.app p).comp (α.app p) := rfl
@[simp] lemma id_comp (α : Hom F G) : (id G).comp α = α := rfl
@[simp] lemma comp_id (α : Hom F G) : α.comp (id F) = α := rfl

instance instZero : Zero (Hom F G) := ⟨⟨0, by simp⟩⟩
instance instAdd : Add (Hom F G) :=
  ⟨fun α β => ⟨α.app + β.app, fun _ => by ext; simp⟩⟩
instance instNeg : Neg (Hom F G) :=
  ⟨fun α => ⟨-α.app, fun _ => by ext; simp⟩⟩
instance instSub : Sub (Hom F G) :=
  ⟨fun α β => ⟨α.app - β.app, fun _ => by ext; simp⟩⟩
instance instSMulNat : SMul ℕ (Hom F G) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp⟩⟩
instance instSMulInt : SMul ℤ (Hom F G) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp⟩⟩

@[simp] lemma zero_app (p : ℕ) : (0 : Hom F G).app p = 0 := rfl
@[simp] lemma add_app (α β : Hom F G) (p : ℕ) : (α + β).app p = α.app p + β.app p := rfl
@[simp] lemma neg_app (α : Hom F G) (p : ℕ) : (-α).app p = -α.app p := rfl
@[simp] lemma sub_app (α β : Hom F G) (p : ℕ) : (α - β).app p = α.app p - β.app p := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : Hom F G) (p : ℕ) : (n • α).app p = n • α.app p := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : Hom F G) (p : ℕ) : (n • α).app p = n • α.app p := rfl

lemma naturality (f : F.Hom G) (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) :
    (G.map α).comp (f.app m) = (f.app n).comp (F.map α) := by
  induction α using hom_induction with
  | hid => simp
  | step α i ih => rw [map_comp, map_comp, map_δ, map_δ, Cx.Hom.comp_assoc, ih,
                         ← Cx.Hom.comp_assoc, f.comm, Cx.Hom.comp_assoc]

@[simp] lemma naturality_f (f : F.Hom G) (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (x : (X m).E i) :
    (G.map α).f i ((f.app m).f i x) = (f.app n).f i ((F.map α).f i x) :=
  Cx.Hom.congr_f (f.naturality α) x

def toNatX (f : F.Hom G) : NatX F.toFunctor G.toFunctor where
  app a := f.app a.len
  naturality α := f.naturality α

@[simp] lemma toNatX_app (f : F.Hom G) (n : ℕ) : f.toNatX.app ⦋n⦌ₛ = f.app n := rfl

section
variable {P : SemiSimplexCategory ⥤ Cx} {Q : SemiSimplexCategory ⥤ Cx}

def ofNatX (f : NatX P Q) : (ofFunctor P).Hom (ofFunctor Q) where
  app n := f.app ⦋n⦌ₛ
  comm i := f.naturality (δ i)

@[simp] lemma ofNatX_app (f : NatX P Q) (n : ℕ) : (ofNatX f).app n = f.app ⦋n⦌ₛ := rfl

end

def tower (f : F.Hom G) : F.tower.Hom G.tower where
  app := f.app
  comm _ := by ext; simp [tower_d]

@[simp] lemma tower_app (f : F.Hom G) (n : ℕ) : f.tower.app n = f.app n := rfl

@[simp] lemma tower_id : (id F).tower = Tower.Hom.id _ := rfl
@[simp] lemma tower_comp (g : G.Hom J) (f : F.Hom G) :
    (g.comp f).tower = g.tower.comp f.tower := rfl
@[simp] lemma tower_zero : (0 : F.Hom G).tower = 0 := rfl
@[simp] lemma tower_add (f g : F.Hom G) : (f+g).tower = f.tower + g.tower := rfl

abbrev tot (f : F.Hom G) : F.tot ⟶ₖ G.tot := f.tower.tot

@[simp] lemma eval_tot (f : F.Hom G) (p : ℕ) (x : F.tot.E i) :
    Tower.eval p (f.tot.f _ x) = (f.app p).f _ (Tower.eval p x) := rfl

@[simp] lemma tot_id : (id F).tot = Cx.Hom.id _ := rfl
@[simp] lemma tot_comp (g : G.Hom J) (f : F.Hom G) :
    (g.comp f).tot = g.tot.comp f.tot := rfl
@[simp] lemma tot_zero : (0 : F.Hom G).tot = 0 := rfl
@[simp] lemma tot_add (f g : F.Hom G) : (f+g).tot = f.tot + g.tot := rfl

end Hom

/-- Totalization functor on the standard functor category. -/
@[implicit_reducible]
def totalization : (SemiSimplexCategory ⥤ Cx) ⥤ Cx where
  obj P := (ofFunctor P).tot
  map f := (Hom.ofNatX (NatX.ofNatTrans f)).tot
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## Augmentations -/

@[implicit_reducible] def constant (A : Cx) : Semi (fun _ => A) where
  face _ := Cx.Hom.id _
  face_face _ := rfl

variable {A : Cx} {B : Cx}

@[simp] lemma constant_face (a : Fin (n+2)) : (constant A).face a = Cx.Hom.id _ := rfl

@[simp] lemma constant_map (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : (constant A).map α = Cx.Hom.id _ := by
  induction α using hom_induction with
  | hid => simp
  | step α i ih => simp [map_comp, ih]

def IsAug (F : Semi X) (a : A ⟶ₖ X 0) : Prop := (F.face 0).comp a = (F.face 1).comp a

lemma isAug_iff (F : Semi X) (a : A ⟶ₖ X 0) :
    F.IsAug a ↔ (F.tower.d 0).comp a = 0 := by
  rw [IsAug, tower_d_zero, ← sub_eq_zero]; rfl

variable {a : A ⟶ₖ X 0}

lemma IsAug.w (ha : F.IsAug a) : (F.tower.d 0).comp a = 0 := (isAug_iff F a).mp ha

abbrev aug (F : Semi X) (a : A ⟶ₖ X 0) (ha : F.IsAug a) : A ⟶ₖ F.tot := F.tower.aug a ha.w

lemma map_aug (f : F.Hom G) {b : B ⟶ₖ Y 0} (ha : F.IsAug a) (hb : G.IsAug b)
    (g : A ⟶ₖ B) (h : b.comp g = (f.app 0).comp a) :
    (G.aug b hb).comp g = f.tot.comp (F.aug a ha) :=
  Tower.map_aug a ha.w b hb.w f.tower g h

/-- An extra codegeneracy. -/
structure Extra (F : Semi X) (a : A ⟶ₖ X 0) where
  r : X 0 ⟶ₖ A
  s (n : ℕ) : X (n+1) ⟶ₖ X n
  retract : r.comp a = Cx.Hom.id _
  s_zero (n : ℕ) : (s n).comp (F.face 0) = Cx.Hom.id _
  s_one : (s 0).comp (F.face 1) = a.comp r
  s_succ {n : ℕ} (i : Fin (n+2)) : (s (n+1)).comp (F.face i.succ) = (F.face i).comp (s n)

lemma alt_comp {C : Cx} (f : Fin n → (B ⟶ₖ A)) (g : C ⟶ₖ B) :
    (alt f : B ⟶ₖ A).comp g = alt (fun i => (f i).comp g) := by ext; simp

lemma comp_alt {C : Cx} (g : B ⟶ₖ A) (f : Fin n → (C ⟶ₖ B)) :
    g.comp (alt f) = alt (fun i => g.comp (f i)) := by ext; simp

def Extra.splitting (s : F.Extra a) : F.tower.Splitting a where
  r := s.r
  s := s.s
  retract := s.retract
  zero := by rw [tower_d, comp_alt]; simp [alt_succ, s.s_zero]; exact s.s_one
  succ n := by
    rw [tower_d, tower_d, comp_alt, alt_comp, alt_succ, s.s_zero]
    simp [s.s_succ]

lemma Extra.qiso_aug (s : F.Extra a) (ha : F.IsAug a) : (F.aug a ha).Qiso :=
  s.splitting.qiso_aug ha.w

/-! ## Products -/

@[ext] structure Product (F : Semi X) (G : Semi Y) (J : Semi Z) where
  app (n : ℕ) : Pairing (X n) (Y n) (Z n)
  comm {n : ℕ} (i : Fin (n+2)) :
    (app n).Maps (app (n+1)) (F.face i) (G.face i) (J.face i)

namespace Product

lemma naturality (P : Product F G J) (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) :
    (P.app m).Maps (P.app n) (F.map α) (G.map α) (J.map α) := by
  induction α using hom_induction with
  | hid => rw [map_id, map_id, map_id]; intro; intros; rfl
  | step α i ih => rw [map_comp, map_comp, map_comp, map_δ, map_δ, map_δ]
                   exact (P.comm i).comp ih

def toPairingF (P : Product F G J) : PairingF F.toFunctor G.toFunctor J.toFunctor where
  app a := P.app a.len
  naturality α := P.naturality α

@[simp] lemma toPairingF_app (P : Product F G J) (n : ℕ) :
    P.toPairingF.app ⦋n⦌ₛ = P.app n := rfl

section
variable {L : SemiSimplexCategory ⥤ Cx} {M : SemiSimplexCategory ⥤ Cx}
  {N : SemiSimplexCategory ⥤ Cx}

def ofPairingF (P : PairingF L M N) : Product (ofFunctor L) (ofFunctor M) (ofFunctor N) where
  app n := P.app ⦋n⦌ₛ
  comm i := P.naturality (δ i)

@[simp] lemma ofPairingF_app (P : PairingF L M N) (n : ℕ) :
    (ofPairingF P).app n = P.app ⦋n⦌ₛ := rfl

end

end Product
end Semi
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_Semi
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.singleMap_f _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_add _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_mat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_vert _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cut.val_pull_incl _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_symm_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShift_cl _root_.OAI.NumberTheory.Transcendence.Cell.HShift_reindex _root_.OAI.NumberTheory.Transcendence.Cell.HShift_smul _root_.OAI.NumberTheory.Transcendence.Cell.HShift_symm_smul _root_.OAI.NumberTheory.Transcendence.Cell.cohEEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_hom_val _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_inv_val _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_hom_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_inv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_id _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.coneδ_smul _root_.OAI.NumberTheory.Transcendence.Cell.eShift_symm_val _root_.OAI.NumberTheory.Transcendence.Cell.eShift_val _root_.OAI.NumberTheory.Transcendence.Cell.ev_apply _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_fst_act _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_snd_act _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.peelHEquivLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullAdd_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.pull_add _root_.OAI.NumberTheory.Transcendence.Cell.pull_comp _root_.OAI.NumberTheory.Transcendence.Cell.pull_id _root_.OAI.NumberTheory.Transcendence.Cell.pull_neg _root_.OAI.NumberTheory.Transcendence.Cell.pull_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.pull_sub _root_.OAI.NumberTheory.Transcendence.Cell.pull_zero _root_.OAI.NumberTheory.Transcendence.Cell.pull_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.reindex_HShift _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.val_add _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_cohEEquiv_symm _root_.OAI.NumberTheory.Transcendence.Cell.val_cohFiberIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_inCone _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_reindex _root_.OAI.NumberTheory.Transcendence.Cell.val_smul _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.val_sum _root_.OAI.NumberTheory.Transcendence.Cell.val_toFiberCell _root_.OAI.NumberTheory.Transcendence.Cell.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.val_zsmul _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_base _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_arrow _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_left _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_right _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_id _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_map _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_obj _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp' _root_.OAI.NumberTheory.Transcendence.ZArrow.act_delta _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semicosimplicial complexes of sheaves

Indexing convention as `Cx.Semi`. For `F : CxSh.Semi X`:
* `F.tot` for the alternating tower `F.tower`;
* `F.tower.stalk p` definitionally `(F.stalk p).tower`;
* `F.unpack U` bijective from sections to `(F.sec U).tot`.
Arrow and Hom compatibility with all of these.

The tower underlying sections is only propositionally equal, since
alternating sums through `onSection` are only propositionally equal.
Prefer sticking to `F.sec U` rather than crossing back and forth
(kernel checking may be expensive even where defeq).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

structure Semi (X : ℕ → CxSh S) where
  face {n} (i : Fin (n+2)) : (X n).Hom (X (n+1))
  face_face {n} {i j : Fin (n+2)} (h : i ≤ j) :
    (face j.succ).comp (face i) = (face i.castSucc).comp (face j)

namespace Semi

open Cx.Semi (alt)
variable {X : ℕ → CxSh S} (F : Semi X)

@[implicit_reducible]
def stalk (p : S.pt) : Cx.Semi (fun n => (X n).stalk p) where
  face i := (F.face i).app p
  face_face h := congrArg (fun f => f.app p) (F.face_face h)

@[implicit_reducible]
def sec (U : Sh S) : Cx.Semi (fun n => (X n).sectionCx U) where
  face i := (F.face i).onSection U
  face_face h := congrArg (fun f => f.onSection U) (F.face_face h)

def eval (U : Sh S) (p : S.pt) (x : U p) : (F.sec U).Hom (F.stalk p) where
  app n := (X n).sectionEval U p x
  comm _ := rfl

lemma alt_app (p : S.pt) (n : ℕ) :
    (alt F.face).app p = (F.stalk p).tower.d n :=
  Cx.Semi.map_alt (Hom.appAdd p) F.face

@[implicit_reducible]
def tower : Tower X where
  d n := {
    app p := (F.stalk p).tower.d n
    map i := by
      simp only [← F.alt_app]
      exact (alt F.face).map i }
  d_d n := _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ext fun p => (F.stalk p).tower.d_d n

lemma tower_d (n : ℕ) : F.tower.d n = alt F.face :=
  _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ext fun p => (F.alt_app p n).symm

lemma tower_sec (U : Sh S) : F.tower.sec U = (F.sec U).tower := by
  have ext {Y : ℕ → Cx} (G H : Cx.Tower Y) (h : G.d = H.d) : G = H := by
    cases G; cases H; congr
  refine ext _ _ (funext fun n => ?_)
  change (F.tower.d n).onSection U = _
  rw [tower_d]
  exact Cx.Semi.map_alt (Hom.onSectionAdd U) F.face

abbrev tot := F.tower.tot

abbrev proj (p : S.pt) : F.tot.stalk p ⟶ₖ (F.stalk p).tot := F.tower.proj p

def unpack (U : Sh S) : F.tot.sectionCx U ⟶ₖ (F.sec U).tot where
  f i := (F.tower.unpack U).f i
  comm h x := by
    unfold Cx.Semi.tot
    rw [← F.tower_sec U]
    exact (F.tower.unpack U).comm h x

lemma unpack_bijective (U : Sh S) (i : ℤ) : Function.Bijective ((F.unpack U).f i) :=
  F.tower.unpack_bijective U i

def pack (U : Sh S) : (F.sec U).tot ⟶ₖ F.tot.sectionCx U where
  f i := (F.tower.pack U).f i
  comm := by
    unfold Cx.Semi.tot
    rw [← F.tower_sec U]
    exact (F.tower.pack U).comm

section
variable {U : Sh S} {i : ℤ}

@[simp] lemma unpack_pack (s : (F.sec U).tot.E i) :
    (F.unpack U).f i ((F.pack U).f i s) = s :=
  F.tower.unpack_pack s

@[simp] lemma pack_unpack (s : (F.tot.sectionCx U).E i) :
    (F.pack U).f i ((F.unpack U).f i s) = s :=
  F.tower.pack_unpack s

end

class IsLinear (K : Type*) [Ring K] [∀ n, (X n).Scalar K] : Prop where
  linear {n} (i : Fin (n+2)) : (F.face i).Linear K

section
variable [∀ n, (X n).Scalar K] [F.IsLinear K]

lemma linear_face {n} (i : Fin (n+2)) : (F.face i).Linear K :=
  IsLinear.linear i

instance instIsLinearStalk (p : S.pt) : (F.stalk p).IsLinear K where
  linear i := F.linear_face i p

instance instIsLinearSec (U : Sh S) : (F.sec U).IsLinear K where
  linear i := (F.linear_face i).onSection U

instance instIsLinearTower : F.tower.IsLinear K where
  linear n p := (F.stalk p).tower.linear_d n

end

lemma eval_ext {U : Sh S} {i : ℤ} {s t : (F.sec U).tot.E i}
    (h : ∀ p x, (F.eval U p x).tot.f i s = (F.eval U p x).tot.f i t) :
    s = t :=
  Cx.Tower.tot_ext fun n => section_ext fun p x =>
    congrArg (Cx.Tower.eval n) (h p x)

/-! ### Maps -/

section
variable {Y : ℕ → CxSh T} {Z : ℕ → CxSh R}
variable {F} {G : Semi Y} {J : Semi Z}

structure Arrow (F : Semi X) (G : Semi Y) where
  base : Geom T S
  stalk (p : T.pt) : (F.stalk (base p)).Hom (G.stalk p)
  map (n : ℕ) (i : ℤ) :
    (base.pullSheets ((X n).sheets i)).Map ((Y n).sheets i)
      (fun p => ((stalk p).app n).f i)

namespace Arrow

@[implicit_reducible]
def tower (f : Arrow F G) : F.tower.Arrow G.tower where
  base := f.base
  stalk p := (f.stalk p).tower
  map := f.map

@[implicit_reducible]
def app (f : Arrow F G) (n : ℕ) : (X n).Arrow (Y n) where
  base := f.base
  app p := (f.stalk p).app n
  map := f.map n

lemma ext {f g : Arrow F G} (h : ∀ n, f.app n = g.app n) : f = g := by
  rcases f with ⟨b,f,hf⟩
  rcases g with ⟨b',g,hg⟩
  obtain rfl : b = b' := congrArg CxSh.Arrow.base (h 0)
  obtain rfl : f = g := funext fun p => Cx.Semi.Hom.ext fun n =>
    eq_of_heq (CxSh.Arrow.congr_heq_app (h n) p)
  rfl

@[implicit_reducible]
def id (F : Semi X) : Arrow F F where
  base := .id _
  stalk _ := .id _
  map n := (CxSh.Arrow.id (X n)).map

@[implicit_reducible]
def comp (g : Arrow G J) (f : Arrow F G) : Arrow F J where
  base := f.base.comp g.base
  stalk p := (g.stalk p).comp (f.stalk _)
  map n := ((g.app n).comp (f.app n)).map

abbrev tot (f : Arrow F G) : F.tot.Arrow G.tot := f.tower.tot

lemma tot_id : (id F).tot = .id _ := Tower.Arrow.tot_id

lemma tot_comp (g : Arrow G J) (f : Arrow F G) :
    (g.comp f).tot = g.tot.comp f.tot :=
  g.tower.tot_comp f.tower

lemma semilinear_tot [∀ n, (X n).Scalar K] [F.IsLinear K]
    [∀ n, (Y n).Scalar L] [G.IsLinear L] {σ : K →+* L}
    (f : Arrow F G) (h : ∀ n, (f.app n).Semilinear σ) :
    f.tot.Semilinear σ :=
  f.tower.semilinear_tot h

lemma proj_tot (f : Arrow F G) (p : T.pt) :
    (G.proj p).comp (f.tot.app p) = (f.stalk p).tot.comp (F.proj (f.base p)) :=
  f.tower.proj_tot p

variable {U : Sh S} {V : Sh T}

def sec (f : Arrow F G) (k : Sh.Piece f.base U V) :
    (F.sec U).Hom (G.sec V) where
  app n := (f.app n).onSection k
  comm i := Cx.Hom.ext fun _ _ => section_ext fun p _ =>
    Cx.Hom.congr_f ((f.stalk p).comm i) _

lemma unpack_tot (f : Arrow F G) (k : Sh.Piece f.base U V) :
    (G.unpack V).comp (f.tot.onSection k) = (f.sec k).tot.comp (F.unpack U) :=
  Cx.Hom.ext fun i s => G.eval_ext fun p x =>
    Cx.Hom.congr_f (f.proj_tot p)
      ((F.tot.sectionEval U _ (k.app p x)).f i s)

end Arrow
end

section
variable {Y : ℕ → CxSh S} {Z : ℕ → CxSh S}
variable {F} {G : Semi Y} {J : Semi Z}

structure Hom (F : Semi X) (G : Semi Y) where
  app (n : ℕ) : (X n).Hom (Y n)
  comm {n} (i : Fin (n+2)) :
    (G.face i).comp (app n) = (app (n+1)).comp (F.face i)

namespace Hom

lemma ext {f g : Hom F G} (h : ∀ n, f.app n = g.app n) : f = g := by
  rcases f with ⟨f,hf⟩
  rcases g with ⟨g,hg⟩
  obtain rfl : f = g := funext h
  rfl

def stalk (f : Hom F G) (p : S.pt) :
    (F.stalk p).Hom (G.stalk p) where
  app n := (f.app n).app p
  comm i := congrArg (fun g => g.app p) (f.comm i)

@[implicit_reducible]
def arrow (f : Hom F G) : Arrow F G where
  base := .id _
  stalk := f.stalk
  map n := (f.app n).arrow.map

def tower (f : Hom F G) : F.tower.Hom G.tower where
  app := f.app
  comm n := CxSh.Hom.ext fun p => (f.stalk p).tower.comm n

abbrev tot (f : Hom F G) : F.tot.Hom G.tot := f.tower.tot

lemma arrow_tot (f : Hom F G) : f.tot.arrow = f.arrow.tot := rfl

def sec (f : Hom F G) (U : Sh S) : (F.sec U).Hom (G.sec U) where
  app n := (f.app n).onSection U
  comm i := congrArg (fun g => g.onSection U) (f.comm i)

lemma proj_tot (f : Hom F G) (p : S.pt) :
    (G.proj p).comp (f.tot.app p) = (f.stalk p).tot.comp (F.proj p) :=
  f.tower.proj_tot p

lemma unpack_tot (f : Hom F G) (U : Sh S) :
    (G.unpack U).comp (f.tot.onSection U) = (f.sec U).tot.comp (F.unpack U) :=
  f.arrow.unpack_tot (.id U)

def id (F : Semi X) : Hom F F where
  app _ := .id _
  comm _ := rfl

def comp (g : Hom G J) (f : Hom F G) : Hom F J where
  app n := (g.app n).comp (f.app n)
  comm i := by
    rw [← CxSh.Hom.comp_assoc, g.comm, CxSh.Hom.comp_assoc, f.comm]
    rfl

lemma tot_id : (id F).tot = .id _ := Tower.Hom.tot_id

lemma tot_comp (g : Hom G J) (f : Hom F G) :
    (g.comp f).tot = g.tot.comp f.tot :=
  g.tower.tot_comp f.tower

instance instZero : Zero (Hom F G) where
  zero := ⟨fun _ => 0, fun _ => by rw [CxSh.Hom.comp_zero, CxSh.Hom.zero_comp]⟩

instance instAdd : Add (Hom F G) where
  add f g := ⟨fun n => f.app n + g.app n, fun _ => by
    rw [CxSh.Hom.comp_add, CxSh.Hom.add_comp, f.comm, g.comm]⟩

lemma tot_zero : (0 : Hom F G).tot = 0 := Tower.Hom.tot_zero

lemma tot_add (f g : Hom F G) : (f + g).tot = f.tot + g.tot :=
  Tower.Hom.tot_add f.tower g.tower

lemma semilinear_tot [∀ n, (X n).Scalar K] [F.IsLinear K]
    [∀ n, (Y n).Scalar L] [G.IsLinear L] {σ : K →+* L}
    (f : Hom F G) (h : ∀ n, (f.app n).Semilinear σ) :
    f.tot.Semilinear σ :=
  f.tower.semilinear_tot h

end Hom
end

/-! ### Augmentations -/

variable {A : CxSh S}

def IsAug (a : A.Hom (X 0)) : Prop := (F.face 0).comp a = (F.face 1).comp a

lemma IsAug.stalk {F : Semi X} {a : A.Hom (X 0)} (h : F.IsAug a) (p : S.pt) :
    (F.stalk p).IsAug (a.app p) :=
  congrArg (fun f : A.Hom (X 1) => f.app p) h

lemma IsAug.sec {F : Semi X} {a : A.Hom (X 0)} (h : F.IsAug a) (U : Sh S) :
    (F.sec U).IsAug (a.onSection U) :=
  congrArg (fun f : A.Hom (X 1) => f.onSection U) h

lemma IsAug.w {F : Semi X} {a : A.Hom (X 0)} (h : F.IsAug a) : (F.tower.d 0).comp a = 0 :=
  CxSh.Hom.ext fun p => (h.stalk p).w

abbrev aug (a : A.Hom (X 0)) (ha : F.IsAug a) : A.Hom F.tot :=
  F.tower.aug a ha.w

variable {F} {a : A.Hom (X 0)}

lemma proj_aug (ha : F.IsAug a) (p : S.pt) :
    (F.proj p).comp ((F.aug a ha).app p) =
      (F.stalk p).aug (a.app p) (ha.stalk p) :=
  F.tower.proj_aug ..

lemma unpack_aug (ha : F.IsAug a) (U : Sh S) :
    (F.unpack U).comp ((F.aug a ha).onSection U) =
      (F.sec U).aug (a.onSection U) (ha.sec U) := by
  refine Cx.Hom.ext fun i s => F.eval_ext fun p x => ?_
  change ((F.proj p).comp ((F.aug a ha).app p)).f i ((A.sectionEval U p x).f i s) = _
  rw [proj_aug]
  exact Cx.Hom.congr_f (Cx.Semi.map_aug (F.eval U p x)
    (ha.sec U) (ha.stalk p) (A.sectionEval U p x) rfl) s

lemma Arrow.map_aug {B : CxSh T} {Y : ℕ → CxSh T} {G : Semi Y}
    (f : Arrow F G) {b : B.Hom (Y 0)} (ha : F.IsAug a) (hb : G.IsAug b)
    (g : A.Arrow B) (h : b.arrow.comp g = (f.app 0).comp a.arrow) :
    (G.aug b hb).arrow.comp g = f.tot.comp (F.aug a ha).arrow :=
  Tower.Arrow.map_aug _ _ _ _ _ f.tower _ h

end Semi
end OAI.NumberTheory.Transcendence.CxSh
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_Godement
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.singleMap_f _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_add _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_mat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_vert _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cut.val_pull_incl _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_symm_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShift_cl _root_.OAI.NumberTheory.Transcendence.Cell.HShift_reindex _root_.OAI.NumberTheory.Transcendence.Cell.HShift_smul _root_.OAI.NumberTheory.Transcendence.Cell.HShift_symm_smul _root_.OAI.NumberTheory.Transcendence.Cell.cohEEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_hom_val _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_inv_val _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_hom_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_inv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_id _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.coneδ_smul _root_.OAI.NumberTheory.Transcendence.Cell.eShift_symm_val _root_.OAI.NumberTheory.Transcendence.Cell.eShift_val _root_.OAI.NumberTheory.Transcendence.Cell.ev_apply _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_fst_act _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_snd_act _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.peelHEquivLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullAdd_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.pull_add _root_.OAI.NumberTheory.Transcendence.Cell.pull_comp _root_.OAI.NumberTheory.Transcendence.Cell.pull_id _root_.OAI.NumberTheory.Transcendence.Cell.pull_neg _root_.OAI.NumberTheory.Transcendence.Cell.pull_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.pull_sub _root_.OAI.NumberTheory.Transcendence.Cell.pull_zero _root_.OAI.NumberTheory.Transcendence.Cell.pull_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.reindex_HShift _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.val_add _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_cohEEquiv_symm _root_.OAI.NumberTheory.Transcendence.Cell.val_cohFiberIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_inCone _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_reindex _root_.OAI.NumberTheory.Transcendence.Cell.val_smul _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.val_sum _root_.OAI.NumberTheory.Transcendence.Cell.val_toFiberCell _root_.OAI.NumberTheory.Transcendence.Cell.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.val_zsmul _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.comp_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_base _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.id_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.arrow_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_arrow _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Coeffs.map_id _root_.OAI.NumberTheory.Transcendence.Coeffs.smulMap_app _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_left _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_right _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_id _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_map _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_obj _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp' _root_.OAI.NumberTheory.Transcendence.ZArrow.act_delta _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Godement hypercohomology

* `A.cosimp`: Godement semicosimplicial resolution.
* `A.god`: product total as sheaf.
* `A.cochains U`: sections over an object U; `A.Rsections`: global.
* `A.cochainUnpack U`: identifies with total of sections;
  differential alternating sum of cofaces plus sign times vertical differential
  (i.e. horizontal-first totalization).
* `A.augment`: augmentation from A.

No boundedness convention on the input. For comparison to derived
sections see separate files (usually bounded below).

Maps:
* `u.god` for arrows (coefficients + geometry) or ordinary chain maps.
* `u.onCochains k` for arrow with map of domains `k : Sh.Piece u.base U V`;
  `u.onCochains U` for chain map.
* `u.rg` global.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]
variable (A : CxSh S)

@[implicit_reducible]
def cosimp : Semi A.step where
  face := A.coface
  face_face := @coface_coface S A

instance instIsLinearCosimp [A.Scalar K] : A.cosimp.IsLinear K where
  linear i := A.coface_linear i

@[implicit_reducible]
def god : CxSh S := A.cosimp.tot

instance scalarGod [A.Scalar K] : A.god.Scalar K :=
  (inferInstance : A.cosimp.tot.Scalar K)

lemma isAug_coact : A.cosimp.IsAug A.coact := A.coface_coact

def augment : A.Hom A.god := A.cosimp.aug A.coact A.isAug_coact

abbrev cochains (U : Sh S) : Cx := A.god.sectionCx U

abbrev Rsections : Cx := A.cochains (Sh.const S Unit)

def cochainUnpack (U : Sh S) : A.cochains U ⟶ₖ (A.cosimp.sec U).tot :=
  A.cosimp.unpack U

def cochainPack (U : Sh S) : (A.cosimp.sec U).tot ⟶ₖ A.cochains U :=
  A.cosimp.pack U

lemma cochainUnpack_bijective (U : Sh S) (i : ℤ) :
    Function.Bijective ((A.cochainUnpack U).f i) :=
  A.cosimp.unpack_bijective U i

@[simp] lemma cochainUnpack_pack {U : Sh S} (i x) :
    (A.cochainUnpack U).f i ((A.cochainPack U).f i x) = x :=
  A.cosimp.unpack_pack x

@[simp] lemma cochainPack_unpack {U : Sh S} (i x) :
    (A.cochainPack U).f i ((A.cochainUnpack U).f i x) = x :=
  A.cosimp.pack_unpack x

/-- From sections into cochains. -/
def intoCochains (U : Sh S) : A.sectionCx U ⟶ₖ A.cochains U :=
  A.augment.onSection U

def intoRsections : A.globalCx ⟶ₖ A.Rsections :=
  A.intoCochains (Sh.const S Unit)

lemma cochainUnpack_into (U : Sh S) :
    (A.cochainUnpack U).comp (A.intoCochains U) =
      (A.cosimp.sec U).aug (A.coact.onSection U) (A.isAug_coact.sec U) :=
  Semi.unpack_aug A.isAug_coact _

def godProj (p : S.pt) : A.god.stalk p ⟶ₖ (A.cosimp.stalk p).tot :=
  A.cosimp.proj p

lemma godProj_linear [A.Scalar K] (p : S.pt) : (A.godProj p).Linear K :=
  A.cosimp.tower.linear_proj p

lemma godProj_augment (p : S.pt) :
    (A.godProj p).comp (A.augment.app p) =
      (A.cosimp.stalk p).aug (A.coact.app p) (A.isAug_coact.stalk p) :=
  Semi.proj_aug A.isAug_coact p

variable {A}

namespace Arrow
variable {B : CxSh T} {C : CxSh R}
variable {U : Sh S} {V : Sh T} {W : Sh R}

@[implicit_reducible]
def cosimp (u : A.Arrow B) : A.cosimp.Arrow B.cosimp where
  base := u.base
  stalk p := {
    app n := (u.step n).app p
    comm i := eq_of_heq (congr_heq_app (u.coface i) p) }
  map n := (u.step n).map

lemma cosimp_id : (id A).cosimp = .id _ :=
  Semi.Arrow.ext step_id

lemma cosimp_comp (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).cosimp = v.cosimp.comp u.cosimp :=
  Semi.Arrow.ext (step_comp v u)

@[implicit_reducible]
def god (u : A.Arrow B) : A.god.Arrow B.god := u.cosimp.tot

@[simp] lemma god_id : (id A).god = .id _ :=
  (congrArg Semi.Arrow.tot cosimp_id).trans Semi.Arrow.tot_id

lemma god_comp (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).god = v.god.comp u.god :=
  (congrArg Semi.Arrow.tot (cosimp_comp v u)).trans (Semi.Arrow.tot_comp _ _)

lemma godProj_god (u : A.Arrow B) (p : T.pt) :
    (B.godProj p).comp (u.god.app p) =
      (u.cosimp.stalk p).tot.comp (A.godProj (u.base p)) :=
  u.cosimp.proj_tot p

lemma augment (u : A.Arrow B) :
    B.augment.arrow.comp u = u.god.comp A.augment.arrow :=
  u.cosimp.map_aug A.isAug_coact B.isAug_coact u (coact_naturalityArrow u)

def onCochains (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    A.cochains U ⟶ₖ B.cochains V :=
  u.god.onSection k

def rg (u : A.Arrow B) : A.Rsections ⟶ₖ B.Rsections :=
  u.god.global

lemma onCochains_comp (v : B.Arrow C) (u : A.Arrow B)
    (k : Sh.Piece u.base U V) (l : Sh.Piece v.base V W) :
    (v.comp u).onCochains (k.trans l) = (v.onCochains l).comp (u.onCochains k) :=
  (onSection_congr (u := (v.comp u).god) (u' := v.god.comp u.god)
    (k := k.trans l) (k' := k.trans l) (god_comp v u)
    (fun _ _ _ => rfl)).trans (comp_onSection v.god u.god k l)

lemma onCochains_congr {u u' : A.Arrow B} {k : Sh.Piece u.base U V}
    {k' : Sh.Piece u'.base U V} (h : u = u')
    (h' : ∀ p (e : u.base p = u'.base p) x, (e ▸ k.app p x) = k'.app p x) :
    u.onCochains k = u'.onCochains k' :=
  onSection_congr (congrArg god h) h'

lemma intoCochains (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    (B.intoCochains V).comp (u.onSection k) =
      (u.onCochains k).comp (A.intoCochains U) :=
  (comp_onSection B.augment.arrow u k (.id V)).symm.trans
    ((onSection_congr (u' := u.god.comp A.augment.arrow)
        (k' := (Sh.Piece.id U).trans k) u.augment (fun _ _ _ => rfl)).trans
      (comp_onSection u.god A.augment.arrow (.id U) k))

section
variable [A.Scalar K] [B.Scalar L] {u : A.Arrow B} {σ : K →+* L}

lemma Semilinear.god (h : u.Semilinear σ) : u.god.Semilinear σ :=
  u.cosimp.semilinear_tot h.step

lemma Semilinear.onCochains (h : u.Semilinear σ) (k : Sh.Piece u.base U V) :
    (u.onCochains k).Semilinear σ :=
  h.god.onSection k

end

variable [A.Scalar K] [B.Scalar K] {u : A.Arrow B}

lemma Linear.onCochains (h : u.Linear K) (k : Sh.Piece u.base U V) :
    (u.onCochains k).Linear K := h.semi.onCochains k

end Arrow

namespace Hom

variable {B : CxSh S} {C : CxSh S}

def cosimp (u : A.Hom B) : A.cosimp.Hom B.cosimp where
  app := u.step
  comm := u.coface

lemma cosimp_id : (id A).cosimp = .id _ :=
  Semi.Hom.ext step_id

lemma cosimp_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).cosimp = v.cosimp.comp u.cosimp :=
  Semi.Hom.ext (step_comp v u)

lemma cosimp_zero : (0 : A.Hom B).cosimp = 0 :=
  Semi.Hom.ext step_zero

lemma cosimp_add (u v : A.Hom B) :
    (u + v).cosimp = u.cosimp + v.cosimp :=
  Semi.Hom.ext (step_add u v)

lemma arrow_cosimp (u : A.Hom B) : u.cosimp.arrow = u.arrow.cosimp :=
  Semi.Arrow.ext u.arrow_step

def god (u : A.Hom B) : A.god.Hom B.god := u.cosimp.tot

@[simp] lemma god_id : (id A).god = .id _ :=
  (congrArg Semi.Hom.tot cosimp_id).trans Semi.Hom.tot_id

lemma god_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).god = v.god.comp u.god :=
  (congrArg Semi.Hom.tot (cosimp_comp v u)).trans (Semi.Hom.tot_comp _ _)

@[simp] lemma god_zero : (0 : A.Hom B).god = 0 :=
  (congrArg Semi.Hom.tot cosimp_zero).trans Semi.Hom.tot_zero

lemma god_add (u v : A.Hom B) : (u + v).god = u.god + v.god :=
  (congrArg Semi.Hom.tot (cosimp_add u v)).trans (Semi.Hom.tot_add _ _)

lemma arrow_god (u : A.Hom B) : u.god.arrow = u.arrow.god :=
  u.cosimp.arrow_tot.trans (congrArg Semi.Arrow.tot u.arrow_cosimp)

lemma godProj_god (u : A.Hom B) (p : S.pt) :
    (B.godProj p).comp (u.god.app p) =
      (u.cosimp.stalk p).tot.comp (A.godProj p) :=
  u.cosimp.proj_tot p

def onCochains (u : A.Hom B) (U : Sh S) : A.cochains U ⟶ₖ B.cochains U :=
  u.god.onSection U

def rg (u : A.Hom B) : A.Rsections ⟶ₖ B.Rsections :=
  u.onCochains (Sh.const S Unit)

lemma unpack_onCochains (u : A.Hom B) (U : Sh S) :
    (B.cochainUnpack U).comp (u.onCochains U) =
      (u.cosimp.sec U).tot.comp (A.cochainUnpack U) :=
  u.cosimp.unpack_tot U

@[simp] lemma onCochains_id (U : Sh S) :
    (id A).onCochains U = .id _ := by
  rw [onCochains, god_id]
  rfl

lemma onCochains_comp (v : B.Hom C) (u : A.Hom B) (U : Sh S) :
    (v.comp u).onCochains U = (v.onCochains U).comp (u.onCochains U) := by
  rw [onCochains, god_comp]
  rfl

@[simp] lemma onCochains_zero (U : Sh S) :
    (0 : A.Hom B).onCochains U = 0 := by
  rw [onCochains, god_zero]
  rfl

lemma onCochains_add (u v : A.Hom B) (U : Sh S) :
    (u+v).onCochains U = u.onCochains U + v.onCochains U := by
  rw [onCochains, god_add]
  rfl

lemma onCochains_arrow (u : A.Hom B) (U : Sh S) :
    u.arrow.onCochains (.id U) = u.onCochains U :=
  Arrow.onSection_congr (u := u.arrow.god) (u' := u.god.arrow) (k := .id U) (k' := .id U)
    u.arrow_god.symm (fun _ _ _ => rfl)

@[simp] lemma rg_id : (id A).rg = .id _ := onCochains_id _

@[simp] lemma rg_zero : (0 : A.Hom B).rg = 0 := onCochains_zero _

section
variable [A.Scalar K] [B.Scalar L] {u : A.Hom B} {σ : K →+* L}

lemma Semilinear.god (h : u.Semilinear σ) : u.god.Semilinear σ :=
  u.cosimp.semilinear_tot h.step

lemma Semilinear.onCochains (h : u.Semilinear σ) (U : Sh S) :
    (u.onCochains U).Semilinear σ :=
  h.god.onSection U

end

variable [A.Scalar K] [B.Scalar K] {u : A.Hom B}

lemma Linear.onCochains (h : u.Linear K) (U : Sh S) :
    (u.onCochains U).Linear K := h.semi.onCochains U

end Hom

section
variable (A) [A.Scalar K]

lemma god_smulMap (r : K) : (A.smulMap r).god = A.god.smulMap r := by
  refine A.cosimp.tower.hom_ext fun p => ?_
  change (A.godProj p).comp _ = _
  rw [Hom.godProj_god]
  exact Cx.Hom.ext fun i x => (A.godProj_linear p i r x).symm

lemma onCochains_smulMap (r : K) (U : Sh S) :
    (A.smulMap r).onCochains U = (A.cochains U).smulMap r := by
  rw [Hom.onCochains, A.god_smulMap]
  rfl

end

/-! ### Some predicates for cohomology -/

/-- Termwise boundedness condition. -/
def IsGE (A : CxSh S) (b : ℤ) : Prop :=
  ∀ p, (A.stalk p).IsGE b

def BoundedBelow (A : CxSh S) : Prop :=
  ∃ b, A.IsGE b

lemma IsGE.boundedBelow {b : ℤ} (h : A.IsGE b) : A.BoundedBelow := ⟨b,h⟩

lemma IsGE.sectionCx {b : ℤ} (h : A.IsGE b) (U : Sh S) :
    (A.sectionCx U).IsGE b :=
  fun i hi => ⟨fun _ _ => section_ext fun p _ => (h p i hi).elim _ _⟩

/-- Short exact sequence of complexes. -/
def ShortExact {B : CxSh S} {C : CxSh S} (f : A.Hom B) (g : B.Hom C) : Prop :=
  ∀ p, Cx.ShortExact (f.app p) (g.app p)

end OAI.NumberTheory.Transcendence.CxSh
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_DiagramRG
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGACoeffs.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sections and Godement resolution of coefficient systems

* `A.globalCx`, with `u.global`.
* `A.god`, `u.god`.
* `A.Rsections`, `u.rg`.
-/

section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Coeffs

variable {I : Type*} {J : Type*} [Category* I] [Category* J]
  {S : Sites J} {T : Sites J} {R : Sites J}
  {K : Type*} {L : Type*} [Ring K] [Ring L]
  {σ : K →+* L} {A : Coeffs S}

open Cx (NatX ScalarF)

/-! ## Sections -/

@[implicit_reducible] def globalCx (A : Coeffs S) : Jᵒᵖ ⥤ Cx where
  obj i := (A.obj i.unop).globalCx
  map f := (A.map f.unop).global
  map_id i := by rw [unop_id, map_id]; rfl
  map_comp f g := by rw [unop_comp, map_comp]; rfl

/-! ## Godement resolution -/

@[implicit_reducible] def god (A : Coeffs S) : Coeffs S where
  obj i := (A.obj i).god
  move f := (A.map f).god.hom
  move_id i := (congrArg CxSh.Arrow.god (A.map_id i)).trans CxSh.Arrow.god_id
  move_comp f g :=
    (congrArg CxSh.Arrow.god (A.map_comp f g)).trans (CxSh.Arrow.god_comp ..)

/-! ## Hypercohomology -/

end OAI.NumberTheory.Transcendence.Coeffs
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_RingForms
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Tray.Frame.instCoeCDGA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordinary forms in affine coordinates

Given coordinates `B → 𝒪(U)` constant for d on a base A, i.e.
a `RingCoord` over `A → B`, map the ring de Rham algebra to sections
of forms on U. In the affine strict setup, prove bijectivity;
thus also quasi-coherence of ordinary forms.

Everything is over general rings and schemes. "Ordinary" includes
relative log forms for strict morphisms (in particular usual forms
via trivial logs). The maps themselves work even into general log forms.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

namespace DiffSh

variable {S : Site} {R : RingSh S} {P : PrelogSh R} (D : DiffSh P)

/-- Total forms as a module. -/
@[implicit_reducible]
def formTotal : ModSh R where
  stalk p := (D.stalk p).Forms
  sheets := D.cdga.sheets
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul h k := (D.map_of h).mul k

end DiffSh

namespace LogFam

variable {S : LogSch} {A B : Type} [CommRing A] [CommRing B]

@[ext]
structure RingCoord (X : LogFam S) (U : X.X.Opens) (f : A →+* B) where
  ring : B →+* X.X.𝒪.Sec U
  const (a : A) (p : X.X) (hp) :
    (X.diff.stalk p).dx (ring (f a) p hp) = 0

/-! ## Models from strictness -/

variable {X : LogFam S} {U : X.X.Opens} {f : A →+* B}

variable {V : S.X.Opens}

lemma _root_.AlgebraicGeometry.Scheme.Hom.secEquiv_appLE
    {X Y : Scheme.{0}} (g : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (e : U ≤ g ⁻¹ᵁ V) (s : Γ(Y, V)) :
    X.secEquiv U (g.appLE V U e s) = g.map𝒪.appLE e (Y.secEquiv V s) := by
  refine (X.secEquiv_res (homOfLE e) (g.app V s)).trans ?_
  rw [g.secEquiv_app]
  rfl

end LogFam
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_AbSingle
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.singleMap_f _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_add _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_mat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_vert _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cut.val_pull_incl _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_symm_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShift_cl _root_.OAI.NumberTheory.Transcendence.Cell.HShift_reindex _root_.OAI.NumberTheory.Transcendence.Cell.HShift_smul _root_.OAI.NumberTheory.Transcendence.Cell.HShift_symm_smul _root_.OAI.NumberTheory.Transcendence.Cell.cohEEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_hom_val _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_inv_val _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_hom_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_inv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_id _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.coneδ_smul _root_.OAI.NumberTheory.Transcendence.Cell.eShift_symm_val _root_.OAI.NumberTheory.Transcendence.Cell.eShift_val _root_.OAI.NumberTheory.Transcendence.Cell.ev_apply _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_fst_act _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_snd_act _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.peelHEquivLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullAdd_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.pull_add _root_.OAI.NumberTheory.Transcendence.Cell.pull_comp _root_.OAI.NumberTheory.Transcendence.Cell.pull_id _root_.OAI.NumberTheory.Transcendence.Cell.pull_neg _root_.OAI.NumberTheory.Transcendence.Cell.pull_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.pull_sub _root_.OAI.NumberTheory.Transcendence.Cell.pull_zero _root_.OAI.NumberTheory.Transcendence.Cell.pull_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.reindex_HShift _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.val_add _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_cohEEquiv_symm _root_.OAI.NumberTheory.Transcendence.Cell.val_cohFiberIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_inCone _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_reindex _root_.OAI.NumberTheory.Transcendence.Cell.val_smul _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.val_sum _root_.OAI.NumberTheory.Transcendence.Cell.val_toFiberCell _root_.OAI.NumberTheory.Transcendence.Cell.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.val_zsmul _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.comp_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_base _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.id_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.arrow_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_arrow _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_move _root_.OAI.NumberTheory.Transcendence.Coeffs.map_id _root_.OAI.NumberTheory.Transcendence.Coeffs.smulMap_app _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_left _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_right _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_id _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_map _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_obj _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp' _root_.OAI.NumberTheory.Transcendence.ZArrow.act_delta _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of'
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

namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R}
variable {u : A.Arrow B} {v : B.Arrow C}

def Semilinear (u : A.Arrow B) (σ : K →+* L)
    [A.Scalar K] [B.Scalar L] : Prop :=
  ∀ (p : S.pt) (r : K) x, u.app p (r • x) = σ r • u.app p x

def Linear (u : A.Arrow B) (K : Type*) [Ring K]
    [A.Scalar K] [B.Scalar K] : Prop :=
  ∀ (p : S.pt) (r : K) x, u.app p (r • x) = r • u.app p x

attribute [local implicit_reducible] Geom.comp

lemma Linear.semi [A.Scalar K] [B.Scalar K] (hu : u.Linear K) :
    u.Semilinear (RingHom.id K) := hu

@[simp] lemma linear_id [A.Scalar K] : (id A).Linear K :=
  fun _ _ _ => rfl

end Arrow
namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}
variable {u : A.Hom B} {v : B.Hom C}

lemma Linear.semi [A.Scalar K] [B.Scalar K] (hu : u.Linear K) :
    u.Semilinear (RingHom.id K) := hu

@[simp] lemma linear_id [A.Scalar K] : (id A).Linear K :=
  fun _ _ _ => rfl

end Hom

lemma open_supported (A : AbSh S) (P : Prop) :
    A.IsOpenSub (fun p => Cx.supported P (A.stalk p)) := by
  by_cases h : P
  · exact A.sheets.open_true.congr fun _ _ =>
      ⟨fun _ hn => (hn h).elim, fun _ => trivial⟩
  · exact (Hom.id A).kernel_open.congr fun _ _ =>
      ⟨fun e _ => e, fun e => e h⟩

@[implicit_reducible]
def single (n : ℤ) (A : AbSh S) : CxSh S where
  stalk p := Cx.single n (A.stalk p)
  sheets i := (A.sub _ (A.open_supported (i=n))).sheets
  additive i := (A.sub _ (A.open_supported (i=n))).additive
  d_map {_ j} _ _ _ _ := (A.sub _ (A.open_supported (j=n))).sheets.good_zero _

instance instScalarSingleOfScalar (n : ℤ) (A : AbSh S) [A.Scalar K] : (A.single n).Scalar K where
  scalar p := inferInstanceAs ((Cx.single n (A.stalk p)).Scalar K)
  map _ r _ _ hs := A.sheets.map_scalar r hs

namespace single

def val (n : ℤ) (A : AbSh S) (i : ℤ) : ((A.single n).term i).Hom A :=
  A.subtype _ (A.open_supported (i=n))

def mk (n : ℤ) (A : AbSh S) : A.Hom ((A.single n).term n) :=
  ⟨fun _ => Cx.single.mk n, fun _ _ hs => hs⟩

@[simp] lemma val_mk (A : AbSh S) :
    (val n A n).comp (mk n A) = Hom.id _ := rfl

@[simp] lemma mk_val (A : AbSh S) :
    (mk n A).comp (val n A n) = Hom.id _ := rfl

@[simp] lemma linear_val (A : AbSh S) [A.Scalar K] (i) : (val n A i).Linear K :=
  fun _ _ _ => rfl

@[simp] lemma linear_mk (A : AbSh S) [A.Scalar K] : (mk n A).Linear K :=
  fun _ _ _ => rfl

end single

/-! ## Functoriality -/
namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R}

@[implicit_reducible]
def single (n : ℤ) (u : A.Arrow B) :
    (A.single n).Arrow (B.single n) where
  base := u.base
  app p := Cx.single.map n (u.app p)
  map i := u.map.comp (u.base.pull_map (AbSh.single.val n A i).map)

@[simp] lemma single_id : (id A).single n = CxSh.Arrow.id _ := rfl

lemma semilinear_single_iff [A.Scalar K] [B.Scalar L] (u : A.Arrow B) :
    (u.single n).Semilinear σ ↔ u.Semilinear σ := by
  constructor
  · intro h p r x
    exact congrArg Cx.single.val (h p n r (Cx.single.mk n x))
  · exact fun h p => Cx.single.semilinear_map (h p)

lemma Semilinear.single [A.Scalar K] [B.Scalar L] {u : A.Arrow B} (hu : u.Semilinear σ)
    (n : ℤ) : (u.single n).Semilinear σ :=
  u.semilinear_single_iff.mpr hu

lemma Linear.single [A.Scalar K] [B.Scalar K] {u : A.Arrow B} (hu : u.Linear K)
    (n : ℤ) : (u.single n).Linear K :=
  hu.semi.single n

end Arrow
namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

def single (n : ℤ) (u : A.Hom B) :
    (A.single n).Hom (B.single n) where
  app p := Cx.single.map n (u.app p)
  map i := u.map.comp (AbSh.single.val n A i).map

@[simp] lemma single_id : (id A).single n = CxSh.Hom.id _ := rfl

lemma single_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).single n = (v.single n).comp (u.single n) := rfl

lemma semilinear_single_iff [A.Scalar K] [B.Scalar L] (u : A.Hom B) :
    (u.single n).Semilinear σ ↔ u.Semilinear σ := by
  constructor
  · intro h p r x
    exact congrArg Cx.single.val (h p n r (Cx.single.mk n x))
  · exact fun h p => Cx.single.semilinear_map (h p)

lemma Semilinear.single [A.Scalar K] [B.Scalar L] {u : A.Hom B} (hu : u.Semilinear σ)
    (n : ℤ) : (u.single n).Semilinear σ :=
  u.semilinear_single_iff.mpr hu

lemma Linear.single [A.Scalar K] [B.Scalar K] {u : A.Hom B} (hu : u.Linear K)
    (n : ℤ) : (u.single n).Linear K :=
  hu.semi.single n

@[simp] lemma single_zero : (0 : A.Hom B).single n = 0 := rfl

@[simp] lemma single_add (u v : A.Hom B) : (u + v).single n = u.single n + v.single n := rfl

end Hom

/-! ## Maps from or into a single -/

namespace Arrow

section
variable {X : AbSh T} {Y : CxSh S} (f : X.Arrow (Y.term n))
  (hf : ∀ p x, (Y.stalk p).Cycle (f.app p x))

@[implicit_reducible]
def descSingle :
    (X.single n).Arrow Y where
  base := f.base
  app p := Cx.single.desc (f.app p) (hf p)
  map i := by
    intro U s hs
    by_cases e : i = n
    · subst i
      simp only [Cx.single.desc_f]
      exact f.map (f.base.pull_map (AbSh.single.val n X n).map hs)
    · refine ((Y.sheets i).good_zero U).congr fun p x => ?_
      rw [(Cx.single.subsingleton e).allEq (s p x) 0]
      exact (map_zero _).symm

end
end Arrow

namespace Hom

section
variable {X : AbSh S} {Y : CxSh S} (f : X.Hom (Y.term n))
  (hf : ∀ p x, (Y.stalk p).Cycle (f.app p x))

@[implicit_reducible]
def descSingle :
    (X.single n).Hom Y where
  app p := Cx.single.desc (f.app p) (hf p)
  map i := by
    intro U s hs
    by_cases e : i = n
    · subst i
      simp only [Cx.single.desc_f]
      exact f.map ((AbSh.single.val n X n).map hs)
    · refine ((Y.sheets i).good_zero U).congr fun p x => ?_
      rw [(Cx.single.subsingleton e).allEq (s p x) 0]
      exact (map_zero _).symm

end
end Hom

/-! ## Constants and pullback -/
namespace single

variable (S n) (X : Type*) [AddCommGroup X]

def fromConst :
    (CxSh.const S (Cx.single n X)).Hom ((AbSh.const S X).single n) where
  app _ := .id _
  map i := Sheets.map_const S (⇑(Cx.single.val (A := X) (n := n) (i := i)))

def toConst :
    ((AbSh.const S X).single n).Hom (CxSh.const S (Cx.single n X)) where
  app _ := .id _
  map i := by
    intro U s hs
    exact (fromConst S n X).map i |>.reflect (fun _ => Function.injective_id) hs

@[simp] lemma fromConst_toConst : (fromConst S n X).comp (toConst S n X) = .id _ := rfl

@[simp] lemma toConst_fromConst : (toConst S n X).comp (fromConst S n X) = .id _ := rfl

@[simp] lemma linear_fromConst [Module K X] : (fromConst S n X).Linear K :=
  fun _ _ _ _ => rfl

@[simp] lemma linear_toConst [Module K X] : (toConst S n X).Linear K :=
  fun _ _ _ _ => rfl

variable {S X} {Y : Type*} [AddCommGroup Y]

variable (f : Geom S T) (A : AbSh T)

def fromPull : (f.pullCx (A.single n)).Hom ((f.pullAb A).single n) where
  app _ := .id _
  map i := f.pull_map (val n A i).map

def toPull : ((f.pullAb A).single n).Hom (f.pullCx (A.single n)) where
  app _ := .id _
  map i := by
    intro U s hs
    exact (fromPull n f A).map i |>.reflect (fun _ => Function.injective_id) hs

@[simp] lemma fromPull_toPull : (fromPull n f A).comp (toPull n f A) = .id _ := rfl

@[simp] lemma toPull_fromPull : (toPull n f A).comp (fromPull n f A) = .id _ := rfl

@[simp] lemma linear_fromPull [A.Scalar K] : (fromPull n f A).Linear K :=
  fun _ _ _ _ => rfl

@[simp] lemma linear_toPull [A.Scalar K] : (toPull n f A).Linear K :=
  fun _ _ _ _ => rfl

end single

variable {X : Type*} [AddCommGroup X]

namespace Arrow

variable {A : AbSh S} {B : CxSh S}

@[implicit_reducible]
def constSingle (n : ℤ) (u : (AbSh.const T X).Arrow A) :
    (CxSh.const T (Cx.single n X)).Arrow (A.single n) where
  base := u.base
  app := (u.single n).app
  map i := ((u.single n).map i).comp
    (u.base.pull_map ((AbSh.single.fromConst T n X).map i))

@[implicit_reducible]
def descConstSingle (f : (AbSh.const T X).Arrow (B.term n))
    (hf : ∀ p x, (B.stalk p).Cycle (f.app p x)) :
    (CxSh.const T (Cx.single n X)).Arrow B where
  base := f.base
  app := (f.descSingle hf).app
  map i := ((f.descSingle hf).map i).comp
    (f.base.pull_map ((AbSh.single.fromConst T n X).map i))

end Arrow

namespace Hom

variable {A : AbSh S} {B : CxSh S}

@[implicit_reducible]
def constSingle (n : ℤ) (u : (AbSh.const S X).Hom A) :
    (CxSh.const S (Cx.single n X)).Hom (A.single n) where
  app := (u.single n).app
  map i := ((u.single n).map i).comp
    ((AbSh.single.fromConst S n X).map i)

@[implicit_reducible]
def descConstSingle (f : (AbSh.const S X).Hom (B.term n))
    (hf : ∀ p x, (B.stalk p).Cycle (f.app p x)) :
    (CxSh.const S (Cx.single n X)).Hom B where
  app := (f.descSingle hf).app
  map i := ((f.descSingle hf).map i).comp
    ((AbSh.single.fromConst S n X).map i)

end Hom

/-! ## Bounds and exactness -/

lemma single.isGE (A : AbSh S) (n : ℤ) : (A.single n).IsGE n :=
  fun _ => Cx.single.isGE

lemma single.boundedBelow (A : AbSh S) (n : ℤ) : (A.single n).BoundedBelow :=
  (single.isGE A n).boundedBelow

end AbSh

open Function

namespace Cx.single
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma map_f_injective (n i : ℤ) (u : A →+ B) (h : Injective u) :
    Injective ((map n u).f i) :=
  fun _ _ e => ext (h (congrArg val e))

lemma map_f_surjective (n i : ℤ) (u : A →+ B) (h : Surjective u) :
    Surjective ((map n u).f i) := by
  intro y
  by_cases hi : i = n
  · subst i
    obtain ⟨x,e⟩ := h (val y)
    exact ⟨mk n x, ext e⟩
  · exact ⟨0,(subsingleton hi).allEq ..⟩

lemma map_f_exact (n i : ℤ) (u : A →+ B) (v : B →+ C) (h : Exact u v) :
    Exact ((map n u).f i) ((map n v).f i) := by
  intro y
  constructor
  · intro e
    by_cases hi : i = n
    · subst i
      obtain ⟨x,hx⟩ := (h (val y)).mp (congrArg val e)
      exact ⟨mk n x, ext hx⟩
    · exact ⟨0,(subsingleton hi).allEq ..⟩
  · rintro ⟨x,rfl⟩
    exact ext ((h _).mpr ⟨val x,rfl⟩)

lemma shortExact_map (n : ℤ) (u : A →+ B) (v : B →+ C)
    (hi : Injective u) (he : Exact u v) (hs : Surjective v) :
    ShortExact (map n u) (map n v) where
  inj i := map_f_injective n i u hi
  exact i := map_f_exact n i u v he
  surj i := map_f_surjective n i v hs

end Cx.single

namespace AbSh

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

structure ShortExact (u : A.Hom B) (v : B.Hom C) : Prop where
  inj (p : S.pt) : Injective (u.app p)
  exact (p : S.pt) : Exact (u.app p) (v.app p)
  surj (p : S.pt) : Surjective (v.app p)

namespace ShortExact

variable {u : A.Hom B} {v : B.Hom C}

lemma single (h : ShortExact u v) (n : ℤ) :
    CxSh.ShortExact (u.single n) (v.single n) :=
  fun p => Cx.single.shortExact_map _ _ _ (h.inj p) (h.exact p) (h.surj p)

end ShortExact

end AbSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_AbStep
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.singleMap_f _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_mat _root_.OAI.NumberTheory.Transcendence.Cell.Cut.val_pull_incl _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_hom_val _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_inv_val _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_hom_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_inv_apply _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_fst_act _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_snd_act _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_cohFiberIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_inCone _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_cohConeIso _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_base _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_arrow _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_left _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_right _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_map _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.ZArrow.act_delta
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

namespace AbSh

abbrev SectionsOn (A : AbSh S) (U : Sh S) := U.sheets.Hom A.sheets

lemma sectionsOn_ext {s t : A.SectionsOn U} (h : ∀ p x, s p x = t p x) : s = t :=
  Sheets.Hom.ext (funext fun p => funext (h p))

namespace Arrow

def onSection (f : A.Arrow B) (k : Sh.Piece f.base U V) :
    A.SectionsOn U →+ B.SectionsOn V where
  toFun s := ⟨fun p x => f.app p (s _ (k.app p x)),
    f.map.comp ((f.base.pull_map s.map).comp k.map)⟩
  map_zero' := sectionsOn_ext fun _ _ => map_zero _
  map_add' _ _ := sectionsOn_ext fun _ _ => map_add ..

lemma onSection_apply (f : A.Arrow B) (k : Sh.Piece f.base U V) (s p x) :
    f.onSection k s p x = f.app p (s _ (k.app p x)) := rfl

@[simp] lemma id_onSection :
    (id A).onSection (.id U) = .id _ := rfl

lemma onSection_congr {f f' : A.Arrow B} {k : Sh.Piece f.base U V}
    {k' : Sh.Piece f'.base U V} (h : f = f')
    (hk : ∀ p (e : f.base p = f'.base p) x, e ▸ k.app p x = k'.app p x) :
    f.onSection k = f'.onSection k' := by
  cases h
  refine AddMonoidHom.ext fun s => sectionsOn_ext fun p x => ?_
  rw [onSection_apply, onSection_apply, ← hk p rfl]

end Arrow

def res (A : AbSh S) (k : U'.Hom U) : A.SectionsOn U →+ A.SectionsOn U' :=
  (Arrow.id A).onSection (.ofHom k)

@[simp] lemma res_id : A.res (U.sheets.id) = .id _ := rfl

@[simp] lemma res_smul [A.Scalar K] (k : U'.Hom U) (r : K) (s) :
    A.res k (r • s) = r • A.res k s := rfl

namespace Hom

def onSection (f : A.Hom A') (U : Sh S) :
    A.SectionsOn U →+ A'.SectionsOn U :=
  f.arrow.onSection (.id U)

@[simp] lemma id_onSection (U : Sh S) :
    (id A).onSection U = .id _ := rfl

lemma comp_onSection (g : A'.Hom A'') (f : A.Hom A') (U : Sh S) :
    (g.comp f).onSection U = (g.onSection U).comp (f.onSection U) := rfl

@[simp] lemma zero_onSection (U : Sh S) : (0 : A.Hom A').onSection U = 0 := rfl

end Hom
end AbSh

/-! ## Term lemmas -/

variable (i : ℤ)

namespace AbSh

/-! ## Iterated skies and cofaces -/

@[implicit_reducible]
def flatCx (A : AbSh S) : CxSh S where
  stalk p := {
    E _ := A.stalk p
    d _ := 0
    d_d _ _ _ := rfl
  }
  sheets _ := A.sheets
  additive _ := A.additive
  d_map _ _ _ _ := A.sheets.good_zero _

instance instScalarFlatCxOfScalar [A.Scalar K] : A.flatCx.Scalar K where
  scalar p := {
    inst _ := inferInstanceAs (Module K (A.stalk p))
    d_smul _ r _ := (show r • (0 : A.stalk p) = 0 from smul_zero _).symm
  }
  map _ _ := A.sheets.map_scalar _

def Hom.flatCx (f : A.Hom A') : A.flatCx.Hom A'.flatCx where
  app p := {
    f _ := f.app p
    comm _ _ := (map_zero _).symm
  }
  map _ := f.map

@[implicit_reducible]
def Arrow.flatCx (f : A.Arrow B) : A.flatCx.Arrow B.flatCx where
  base := f.base
  app p := {
    f _ := f.app p
    comm _ _ := (map_zero _).symm
  }
  map _ := f.map

@[implicit_reducible]
def step (A : AbSh S) (n : ℕ) : AbSh S := (A.flatCx.step n).term 0

instance instScalarStep [A.Scalar K] (n : ℕ) : (A.step n).Scalar K :=
  inferInstanceAs (((A.flatCx.step n).term 0).Scalar K)

def coface (A : AbSh S) {n : ℕ} (a : Fin (n+2)) :
    (A.step n).Hom (A.step (n+1)) := (A.flatCx.coface a).term 0

lemma coface_zero (A : AbSh S) {n : ℕ} :
    A.coface (0 : Fin (n+2)) = (A.step n).coact := by
  cases n <;> rfl

namespace Arrow

@[implicit_reducible]
def step (f : A.Arrow B) (n : ℕ) : (A.step n).Arrow (B.step n) :=
  (f.flatCx.step n).term 0

lemma step_id (n : ℕ) : (id A).step n = .id _ :=
  congrArg (fun f => f.term 0) (CxSh.Arrow.step_id (A := A.flatCx) n)

end Arrow

namespace Hom

@[implicit_reducible]
def step (f : A.Hom A') (n : ℕ) : (A.step n).Hom (A'.step n) :=
  (f.flatCx.step n).term 0

lemma step_id (n : ℕ) : (id A).step n = .id _ :=
  congrArg (fun f => f.term 0) (CxSh.Hom.step_id (A := A.flatCx) n)

lemma step_comp (g : A'.Hom A'') (f : A.Hom A') (n : ℕ) :
    (g.comp f).step n = (g.step n).comp (f.step n) :=
  congrArg (fun f => f.term 0) (g.flatCx.step_comp f.flatCx n)

end Hom

lemma Hom.arrow_step (f : A.Hom A') (n : ℕ) :
    (f.step n).arrow = f.arrow.step n :=
  congrArg (fun f => f.term 0) (f.flatCx.arrow_step n)

lemma Hom.step_zero (n : ℕ) : (0 : A.Hom A').step n = 0 :=
  congrArg (fun f => f.term 0) (CxSh.Hom.step_zero (A := A.flatCx) (B := A'.flatCx) n)

end AbSh
namespace CxSh

variable {X : CxSh S}

lemma term_coface (X : CxSh S) {n : ℕ} (a : Fin (n+2)) :
    (X.coface a).term i = (X.term i).coface a := by
  induction n with
  | zero =>
    cases a using Fin.cases with
    | zero => rfl
    | succ a => rfl
  | succ n ih =>
    cases a using Fin.cases with
    | zero => rfl
    | succ a => exact congrArg AbSh.Hom.sky (ih a)

end CxSh

/-! ## The abelian cochain terms and differentials -/

namespace AbSh
open Cx.Semi

abbrev Cell (A : AbSh S) (U : Sh S) (n : ℕ) := (A.step n).SectionsOn U

def δ (A : AbSh S) (U : Sh S) (n : ℕ) : A.Cell U n →+ A.Cell U (n+1) :=
  alt (fun a => (A.coface a).onSection U)

lemma δ_apply (A : AbSh S) (U : Sh S) (n : ℕ) (s) :
    A.δ U n s = alt (fun a => (A.coface a).onSection U s) :=
  alt_apply _ s

end AbSh

lemma CxSh.tower_d_f (X : CxSh S) (U : Sh S) (n : ℕ) :
    ((X.cosimp.sec U).tower.d n).f i = (X.term i).δ U n := by
  rw [Cx.Semi.tower_d, Cx.Semi.alt_f]
  exact Cx.Semi.alt_congr fun a =>
    congrArg (fun f => f.onSection U) (X.term_coface i a)

namespace AbSh
open Cx.Semi

lemma δ_flatCx (A : AbSh S) (U : Sh S) (n : ℕ) :
    A.δ U n = ((A.flatCx.cosimp.sec U).tower.d n).f 0 :=
  (A.flatCx.tower_d_f 0 U n).symm

@[simp] lemma δ_δ (A : AbSh S) (U : Sh S) (n : ℕ) (s) :
    A.δ U (n+1) (A.δ U n s) = 0 := by
  rw [δ_flatCx, δ_flatCx]
  exact Cx.Tower.d_d_f _ _ _

@[simp] lemma δ_smul [A.Scalar K] (U : Sh S) (n : ℕ) (r : K) (s) :
    A.δ U n (r • s) = r • A.δ U n s := by
  rw [δ_flatCx]
  exact Cx.Tower.d_f_smul _ _ _

namespace Arrow

def cell (f : A.Arrow B) (k : Sh.Piece f.base U V) (n : ℕ) :
    A.Cell U n →+ B.Cell V n :=
  (f.step n).onSection k

lemma δ_cell (f : A.Arrow B) (k : Sh.Piece f.base U V) (n : ℕ) (s) :
    B.δ V n (f.cell k n s) = f.cell k (n+1) (A.δ U n s) := by
  rw [δ_flatCx, δ_flatCx]
  exact (f.flatCx.cosimp.sec k).tower.comm_f n s

@[simp] lemma id_cell (n : ℕ) : (id A).cell (.id U) n = .id _ :=
  onSection_congr (f := (id A).step n) (f' := id _) (k := .id U) (k' := .id U)
    (step_id n) fun _ _ _ => rfl

lemma id_cell_ofHom (k : U'.Hom U) (n : ℕ) :
    (id A).cell (.ofHom k) n = (A.step n).res k :=
  onSection_congr (f := (id A).step n) (f' := id _) (k := .ofHom k) (k' := .ofHom k)
    (step_id n) fun _ _ _ => rfl

end Arrow

namespace Hom

def cell (f : A.Hom A') (U : Sh S) (n : ℕ) : A.Cell U n →+ A'.Cell U n :=
  (f.step n).onSection U

lemma arrow_cell (f : A.Hom A') (U : Sh S) (n : ℕ) :
    f.arrow.cell (.id U) n = f.cell U n :=
  Arrow.onSection_congr (f := f.arrow.step n) (f' := (f.step n).arrow)
    (k := .id U) (k' := .id U) (f.arrow_step n).symm fun _ _ _ => rfl

lemma δ_cell (f : A.Hom A') (U : Sh S) (n : ℕ) (s) :
    A'.δ U n (f.cell U n s) = f.cell U (n+1) (A.δ U n s) := by
  rw [← arrow_cell, ← arrow_cell, Arrow.δ_cell]

@[simp] lemma id_cell (U : Sh S) (n : ℕ) : (id A).cell U n = .id _ := by
  rw [cell, step_id, id_onSection]

lemma comp_cell (g : A'.Hom A'') (f : A.Hom A') (U : Sh S) (n : ℕ) :
    (g.comp f).cell U n = (g.cell U n).comp (f.cell U n) := by
  rw [cell, cell, cell, step_comp, comp_onSection]

@[simp] lemma zero_cell (U : Sh S) (n : ℕ) : (0 : A.Hom A').cell U n = 0 := by
  rw [cell, step_zero, zero_onSection]

end Hom

lemma cell_subsingleton (A : AbSh S) (h : ∀ p, Subsingleton (A.stalk p))
    (U : Sh S) (n : ℕ) : Subsingleton (A.Cell U n) := by
  have hz : Hom.id A = 0 := by
    ext p x
    exact (h p).allEq ..
  have H (x : A.Cell U n) : x = 0 := by
    change AddMonoidHom.id _ x = 0
    rw [← Hom.id_cell, hz, Hom.zero_cell]
    rfl
  exact ⟨fun x y => (H x).trans (H y).symm⟩

/-! ### Extract and augmentation -/

def extractSky (A : AbSh S) (U : Sh S) :
    A.sky.SectionsOn U →+ (∀ p, U p → A.stalk p) where
  toFun s p x := Site.G.extractAddHom (s p x)
  map_zero' := funext fun _ => funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => funext fun _ => map_add ..

lemma extractSky_bijective (A : AbSh S) (U : Sh S) : Bijective (A.extractSky U) :=
  (Site.G.skyEquiv U.sheets _).bijective

lemma extractSky_coact (A : AbSh S) (U : Sh S) (s) :
    A.extractSky U (A.coact.onSection U s) = s.app :=
  funext fun p => funext fun _ => A.sheets.extract_coact p _

lemma Hom.extractSky (f : A.Hom A') (U : Sh S) (s) :
    A'.extractSky U (f.sky.onSection U s) =
      fun p x => f.app p (A.extractSky U s p x) :=
  funext fun p => funext fun x => Site.G.extract_map (fun _ => f.app _) (s p x)

def aug (A : AbSh S) (U : Sh S) : A.SectionsOn U →+ A.Cell U 0 :=
  A.coact.onSection U

lemma aug_injective (A : AbSh S) (U : Sh S) : Injective (A.aug U) :=
  fun _ _ e => Sheets.Hom.ext <| by
    rw [← extractSky_coact, ← extractSky_coact]
    exact congrArg _ e

lemma Hom.cell_aug (f : A.Hom A') (U : Sh S) (s) :
    f.cell U 0 (A.aug U s) = A'.aug U (f.onSection U s) :=
  sectionsOn_ext fun p _ => (f.map.coact p _).symm

lemma δ_col_zero (A : AbSh S) (U : Sh S) (s) :
    A.δ U 0 s = A.sky.coact.onSection U s - A.coact.sky.onSection U s := by
  rw [δ_apply, alt_succ, alt_succ, alt_nil, sub_zero]
  rfl

@[simp] lemma δ_aug (A : AbSh S) (U : Sh S) (s) : A.δ U 0 (A.aug U s) = 0 := by
  erw [δ_col_zero, sub_eq_zero]
  exact (A.coact.cell_aug U s).symm

lemma exact_aug (A : AbSh S) (U : Sh S) : Exact (A.aug U) (A.δ U 0) := by
  intro s
  constructor
  · intro h
    erw [δ_col_zero, sub_eq_zero] at h
    replace h := congrArg (A.sky.extractSky U) h
    rw [extractSky_coact, Hom.extractSky] at h
    refine ⟨⟨A.extractSky U s, ?_⟩, Sheets.Hom.ext h.symm⟩
    intro _ _ ht
    refine A.coact.map.reflect
      (fun p => LeftInverse.injective (A.sheets.extract_coact p)) ?_
    exact (s.map ht).congr fun p _ => congrFun (congrFun h p) _
  · rintro ⟨t,rfl⟩
    exact δ_aug ..

/-! ### Global extraction to discontinuous cochains -/

end AbSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_GodColumns
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.singleMap_f _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_add _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_mat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_vert _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cut.val_pull_incl _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_symm_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShift_cl _root_.OAI.NumberTheory.Transcendence.Cell.HShift_reindex _root_.OAI.NumberTheory.Transcendence.Cell.HShift_smul _root_.OAI.NumberTheory.Transcendence.Cell.HShift_symm_smul _root_.OAI.NumberTheory.Transcendence.Cell.cohEEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_hom_val _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_inv_val _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_hom_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_inv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_id _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.coneδ_smul _root_.OAI.NumberTheory.Transcendence.Cell.eShift_symm_val _root_.OAI.NumberTheory.Transcendence.Cell.eShift_val _root_.OAI.NumberTheory.Transcendence.Cell.ev_apply _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_fst_act _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_snd_act _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.peelHEquivLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullAdd_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.pull_add _root_.OAI.NumberTheory.Transcendence.Cell.pull_comp _root_.OAI.NumberTheory.Transcendence.Cell.pull_id _root_.OAI.NumberTheory.Transcendence.Cell.pull_neg _root_.OAI.NumberTheory.Transcendence.Cell.pull_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.pull_sub _root_.OAI.NumberTheory.Transcendence.Cell.pull_zero _root_.OAI.NumberTheory.Transcendence.Cell.pull_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.reindex_HShift _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.val_add _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_cohEEquiv_symm _root_.OAI.NumberTheory.Transcendence.Cell.val_cohFiberIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_inCone _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_reindex _root_.OAI.NumberTheory.Transcendence.Cell.val_smul _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.val_sum _root_.OAI.NumberTheory.Transcendence.Cell.val_toFiberCell _root_.OAI.NumberTheory.Transcendence.Cell.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.val_zsmul _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_base _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_arrow _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_left _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_right _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_id _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_map _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_obj _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp' _root_.OAI.NumberTheory.Transcendence.ZArrow.act_delta _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projections of Godement hypercochains

A total cochain of degree i is specified independently in each column
n, by an abelian Cell of the n-th step applied to the (i−n)-th term.
This file gives the API (including reindexed differential with signs)
and draws consequences at the left edge for bounded-below input.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh
open Function (Injective Surjective Bijective)
open Cx.Tower (eval vdeg)

variable {S : Site} {T : Site} {K : Type*} [Ring K]
variable (A : CxSh S) (U : Sh S) {U' : Sh S}
variable {i j k : ℤ}

def projCol (n : ℕ) (h : n + j = i) :
    (A.cochains U).E i →+ (A.term j).Cell U n :=
  ((((A.step n).sectionCx U).reindex (i := vdeg i n) (by unfold vdeg; omega : vdeg i n = j)).comp
    (eval n)).comp ((A.cochainUnpack U).f i)

lemma projCol_apply (n : ℕ) (h : n + j = i) (x) :
    A.projCol U n h x = ((A.step n).sectionCx U).reindex
      (by unfold vdeg; omega : vdeg i n = j) (eval n ((A.cochainUnpack U).f i x)) := rfl

lemma projCol_ext {x y : (A.cochains U).E i}
    (h : ∀ (n : ℕ) (j : ℤ) (e : n + j = i),
      A.projCol U n e x = A.projCol U n e y) : x = y :=
  (A.cochainUnpack_bijective U i).1 (Cx.Tower.tot_ext fun n =>
    h n (vdeg i n) (by unfold vdeg; omega))

def inclCol (n : ℕ) (h : n + j = i) :
    (A.term j).Cell U n →+ (A.cochains U).E i :=
  ((A.cochainPack U).f i).comp ((A.cosimp.sec U).tower.entry n (by unfold vdeg; omega : j = vdeg i n))

@[simp] lemma projCol_inclCol (n : ℕ) (h : n + j = i) (y) :
    A.projCol U n h (A.inclCol U n h y) = y := by
  rw [projCol_apply, inclCol, AddMonoidHom.comp_apply, cochainUnpack_pack,
    Cx.Tower.eval_entry, Cx.reindex_reindex, Cx.reindex_refl]

lemma projCol_inclCol_ne {m n : ℕ} (hne : m ≠ n) (g : m + k = i) (h : n + j = i) (y) :
    A.projCol U m g (A.inclCol U n h y) = 0 := by
  rw [projCol_apply, inclCol, AddMonoidHom.comp_apply, cochainUnpack_pack,
    Cx.Tower.eval_entry_ne hne, map_zero]

lemma projCol_surjective (n : ℕ) (h : n + j = i) : Surjective (A.projCol U n h) :=
  fun y => ⟨_,A.projCol_inclCol U n h y⟩

@[simp] lemma projCol_reindex (n : ℕ) (g : n + j = i) (h : k = i) (x) :
    A.projCol U n g ((A.cochains U).reindex h x) = A.projCol U n (g.trans h.symm) x := by
  cases h; rfl

/-! ## Differential -/

lemma step_section_d (n : ℕ) (h : i + 1 = j) :
    ((A.step n).sectionCx U).d h = (A.d h).cell U n := rfl

lemma projCol_succ_d {q : ℤ} (n : ℕ) (e : n + k = i) (g : q + 1 = k)
    (h : i + 1 = j) (x) :
    A.projCol U (n+1) (by omega : _ + k = j) ((A.cochains U).d h x) =
      (A.term k).δ U n (A.projCol U n e x) -
        Cx.sign n • (A.d g).cell U (n+1) (A.projCol U (n+1) (by omega) x) := by
  rw [projCol_apply, ← Cx.Hom.comm, Cx.Tower.eval_succ_d, map_sub, map_zsmul,
    Cx.reindex_reindex, Cx.reindex_d]
  rw [← tower_d_f, projCol_apply, Cx.Hom.f_reindex,
    projCol_apply, ← step_section_d, Cx.d_reindex]
  rfl

/-! ## Naturality -/

variable {A U}

variable (A)

variable (U)

/-- Leftmost column. -/
def projZero (i : ℤ) : (A.cochains U).E i →+ (A.term i).Cell U 0 :=
  A.projCol U 0 (by simp)

lemma intoCochains_f_apply (s : (A.sectionCx U).E i) :
    (A.intoCochains U).f i s =
      A.inclCol U 0 (by simp) ((A.term i).aug U s) := by
  apply (A.cochainUnpack_bijective U i).1
  rw [inclCol, AddMonoidHom.comp_apply, cochainUnpack_pack]
  exact Cx.Hom.congr_f (A.cochainUnpack_into U) s

lemma projZero_into (i : ℤ) (s) :
    A.projZero U i ((A.intoCochains U).f i s) = (A.term i).aug U s := by
  rw [projZero, intoCochains_f_apply, projCol_inclCol]

lemma projCol_succ_into (n : ℕ) (h : ((n+1 : ℕ) : ℤ) + j = i) (s) :
    A.projCol U (n+1) h ((A.intoCochains U).f i s) = 0 := by
  rw [intoCochains_f_apply, A.projCol_inclCol_ne U (Nat.succ_ne_zero n)]

lemma intoCochains_f_injective (i : ℤ) : Injective ((A.intoCochains U).f i) :=
  fun _ _ e => (A.term i).aug_injective U (by rw [← projZero_into, ← projZero_into, e])

/-! ## Low columns -/

variable {A} {b : ℤ}

lemma IsGE.cell_subsingleton (ha : A.IsGE b) (U : Sh S) (h : i < b) (n : ℕ) :
    Subsingleton ((A.term i).Cell U n) :=
  (A.term i).cell_subsingleton (fun p => ha p i h) U n

lemma IsGE.projZero_bijective (ha : A.IsGE b) (U : Sh S) :
    Bijective (A.projZero U b) := by
  refine ⟨fun x y e => A.projCol_ext U fun n j h => ?_, A.projCol_surjective U 0 _⟩
  cases n with
  | zero =>
    obtain rfl : j = b := by omega
    exact e
  | succ n => exact (ha.cell_subsingleton U (by omega) _).allEq ..

lemma IsGE.projCol_succ_d_base (ha : A.IsGE b) (U : Sh S) (n : ℕ)
    (e : n + b = i) (h : i + 1 = j) (x) :
    A.projCol U (n+1) (by omega : _ + b = j) ((A.cochains U).d h x) =
      (A.term b).δ U n (A.projCol U n e x) := by
  have hz : A.projCol U (n+1) (by omega : _ + (b-1) = i) x = 0 :=
    (ha.cell_subsingleton U (by omega) _).allEq ..
  rw [A.projCol_succ_d U n e (sub_add_cancel b 1), hz, map_zero, smul_zero, sub_zero]

lemma exists_intoCochains (ha : A.IsGE b) (h : b + 1 = i)
    (y : (A.cochains U).E b) {s}
    (hy : (A.cochains U).d h y = (A.intoCochains U).f i s) :
    ∃ x, (A.intoCochains U).f b x = y ∧ (A.sectionCx U).d h x = s := by
  obtain ⟨x,hx⟩ := ((A.term b).exact_aug U (A.projZero U b y)).mp (by
    rw [projZero, ← ha.projCol_succ_d_base U 0 _ h, hy, projCol_succ_into])
  have e : (A.intoCochains U).f b x = y :=
    (ha.projZero_bijective U).1 ((A.projZero_into U b x).trans hx)
  exact ⟨x,e,A.intoCochains_f_injective U i (by rw [← Cx.Hom.comm, e, hy])⟩

lemma intoCochains_injective_H (ha : A.IsGE b) (U : Sh S) (e : b + 1 = i) :
    Injective ((A.intoCochains U).H i) := by
  refine (Cx.Hom.H_inj_iff ..).mpr fun s _ hs => ?_
  obtain ⟨y,hy⟩ := (Cx.bdry_iff e _).mp hs
  obtain ⟨x,_,hx⟩ := exists_intoCochains U ha e y hy
  exact (Cx.bdry_iff e _).mpr ⟨x,hx⟩

lemma intoCochains_bijective_H (ha : A.IsGE b) (U : Sh S) :
    Bijective ((A.intoCochains U).H b) := by
  refine ⟨intoCochains_injective_H (fun p i h => ha p i (by omega)) U (sub_add_cancel b 1),
    (Cx.Hom.H_surj_iff ..).mpr fun y hy => ?_⟩
  obtain ⟨x,e,hx⟩ := exists_intoCochains U ha rfl y (hy.trans (map_zero _).symm)
  exact ⟨x,hx,by rw [e,sub_self]; exact Cx.bdry_zero⟩

/-! ## Global low cochains -/

end OAI.NumberTheory.Transcendence.CxSh
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_SingleColumns
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Single coefficients in Godement cochains

If the coefficient complex presents an abelian sheaf in one degree
(`CxSh.AsSingle`), the cochains are exactly the abelian cells of that
sheaf, translated **without sign**. In particular:

* `AbSh.asSingle` for `A.single m`, `constantAsSingle` for constant
  complexes with stalk `Cx.single m P`.
* `low0`, `low1`: explicit discontinuous cochains over the whole site.
* `AbSh.constantE1`, `constantE0`, and `cycle_iff_constantE1` etc.:
  shortcuts for constant coefficients.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {S : Site} {T : Site} {K : Type*} [Ring K]
variable {m i j : ℤ} {n : ℕ}
variable {X : CxSh S} {Y : CxSh T} {A : AbSh S} {B : AbSh T}
variable {X' : CxSh S} {A' : AbSh S}
variable {U : Sh S} {V : Sh T} {U' : Sh S}

namespace CxSh

structure AsSingle (X : CxSh S) (m : ℤ) (A : AbSh S) where
  off (p : S.pt) (j : ℤ) (h : j ≠ m) : Subsingleton ((X.stalk p).E j)
  val : (X.term m).Hom A
  lift : A.Hom (X.term m)
  val_lift : val.comp lift = .id _
  lift_val : lift.comp val = .id _

namespace AsSingle

variable (a : X.AsSingle m A)

lemma isGE (a : X.AsSingle m A) : X.IsGE m := fun p j h => a.off p j h.ne

-- Below the edge
lemma subsingleton (a : X.AsSingle m A) (U : Sh S) (h : i < m) :
    Subsingleton ((X.cochains U).E i) :=
  ⟨fun _ _ => X.projCol_ext _ fun _ _ _ => (a.isGE.cell_subsingleton _ (by omega) _).allEq ..⟩

lemma projCol_bijective (a : X.AsSingle m A) (U : Sh S) (h : n + m = i) :
    Bijective (X.projCol U n h) := by
  refine ⟨fun _ _ e => X.projCol_ext U fun k j hj => ?_, X.projCol_surjective U n h⟩
  by_cases g : j = m
  · obtain rfl : k = n := by omega
    subst j
    exact e
  · exact ((X.term j).cell_subsingleton (fun p => a.off p j g) _ _).allEq ..

lemma val_cell_bijective (U : Sh S) (n : ℕ) : Bijective (a.val.cell U n) := by
  apply bijective_iff_has_inverse.mpr
  refine ⟨a.lift.cell U n, ?_, ?_⟩
  · exact fun _ => DFunLike.congr_fun (show (a.lift.cell U n).comp _ = _ from by
      rw [← AbSh.Hom.comp_cell, lift_val, AbSh.Hom.id_cell]) _
  · exact fun _ => DFunLike.congr_fun (show (a.val.cell U n).comp _ = _ from by
      rw [← AbSh.Hom.comp_cell, val_lift, AbSh.Hom.id_cell]) _

def col (U : Sh S) (n : ℕ) (h : n + m = i) :
    (X.cochains U).E i ≃+ A.Cell U n :=
  AddEquiv.ofBijective ((a.val.cell U n).comp (X.projCol U n h))
    ((a.val_cell_bijective U n).comp (a.projCol_bijective U h))

lemma col_apply (n : ℕ) (h : n + m = i) (x : (X.cochains U).E i) :
    a.col U n h x = a.val.cell U n (X.projCol U n h x) := rfl

lemma col_d (n : ℕ) (h : n + m = i) (e : i + 1 = j) (x : (X.cochains U).E i) :
    a.col U (n+1) (by omega) ((X.cochains U).d e x) = A.δ U n (a.col U n h x) := by
  rw [col_apply, a.isGE.projCol_succ_d_base U n h, col_apply, AbSh.Hom.δ_cell]

lemma cycle_iff (n : ℕ) (h : n + m = i) (x : (X.cochains U).E i) :
    (X.cochains U).Cycle x ↔ A.δ U n (a.col U n h x) = 0 := by
  rw [← a.col_d n h rfl, map_eq_zero_iff _ (a.col _ _ _).injective]; rfl

/-! ## Low columns -/

end AsSingle
end CxSh

namespace AbSh

/-- `single` presents the abelian sheaf. -/
def asSingle (A : AbSh S) (m : ℤ) : (A.single m).AsSingle m A where
  off _ _ h := Cx.single.subsingleton h
  val := single.val m A m
  lift := single.mk m A
  val_lift := single.val_mk A
  lift_val := single.mk_val A

/-! ## Constant coefficients -/

end AbSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_AbCohom
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.singleMap_f _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_mat _root_.OAI.NumberTheory.Transcendence.Cell.Cut.val_pull_incl _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_symm_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShift_cl _root_.OAI.NumberTheory.Transcendence.Cell.HShift_reindex _root_.OAI.NumberTheory.Transcendence.Cell.HShift_smul _root_.OAI.NumberTheory.Transcendence.Cell.HShift_symm_smul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_hom_val _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_inv_val _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_hom_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_inv_apply _root_.OAI.NumberTheory.Transcendence.Cell.coneδ_smul _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_fst_act _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_snd_act _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.peelHEquivLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.reindex_HShift _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_cohFiberIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_inCone _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_cohConeIso _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_base _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_arrow _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Coeffs.smulMap_app _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_left _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_right _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_map _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.ZArrow.act_delta
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cohomology of abelian sheaves

`A.HOn U i`, `A.H i`: Godement cohomology (single at 0) on U or
globally, for an abelian sheaf A. Maps of coefficients and domains,
action by scalars. Degree zero as sections.

The cohomology in this file is indexed by ℤ (and vanishes for negative
indices). For shifted and exact-sequence APIs see `AbShift` and `AbLES`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.AbSh
open Function

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L] {σ : K →+* L}
variable {U : Sh S} {V : Sh T} {W : Sh R} {U' : Sh S} {U'' : Sh S}
variable {A : AbSh S} {B : AbSh T} {C : AbSh R} {A' : AbSh S} {A'' : AbSh S}
variable {m i j : ℤ}

abbrev HOn (A : AbSh S) (U : Sh S) (i : ℤ) : AddCommGrpCat :=
  ((A.single 0).cochains U).H i

abbrev H (A : AbSh S) (i : ℤ) : AddCommGrpCat :=
  A.HOn (Sh.const S Unit) i

def resH (A : AbSh S) (k : U'.Hom U) (i : ℤ) : A.HOn U i →+ A.HOn U' i :=
  ((A.single 0).god.res k).H i

@[simp] lemma resH_id (i : ℤ) : A.resH U.sheets.id i = .id _ :=
  Cx.Hom.id_H i

@[simp] lemma resH_smul [A.Scalar K] (k : U'.Hom U) (i : ℤ) (r : K) (x) :
    A.resH k i (r • x) = r • A.resH k i x :=
  ((A.single 0).god.res_linear k).H_smul r x

namespace Arrow

def HOn (f : A.Arrow B) (k : Sh.Piece f.base U V) (i : ℤ) :
    A.HOn U i →+ B.HOn V i :=
  ((f.single 0).onCochains k).H i

def H (f : A.Arrow B) (i : ℤ) : A.H i →+ B.H i :=
  f.HOn (.unit _ _) i

section
variable [A.Scalar K] [B.Scalar L] {f : A.Arrow B}
variable (h : f.Semilinear σ)
include h

lemma Semilinear.HOn_smul (k : Sh.Piece f.base U V) (i : ℤ) (r : K) (x) :
    f.HOn k i (r • x) = σ r • f.HOn k i x :=
  ((h.single 0).onCochains _).H_smul r x

def Semilinear.HOnLinear (k : Sh.Piece f.base U V) (i : ℤ) :
    A.HOn U i →ₛₗ[σ] B.HOn V i :=
  ⟨f.HOn k i, h.HOn_smul k i⟩

@[simp] lemma Semilinear.HOnLinear_apply (k : Sh.Piece f.base U V) (i : ℤ) (x) :
    h.HOnLinear k i x = f.HOn k i x := rfl

lemma Semilinear.H_smul (i : ℤ) (r : K) (x) :
    f.H i (r • x) = σ r • f.H i x :=
  ((h.single 0).onCochains _).H_smul r x

def Semilinear.HLinear (i : ℤ) :
    A.H i →ₛₗ[σ] B.H i :=
  ⟨f.H i, h.H_smul i⟩

@[simp] lemma Semilinear.HLinear_apply (i : ℤ) (x) :
    h.HLinear i x = f.H i x := rfl

end

section
variable [A.Scalar K] [B.Scalar K] {f : A.Arrow B}
variable (h : f.Linear K)
include h

lemma Linear.HOn_smul (k : Sh.Piece f.base U V) (i : ℤ) (r : K) (x) :
    f.HOn k i (r • x) = r • f.HOn k i x :=
  ((h.single 0).onCochains _).H_smul r x

def Linear.HOnLinear (k : Sh.Piece f.base U V) (i : ℤ) :
    A.HOn U i →ₗ[K] B.HOn V i :=
  ⟨f.HOn k i, h.HOn_smul k i⟩

@[simp] lemma Linear.HOnLinear_apply (k : Sh.Piece f.base U V) (i : ℤ) (x) :
    h.HOnLinear k i x = f.HOn k i x := rfl

lemma Linear.H_smul (i : ℤ) (r : K) (x) :
    f.H i (r • x) = r • f.H i x :=
  ((h.single 0).onCochains _).H_smul r x

def Linear.HLinear (i : ℤ) :
    A.H i →ₗ[K] B.H i :=
  ⟨f.H i, h.H_smul i⟩

@[simp] lemma Linear.HLinear_apply (i : ℤ) (x) :
    h.HLinear i x = f.H i x := rfl

end

end Arrow

namespace Hom

def HOn (f : A.Hom A') (U : Sh S) (i : ℤ) : A.HOn U i →+ A'.HOn U i :=
  ((f.single 0).onCochains U).H i

def H (f : A.Hom A') (i : ℤ) : A.H i →+ A'.H i :=
  f.HOn (Sh.const S Unit) i

lemma arrow_HOn (f : A.Hom A') (U : Sh S) (i : ℤ) :
    f.arrow.HOn (.id U) i = f.HOn U i :=
  congrArg (fun u => u.H i) ((f.single 0).onCochains_arrow U)

lemma arrow_H (f : A.Hom A') (i : ℤ) : f.arrow.H i = f.H i :=
  f.arrow_HOn _ i

@[simp] lemma id_HOn (U : Sh S) (i : ℤ) : (id A).HOn U i = .id _ := by
  rw [HOn, single_id, CxSh.Hom.onCochains_id, Cx.Hom.id_H]

@[simp] lemma id_H (i : ℤ) : (id A).H i = .id _ := id_HOn _ i

lemma comp_HOn (g : A'.Hom A'') (f : A.Hom A') (U : Sh S) (i : ℤ) :
    (g.comp f).HOn U i = (g.HOn U i).comp (f.HOn U i) := by
  rw [HOn, single_comp, CxSh.Hom.onCochains_comp, Cx.Hom.comp_H]; rfl

lemma comp_H (g : A'.Hom A'') (f : A.Hom A') (i : ℤ) :
    (g.comp f).H i = (g.H i).comp (f.H i) :=
  comp_HOn g f _ i

@[simp] lemma zero_HOn (U : Sh S) (i : ℤ) : (0 : A.Hom A').HOn U i = 0 := by
  rw [HOn, single_zero, CxSh.Hom.onCochains_zero, Cx.Hom.zero_H]

@[simp] lemma zero_H (i : ℤ) : (0 : A.Hom A').H i = 0 := zero_HOn _ i

lemma add_HOn (f g : A.Hom A') (U : Sh S) (i : ℤ) :
    (f+g).HOn U i = f.HOn U i + g.HOn U i := by
  rw [HOn, single_add, CxSh.Hom.onCochains_add, Cx.Hom.add_H]; rfl

lemma add_H (f g : A.Hom A') (i : ℤ) : (f+g).H i = f.H i + g.H i :=
  add_HOn f g _ i

section
variable [A.Scalar K] [A'.Scalar L] {f : A.Hom A'}
variable (h : f.Semilinear σ)
include h

lemma Semilinear.HOn_smul (U : Sh S) (i : ℤ) (r : K) (x) :
    f.HOn U i (r • x) = σ r • f.HOn U i x :=
  ((h.single 0).onCochains _).H_smul r x

def Semilinear.HOnLinear (U : Sh S) (i : ℤ) :
    A.HOn U i →ₛₗ[σ] A'.HOn U i :=
  ⟨f.HOn U i, h.HOn_smul U i⟩

@[simp] lemma Semilinear.HOnLinear_apply (U : Sh S) (i : ℤ) (x) :
    h.HOnLinear U i x = f.HOn U i x := rfl

lemma Semilinear.H_smul (i : ℤ) (r : K) (x) :
    f.H i (r • x) = σ r • f.H i x :=
  ((h.single 0).onCochains _).H_smul r x

def Semilinear.HLinear (i : ℤ) :
    A.H i →ₛₗ[σ] A'.H i :=
  ⟨f.H i, h.H_smul i⟩

@[simp] lemma Semilinear.HLinear_apply (i : ℤ) (x) :
    h.HLinear i x = f.H i x := rfl

end

section
variable [A.Scalar K] [A'.Scalar K] {f : A.Hom A'}
variable (h : f.Linear K)
include h

lemma Linear.HOn_smul (U : Sh S) (i : ℤ) (r : K) (x) :
    f.HOn U i (r • x) = r • f.HOn U i x :=
  ((h.single 0).onCochains _).H_smul r x

def Linear.HOnLinear (U : Sh S) (i : ℤ) :
    A.HOn U i →ₗ[K] A'.HOn U i :=
  ⟨f.HOn U i, h.HOn_smul U i⟩

@[simp] lemma Linear.HOnLinear_apply (U : Sh S) (i : ℤ) (x) :
    h.HOnLinear U i x = f.HOn U i x := rfl

lemma Linear.H_smul (i : ℤ) (r : K) (x) :
    f.H i (r • x) = r • f.H i x :=
  ((h.single 0).onCochains _).H_smul r x

def Linear.HLinear (i : ℤ) :
    A.H i →ₗ[K] A'.H i :=
  ⟨f.H i, h.H_smul i⟩

@[simp] lemma Linear.HLinear_apply (i : ℤ) (x) :
    h.HLinear i x = f.H i x := rfl

end

end Hom

/-! ## Scalars -/

variable (A)

def smulMap [A.Scalar K] (r : K) : A.Hom A where
  app _ := {
    toFun := (r • ·)
    map_zero' := smul_zero _
    map_add' := smul_add r
  }
  map := A.sheets.map_scalar r

@[simp] lemma smulMap_app [A.Scalar K] (r : K) (p x) :
    (A.smulMap r).app p x = r • x := rfl

lemma single_smulMap [A.Scalar K] (r : K) (m : ℤ) :
    (A.smulMap r).single m = (A.single m).smulMap r := rfl

@[simp] lemma smulMap_HOn [A.Scalar K] (r : K) (U : Sh S) (i : ℤ) (x) :
    (A.smulMap r).HOn U i x = r • x := by
  rw [Hom.HOn, single_smulMap, CxSh.onCochains_smulMap, Cx.smulMap_H_apply]

@[simp] lemma smulMap_H [A.Scalar K] (r : K) (i : ℤ) (x) :
    (A.smulMap r).H i x = r • x :=
  A.smulMap_HOn r _ i x

/-! ## Negative degrees; acyclicity -/

lemma single_H_subsingleton (U : Sh S) (h : i < m) :
    Subsingleton (((A.single m).cochains U).H i) := by
  have := (A.asSingle m).subsingleton U h
  infer_instance

lemma HOn_neg (U : Sh S) (h : i < 0) : Subsingleton (A.HOn U i) :=
  A.single_H_subsingleton U h

lemma H_neg (h : i < 0) : Subsingleton (A.H i) := A.HOn_neg _ h

/-- Positive cohomology vanishes. -/
def AcyclicOn (U : Sh S) : Prop := ∀ i > 0, Subsingleton (A.HOn U i)

abbrev Acyclic := A.AcyclicOn (Sh.const S Unit)

lemma AcyclicOn.subsingleton {A : AbSh S} (ha : A.AcyclicOn U) (h : i ≠ 0) :
    Subsingleton (A.HOn U i) :=
  (lt_or_gt_of_ne h).elim (A.HOn_neg _) (ha _)

/-! ## Sections in a single degree -/

lemma cycle_single_section (U : Sh S) (m : ℤ) (s : ((A.single m).sectionCx U).E m) :
    ((A.single m).sectionCx U).Cycle s := rfl

def singleSections (U : Sh S) (m : ℤ) :
    Cx.single m (A.SectionsOn U) ⟶ₖ (A.single m).sectionCx U :=
  Cx.single.desc ((single.mk m A).onSection U) (fun _ => A.cycle_single_section U m _)

lemma singleSections_f (U : Sh S) (m : ℤ) :
    (A.singleSections U m).f m = ((single.mk m A).onSection U).comp Cx.single.val :=
  Cx.single.desc_f ..

lemma singleSections_bijective (U : Sh S) (m i : ℤ) :
    Bijective ((A.singleSections U m).f i) := by
  by_cases h : i = m
  · subst i
    rw [singleSections_f]
    exact bijective_iff_has_inverse.mpr
      ⟨(Cx.single.mk m).comp ((single.val m A m).onSection U), fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun _ _ _ => (Cx.single.subsingleton h).allEq ..,
      fun _ => ⟨0,CxSh.section_ext fun _ _ => (Cx.single.subsingleton h).allEq ..⟩⟩

variable {A}

lemma Arrow.singleSections (f : A.Arrow B) (k : Sh.Piece f.base U V) (m : ℤ) :
    ((f.single m).onSection k).comp (A.singleSections U m) =
      (B.singleSections V m).comp (Cx.single.map m (f.onSection k)) := by
  refine Cx.single.desc_ext fun s => ?_
  rw [Cx.Hom.comp_f, Cx.Hom.comp_f, singleSections_f, singleSections_f]
  rfl

variable (A)

def sectionClassOn (U : Sh S) (m : ℤ) :
    A.SectionsOn U →+ ((A.single m).cochains U).H m :=
  (((A.single m).intoCochains U).H m).comp
    (((A.singleSections U m).H m).comp
      (Cx.single.HEquiv m _).symm.toAddMonoidHom)

def sectionEquivOn (U : Sh S) (m : ℤ) :
    A.SectionsOn U ≃+ ((A.single m).cochains U).H m :=
  AddEquiv.ofBijective (A.sectionClassOn U m)
    ((CxSh.intoCochains_bijective_H (single.isGE A m) U).comp
      (((A.singleSections U m).qiso_of_bijective (A.singleSections_bijective U m) m).comp
        (Cx.single.HEquiv m _).symm.bijective))

-- `Sh.const` is semireducible.
attribute [local implicit_reducible] Sh.const

def sectionEquiv (m : ℤ) :
    A.Sections ≃+ (A.single m).Rsections.H m :=
  A.sectionEquivOn (Sh.const S Unit) m

def hZeroOn (U : Sh S) : A.SectionsOn U ≃+ A.HOn U 0 :=
  A.sectionEquivOn U 0

def hZero : A.Sections ≃+ A.H 0 :=
  A.hZeroOn (Sh.const S Unit)

lemma sectionEquivOn_apply (U : Sh S) (m : ℤ) (s) :
    A.sectionEquivOn U m s =
      ((A.single m).cochains U).cl
        (((A.single m).intoCochains U).f m ((single.mk m A).onSection U s)) := by
  change ((A.single m).intoCochains U).H m (((A.singleSections U m).H m)
    ((Cx.single.HEquiv m _).symm s)) = _
  rw [Cx.single.HEquiv_symm_apply, Cx.Hom.H_cl _ (by exact rfl),
    singleSections_f, Cx.Hom.H_cl _ (A.cycle_single_section ..)]
  rfl

variable {A}

lemma Arrow.sectionEquivOn (f : A.Arrow B) (k : Sh.Piece f.base U V) (m : ℤ) (s) :
    ((f.single m).onCochains k).H m (A.sectionEquivOn U m s) =
      B.sectionEquivOn V m (f.onSection k s) := by
  rw [sectionEquivOn_apply, sectionEquivOn_apply,
    Cx.Hom.H_cl _ ((A.cycle_single_section ..).map _)]
  exact congrArg _ (Cx.Hom.congr_f ((f.single m).intoCochains k).symm _)

lemma Hom.sectionEquivOn (f : A.Hom A') (U : Sh S) (m : ℤ) (s) :
    ((f.single m).onCochains U).H m (A.sectionEquivOn U m s) =
      A'.sectionEquivOn U m (f.onSection U s) := by
  rw [← CxSh.Hom.onCochains_arrow]
  exact f.arrow.sectionEquivOn (.id U) m s

lemma Hom.sectionEquiv (f : A.Hom A') (m : ℤ) (s) :
    (f.single m).rg.H m (A.sectionEquiv m s) =
      A'.sectionEquiv m (f.onSection (Sh.const S Unit) s) :=
  f.sectionEquivOn (Sh.const S Unit) m s

lemma Hom.HOn_hZeroOn (f : A.Hom A') (U : Sh S) (s) :
    f.HOn U 0 (A.hZeroOn U s) = A'.hZeroOn U (f.onSection U s) :=
  f.sectionEquivOn U 0 s

lemma Hom.H_hZero (f : A.Hom A') (s) :
    f.H 0 (A.hZero s) = A'.hZero (f.onSection (Sh.const S Unit) s) :=
  f.sectionEquiv 0 s

variable (A)

section
variable [A.Scalar K]

@[simp] lemma sectionEquivOn_smul (U : Sh S) (m : ℤ) (r : K) (s) :
    A.sectionEquivOn U m (r • s) = r • A.sectionEquivOn U m s := by
  have h := (A.smulMap r).sectionEquivOn U m s
  rw [single_smulMap, CxSh.onCochains_smulMap, Cx.smulMap_H_apply] at h
  exact h.symm

@[simp] lemma sectionEquiv_smul (m : ℤ) (r : K) (s) :
    A.sectionEquiv m (r • s) = r • A.sectionEquiv m s :=
  A.sectionEquivOn_smul (Sh.const S Unit) m r s

@[simp] lemma hZeroOn_smul (U : Sh S) (r : K) (s) :
    A.hZeroOn U (r • s) = r • A.hZeroOn U s :=
  A.sectionEquivOn_smul U 0 r s

@[simp] lemma hZero_smul (r : K) (s) : A.hZero (r • s) = r • A.hZero s :=
  A.sectionEquiv_smul 0 r s

end
end OAI.NumberTheory.Transcendence.AbSh
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_GodExact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.single_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.hZeroOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.hZero_smul _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.AbSh.resH_id _root_.OAI.NumberTheory.Transcendence.AbSh.resH_smul _root_.OAI.NumberTheory.Transcendence.AbSh.res_id _root_.OAI.NumberTheory.Transcendence.AbSh.res_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquivOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquiv_smul _root_.OAI.NumberTheory.Transcendence.AbSh.single.fromConst_toConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.fromPull_toPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_fromConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_fromPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_mk _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_toConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_toPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_val _root_.OAI.NumberTheory.Transcendence.AbSh.single.mk_val _root_.OAI.NumberTheory.Transcendence.AbSh.single.toConst_fromConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.toPull_fromPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.val_mk _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_H _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_app _root_.OAI.NumberTheory.Transcendence.AbSh.δ_aug _root_.OAI.NumberTheory.Transcendence.AbSh.δ_smul _root_.OAI.NumberTheory.Transcendence.AbSh.δ_δ _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.singleMap_f _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_add _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_mat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_vert _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cut.val_pull_incl _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_symm_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShift_cl _root_.OAI.NumberTheory.Transcendence.Cell.HShift_reindex _root_.OAI.NumberTheory.Transcendence.Cell.HShift_smul _root_.OAI.NumberTheory.Transcendence.Cell.HShift_symm_smul _root_.OAI.NumberTheory.Transcendence.Cell.cohEEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_hom_val _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_inv_val _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_hom_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_inv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_id _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.coneδ_smul _root_.OAI.NumberTheory.Transcendence.Cell.eShift_symm_val _root_.OAI.NumberTheory.Transcendence.Cell.eShift_val _root_.OAI.NumberTheory.Transcendence.Cell.ev_apply _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_fst_act _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_snd_act _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.peelHEquivLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullAdd_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.pull_add _root_.OAI.NumberTheory.Transcendence.Cell.pull_comp _root_.OAI.NumberTheory.Transcendence.Cell.pull_id _root_.OAI.NumberTheory.Transcendence.Cell.pull_neg _root_.OAI.NumberTheory.Transcendence.Cell.pull_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.pull_sub _root_.OAI.NumberTheory.Transcendence.Cell.pull_zero _root_.OAI.NumberTheory.Transcendence.Cell.pull_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.reindex_HShift _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.val_add _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_cohEEquiv_symm _root_.OAI.NumberTheory.Transcendence.Cell.val_cohFiberIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_inCone _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_reindex _root_.OAI.NumberTheory.Transcendence.Cell.val_smul _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.val_sum _root_.OAI.NumberTheory.Transcendence.Cell.val_toFiberCell _root_.OAI.NumberTheory.Transcendence.Cell.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.val_zsmul _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_base _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_arrow _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Coeffs.smulMap_app _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_left _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_right _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_id _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_map _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_obj _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_inclCol _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_reindex _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp' _root_.OAI.NumberTheory.Transcendence.ZArrow.act_delta _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exactness of Godement cohomology

* Preservation of short exact sequences (even degreewise exactness),
  termwise lower bounds, quasi-isomorphisms, low vanishing and low
  quasi-isomorphisms, **without boundedness assumptions**.
* For sections on a sheaf U we can weaken stalk hypotheses to points
  meeting U (e.g. `qiso_onCochains`).

Method: each Godement step is a product on sections, hence preserves
various kinds of exactness; iterate by the stalk property as filtered
colimit of sections. Product totalization is also exact in the needed senses.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {S : Site}

lemma Sh.often_hom (U : Sh S) {p} (x : U p) :
    Site.OftenChart p fun V => Nonempty ((S.yon V).Hom U) := by
  intro V y
  obtain ⟨W,z,i,w,s,hs,_⟩ := U.sheets.exists_good_over y x
  exact ⟨W,z,i,w,⟨⟨s,hs.map⟩⟩⟩

namespace CxSh

variable {A : CxSh S} {B : CxSh S} {C : CxSh S}

section

variable {X : S.pt → Cx} {Y : S.pt → Cx} {Z : S.pt → Cx}

lemma extractEval_bijective' (X : S.pt → Cx) (U : Sh S) (i) :
    Function.Bijective (fun s (x : Σ p, U p) => (extractEval X U x.1 x.2).f i s) :=
  (Equiv.piCurry (fun p (_ : U p) => (X p).E i)).symm.bijective.comp (extractEval_bijective X U i)

lemma extractEval_bijective_H' (X : S.pt → Cx) (U : Sh S) (i) :
    Function.Bijective (fun s (x : Σ p, U p) => (extractEval X U x.1 x.2).H i s) :=
  Cx.pi_bijective_H _ (extractEval_bijective' X U) i

variable (f : ∀ p, X p ⟶ₖ Y p) (g : ∀ p, Y p ⟶ₖ Z p)

lemma extractEval_stageMap (U : Sh S) (p) (x : U p) :
    (extractEval Y U p x).comp ((stageMap 0 f).onSection U) =
      (f p).comp (extractEval X U p x) :=
  congrArg (·.comp ((coind X).sectionEval U p x)) (extract_stageMap f p)

lemma test_coind (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).f i) ((g p).f i)) :
    t.Holds (((stageMap 0 f).onSection U).f i) (((stageMap 0 g).onSection U).f i) :=
  t.of_pi _ _ _ (extractEval_bijective' X U i) (extractEval_bijective' Y U i)
    (extractEval_bijective' Z U i)
    (fun x => (f x.1).f i) (fun x => (g x.1).f i)
    (fun x s => by simpa using Cx.Hom.congr_f (extractEval_stageMap f U x.1 x.2) s)
    (fun x s => by simpa using Cx.Hom.congr_f (extractEval_stageMap g U x.1 x.2) s)
    (fun x => h x.1 x.2)

lemma test_coind_app (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).f i) ((g p).f i)) (p) (x : U p) :
    t.Holds (((stageMap 0 f).app p).f i) (((stageMap 0 g).app p).f i) :=
  Hom.test_of_often _ _ t p i ((U.often_hom x).mono fun V ⟨k⟩ =>
    test_coind f g (S.yon V) t i fun q y => h q (k q y))

lemma test_stageMap_app (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).f i) ((g p).f i)) (n : ℕ) :
    ∀ p, U p → t.Holds (((stageMap n f).app p).f i) (((stageMap n g).app p).f i) := by
  induction n with
  | zero => exact test_coind_app f g U t i h
  | succ n ih => exact test_coind_app (stageMap n f).app (stageMap n g).app U t i ih

lemma test_stageMap (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).f i) ((g p).f i)) (n : ℕ) :
    t.Holds (((stageMap n f).onSection U).f i) (((stageMap n g).onSection U).f i) := by
  cases n with
  | zero => exact test_coind f g U t i h
  | succ n =>
    exact test_coind (stageMap n f).app (stageMap n g).app U t i
      (test_stageMap_app f g U t i h n)

lemma test_H_coind (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).H i) ((g p).H i)) :
    t.Holds (((stageMap 0 f).onSection U).H i) (((stageMap 0 g).onSection U).H i) :=
  t.of_pi _ _ _ (extractEval_bijective_H' X U i) (extractEval_bijective_H' Y U i)
    (extractEval_bijective_H' Z U i)
    (fun x => (f x.1).H i) (fun x => (g x.1).H i)
    (fun x s => by simpa using Cx.Hom.congr_H (extractEval_stageMap f U x.1 x.2) s)
    (fun x s => by simpa using Cx.Hom.congr_H (extractEval_stageMap g U x.1 x.2) s)
    (fun x => h x.1 x.2)

lemma test_H_coind_app (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).H i) ((g p).H i)) (p) (x : U p) :
    t.Holds (((stageMap 0 f).app p).H i) (((stageMap 0 g).app p).H i) :=
  Hom.test_H_of_often _ _ t p i ((U.often_hom x).mono fun V ⟨k⟩ =>
    test_H_coind f g (S.yon V) t i fun q y => h q (k q y))

lemma test_H_stageMap_app (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).H i) ((g p).H i)) (n : ℕ) :
    ∀ p, U p → t.Holds (((stageMap n f).app p).H i) (((stageMap n g).app p).H i) := by
  induction n with
  | zero => exact test_H_coind_app f g U t i h
  | succ n ih => exact test_H_coind_app (stageMap n f).app (stageMap n g).app U t i ih

lemma test_H_stageMap (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).H i) ((g p).H i)) (n : ℕ) :
    t.Holds (((stageMap n f).onSection U).H i) (((stageMap n g).onSection U).H i) := by
  cases n with
  | zero => exact test_H_coind f g U t i h
  | succ n =>
    exact test_H_coind (stageMap n f).app (stageMap n g).app U t i
      (test_H_stageMap_app f g U t i h n)

end

open Cx.Tower (vdeg)
open scoped Cx.Tower

namespace Hom

variable (f : A.Hom B) (g : B.Hom C)

lemma test_step (t : ExactTest) (i)
    (h : ∀ p, t.Holds ((f.app p).f i) ((g.app p).f i)) (n : ℕ) (p) :
    t.Holds (((f.step n).app p).f i) (((g.step n).app p).f i) :=
  test_stageMap_app f.app g.app (Sh.const S Unit) t i (fun q _ => h q) n p ()

lemma test_step_onSection (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f.app p).f i) ((g.app p).f i)) (n : ℕ) :
    t.Holds (((f.step n).onSection U).f i) (((g.step n).onSection U).f i) :=
  test_stageMap f.app g.app U t i h n

lemma test_H_step_onSection (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f.app p).H i) ((g.app p).H i)) (n : ℕ) :
    t.Holds (((f.step n).onSection U).H i) (((g.step n).onSection U).H i) :=
  test_H_stageMap f.app g.app U t i h n

end Hom
end CxSh

namespace Cx.Tower

variable {X : ℕ → Cx} {Y : ℕ → Cx} {Z : ℕ → Cx}
variable {T : Tower X} {U : Tower Y} {V : Tower Z}

lemma eval_family_bijective (T : Tower X) (i) :
    Function.Bijective (fun x : T.tot.E i => fun p => eval p x) :=
  ⟨fun _ _ h => tot_ext (congrFun h), fun x => ⟨T.pack x, funext (eval_pack x)⟩⟩

lemma Hom.test_tot (f : T.Hom U) (g : U.Hom V) (t : ExactTest) (i)
    (h : ∀ p, t.Holds ((f.app p).f (vdeg i p)) ((g.app p).f (vdeg i p))) :
    t.Holds (f.tot.f i) (g.tot.f i) :=
  t.of_pi _ _ _ (T.eval_family_bijective i) (U.eval_family_bijective i)
    (V.eval_family_bijective i) _ _ (fun p => f.eval_tot p) (fun p => g.eval_tot p) h

end Cx.Tower

namespace CxSh
variable {A : CxSh S} {B : CxSh S} {C : CxSh S}

open Cx.Tower (vdeg)
open scoped Cx.Tower

lemma cochainUnpack_qiso (A : CxSh S) (U : Sh S) :
    (A.cochainUnpack U).Qiso :=
  (A.cochainUnpack U).qiso_of_bijective (A.cochainUnpack_bijective U)

namespace Hom
variable (f : A.Hom B) (g : B.Hom C)

set_option maxRecDepth 4000000 in
lemma test_onCochains (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → ∀ j ≤ i, t.Holds ((f.app p).f j) ((g.app p).f j)) :
    t.Holds ((f.onCochains U).f i) ((g.onCochains U).f i) :=
  (t.across _ _ _ (A.cochainUnpack_bijective U i) (B.cochainUnpack_bijective U i)
      (C.cochainUnpack_bijective U i)
      (Cx.Hom.congr_f (f.unpack_onCochains U))
      (Cx.Hom.congr_f (g.unpack_onCochains U))).mpr <|
    (f.cosimp.sec U).tower.test_tot (g.cosimp.sec U).tower t i fun n =>
      f.test_step_onSection g U t _ (fun p x => h p x _ (by 
                                                              exact (@_root_.id (@LE.le Int Int.instLEInt (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg i n) i) (@Decidable.byContradiction (@LE.le Int Int.instLEInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt n)) i) (Int.decLe (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt n)) i) fun (a : Not (@LE.le Int Int.instLEInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt n)) i)) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true) (@_root_.id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))) (@Lean.Omega.Constraint.combine_sat' (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.none Int)) (Lean.Omega.Constraint.mk (@Option.none Int) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))) (@Lean.Omega.Constraint.addInequality_sat (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@Nat.cast Int instNatCastInt n) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) Int.instLEInt (Int.natCast_nonneg n) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (@Nat.cast Int instNatCastInt n) (@Lean.Omega.LinearCombo.coordinate_eval_1 i (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt n)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt n))
    (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt i (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt n)) (@Lean.Omega.Int.lt_of_not_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt n)) i a))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt n)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt n)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt n)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))))
    (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (@Nat.cast Int instNatCastInt n) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (@Nat.cast Int instNatCastInt n) (@Lean.Omega.LinearCombo.coordinate_eval_1 i (@Nat.cast Int instNatCastInt n) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat
    (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (@Lean.Omega.Int.add_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n)
    (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))) (@_root_.id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt n) (@List.nil Int))))))))))))))) n

lemma test_god (t : ExactTest) (i)
    (h : ∀ p j, j ≤ i → t.Holds ((f.app p).f j) ((g.app p).f j)) (p) :
    t.Holds ((f.god.app p).f i) ((g.god.app p).f i) :=
  test_of_chart _ _ t i (fun U => f.test_onCochains g (S.yon U) t i fun q _ => h q) p

lemma unpack_onCochains_H (U : Sh S) (i x) :
    (B.cochainUnpack U).H i ((f.onCochains U).H i x) =
      (f.cosimp.sec U).tot.H i ((A.cochainUnpack U).H i x) := by
  simpa using Cx.Hom.congr_H (f.unpack_onCochains U) x

lemma test_H_onCochains_iff (U : Sh S) (t : ExactTest) (i) :
    t.Holds ((f.onCochains U).H i) ((g.onCochains U).H i) ↔
      t.Holds ((f.cosimp.sec U).tot.H i) ((g.cosimp.sec U).tot.H i) :=
  t.across _ _ _ (A.cochainUnpack_qiso U i) (B.cochainUnpack_qiso U i)
    (C.cochainUnpack_qiso U i)
    (f.unpack_onCochains_H U i) (g.unpack_onCochains_H U i)

end Hom

section

variable (A)

lemma subsingleton_step (i) (h : ∀ p, Subsingleton ((A.stalk p).E i)) (n : ℕ) (p) :
    Subsingleton (((A.step n).stalk p).E i) :=
  (Hom.id A).test_step (.id A) .trivial i h n p

end

namespace IsGE

variable {b : ℤ}

lemma step (h : A.IsGE b) (n : ℕ) : (A.step n).IsGE b :=
  fun p i hi => A.subsingleton_step i (fun q => h q i hi) n p

lemma god (h : A.IsGE b) : A.god.IsGE b :=
  fun p i hi => (Hom.id A).test_god (.id A) .trivial i
    (fun q j hj => h q j (lt_of_le_of_lt hj hi)) p

end IsGE

lemma BoundedBelow.god (h : A.BoundedBelow) : A.god.BoundedBelow :=
  h.imp fun _ => IsGE.god

namespace ShortExact

variable {f : A.Hom B} {g : B.Hom C}

lemma of_local_onCochains (U : Sh S) (h : ∀ p, U p → Cx.ShortExact (f.app p) (g.app p)) :
    Cx.ShortExact (f.onCochains U) (g.onCochains U) where
  inj i := f.test_onCochains g U .inj i (fun p x j _ => (h p x).inj j)
  exact i := f.test_onCochains g U .exact i (fun p x j _ => (h p x).exact j)
  surj i := g.test_onCochains (.id C) U .surj i (fun p x j _ => (h p x).surj j)

lemma onCochains (h : ShortExact f g) (U : Sh S) :
    Cx.ShortExact (f.onCochains U) (g.onCochains U) :=
  of_local_onCochains U fun p _ => h p

end ShortExact
end CxSh
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_AbLES
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_symm_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShift_smul _root_.OAI.NumberTheory.Transcendence.Cell.HShift_symm_smul _root_.OAI.NumberTheory.Transcendence.Cell.coneδ_smul _root_.OAI.NumberTheory.Transcendence.Cell.peelHEquivLinear_apply _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cohomology long exact sequence for abelian sheaves

`AbSh.ShortExact.connOn`, `conn`, `lesOn`, `les`.
Boundary takes the differential of a lift, with positive sign.
It is unchanged under the `AbShift` identification for other
single-degree placements.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.AbSh
open Function

variable {S : Site} {T : Site}
variable {K : Type*} [Ring K] {i j : ℤ}
variable {U : Sh S} {V : Sh T} {U' : Sh S}
variable {A : AbSh S} {B : AbSh S} {C : AbSh S}
variable {f : A.Hom B} {g : B.Hom C}

namespace ShortExact

variable (s : ShortExact f g)

def connOn (U : Sh S) ⦃i j : ℤ⦄ (h : i + 1 = j) : C.HOn U i →+ A.HOn U j :=
  ((s.single 0).onCochains U).δ h

def conn ⦃i j : ℤ⦄ (h : i + 1 = j) : C.H i →+ A.H j :=
  s.connOn _ h

lemma lesOn (U : Sh S) : Cx.LES (f.HOn U) (g.HOn U) (s.connOn U) :=
  ((s.single 0).onCochains U).les

lemma les : Cx.LES f.H g.H s.conn := s.lesOn _

section
variable [A.Scalar K] [B.Scalar K] [C.Scalar K]
variable (hf : f.Linear K) (hg : g.Linear K)
include hf hg

lemma connOn_smul (U : Sh S) (h : i + 1 = j) (r : K) (x) :
    s.connOn U h (r • x) = r • s.connOn U h x :=
  ((s.single 0).onCochains U).δ_smul
    ((hf.single 0).onCochains U) ((hg.single 0).onCochains U) h r x

lemma conn_smul (h : i + 1 = j) (r : K) (x) :
    s.conn h (r • x) = r • s.conn h x :=
  s.connOn_smul hf hg _ h r x

def connOnLinear (U : Sh S) (h : i + 1 = j) : C.HOn U i →ₗ[K] A.HOn U j :=
  ⟨s.connOn U h, s.connOn_smul hf hg U h⟩

def connLinear (h : i + 1 = j) : C.H i →ₗ[K] A.H j :=
  ⟨s.conn h, s.conn_smul hf hg h⟩

@[simp] lemma connOnLinear_apply (U : Sh S) (h : i + 1 = j) (x) :
    s.connOnLinear hf hg U h x = s.connOn U h x := rfl

@[simp] lemma connLinear_apply (h : i + 1 = j) (x) :
    s.connLinear hf hg h x = s.conn h x := rfl

end

/-! ## Naturality -/

/-! ## Single shifts -/

/-! ## Acyclicity -/

include s

lemma surjective_HOn_of_acyclicOn (hA : A.AcyclicOn U) (i : ℤ) :
    Surjective (g.HOn U i) := by
  by_cases hi : i < 0
  · exact fun _ => ⟨0,(C.HOn_neg U hi).allEq ..⟩
  · exact Cx.surj_of_exact_zero ((s.lesOn U).right rfl) (hA _ (by omega))

lemma surjective_onSection_of_acyclicOn (hA : A.AcyclicOn U) :
    Surjective (g.onSection U) := by
  intro t
  obtain ⟨y,e⟩ := s.surjective_HOn_of_acyclicOn hA 0 (C.hZeroOn U t)
  obtain ⟨u,rfl⟩ := (B.hZeroOn U).surjective y
  exact ⟨u,(C.hZeroOn U).injective (by rwa [← g.HOn_hZeroOn])⟩

end ShortExact

/-! ## Isomorphisms -/

/-! ## Low connecting homomorphism -/

attribute [local implicit_reducible] Sh.const

end OAI.NumberTheory.Transcendence.AbSh
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Cohom
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_global _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_global _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cohomology for sheaves of modules

Wrappers around the `AbSh` cohomology API; `M.H i` is `M.ab.H i`.
Use `letI := M.scalar α`, where `α : A →+* R.Sections`, to get a module
structure over `A` (also on `M.HOn U i`).

Maps on cohomology are additive homs by default; see also `HLinear`,
`HOnLinear`. For long exact sequences see `ShortExact`.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace ModSh

variable {S T Z : Site}
variable {R : RingSh S} {P : RingSh T} {Q : RingSh Z}
variable {f : Geom T S} {g : Geom Z T}
variable {φ : RingSh.Map f R P} {ψ : RingSh.Map g P Q}
variable {A B : Type*} [CommRing A] [CommRing B] {σ : A →+* B}
variable {U : Sh S} {U' : Sh S} {U'' : Sh S}
variable {V : Sh T} {V' : Sh T} {W : Sh Z}

section
variable (M : ModSh R)

/-- Module cohomology (over any sheet). -/
abbrev HOn := M.ab.HOn

/-- Module cohomology. -/
abbrev H := M.ab.H

end

variable {M : ModSh R} {M' : ModSh R} {M'' : ModSh R}
variable {N : ModSh P} {N' : ModSh P} {L : ModSh Q}

namespace Hom

def HOn (u : M.Hom M') (U : Sh S) (i : ℤ) : M.HOn U i →+ M'.HOn U i :=
  u.ab.HOn U i

def H (u : M.Hom M') (i : ℤ) : M.H i →+ M'.H i :=
  u.ab.H i

@[simp] lemma id_HOn (U : Sh S) (i : ℤ) : (id M).HOn U i = .id _ :=
  AbSh.Hom.id_HOn U i

@[simp] lemma id_H (i : ℤ) : (id M).H i = .id _ := AbSh.Hom.id_H i

@[simp] lemma zero_HOn (U : Sh S) (i : ℤ) : (0 : M.Hom M').HOn U i = 0 :=
  AbSh.Hom.zero_HOn U i

@[simp] lemma zero_H (i : ℤ) : (0 : M.Hom M').H i = 0 := AbSh.Hom.zero_H i

end Hom

namespace Map

@[implicit_reducible] def arrow (u : Map φ M N) : M.ab.Arrow N.ab :=
  .ofHom f u.ab

end Map

/-! ### Finite direct sums -/

/-! ### Isomorphisms -/

/-! ### Exact sequences -/

end ModSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_Cohomology
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The cohomology sheaves of a complex

`X.cycles i`, `X.H i`, `X.cyclesCl i`; `f.H i` on arrows.
`X.toH U i`: ordinary section-complex cohomology →
sections of the cohomology sheaf.
All defined by the corresponding stalk maps.
-/

section

noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.CxSh

variable {S : Site} {T : Site} {T' : Site}
variable {X : CxSh S} {X' : CxSh S} {X'' : CxSh S}
variable {Y : CxSh T} {Z : CxSh T'}
variable {i : ℤ}
variable {K : Type*} {L : Type*} [Ring K] [Ring L] {σ : K →+* L}

section

variable [X.Scalar K]

@[implicit_reducible]
def cyclesSubmodule (W : Cx) [W.Scalar K] (i : ℤ) : Submodule K (W.E i) where
  __ := W.cycles i
  smul_mem' r _ hx := Cx.Cycle.smul r hx

end

end OAI.NumberTheory.Transcendence.CxSh
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_Rpush
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Derived direct image

`f.Rpush A` is direct image of the Godement complex.
* `u.Rpush` has the same signature as ordinary `u.push`, in particular
  for arrows it is a **base-change arrow**, functorial in commuting
  squares.
* `f.leray A` goes from global cochains of A to global cochains
  of `f.Rpush A`.
* `Geom.composeR f g A` goes from the composite Rpush to iterated Rpush.

Here just definitions, maps, functoriality, identities of chain maps.
The bounded-below quasi-isomorphism statements will follow by acyclicity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace CxSh

namespace Hom
variable {A : CxSh S} {B : CxSh S} {C : CxSh S}
variable {f : A.Hom B} {g : B.Hom C}

lemma Qiso.comp (hg : g.Qiso) (hf : f.Qiso) : (g.comp f).Qiso :=
  fun p => (hg p).comp (hf p)

end Hom

namespace Arrow
variable {A : CxSh S} {B : CxSh T} {C : CxSh R}
variable {u : A.Arrow B} {v : B.Arrow C}

/-- Stalkwise quasi-isomorphism (pullback to target site's side). -/
def Qiso (u : A.Arrow B) : Prop :=
  ∀ p, (u.app p).Qiso

end Arrow

end CxSh

namespace Geom
variable (f : Geom S T) (A : CxSh S)

abbrev Rpush : CxSh T := f.pushCx A.god

abbrev Rcounit : (f.Rpush A).Arrow A.god := f.counitCx A.god

abbrev pushToR : (f.pushCx A).Hom (f.Rpush A) :=
  A.augment.push f

lemma Rcounit_pushToR :
    (f.Rcounit A).comp (f.pushToR A).arrow =
      A.augment.arrow.comp (f.counitCx A) :=
  A.augment.counit_push f

end Geom

namespace CxSh

namespace Arrow

variable {S' : Site} {S'' : Site} {T' : Site} {T'' : Site}
variable {A : CxSh S} {B : CxSh S'} {C : CxSh S''}

/-- Derived direct image over a square (base change). -/
@[implicit_reducible]
def Rpush (u : A.Arrow B) (f : Geom S T) (g : Geom S' T') (i : Geom T' T)
    (h : i.comp g = f.comp u.base) :
    (f.Rpush A).Arrow (g.Rpush B) :=
  u.god.push f g i h

end Arrow

end CxSh

namespace Geom

variable (f : Geom S T) (g : Geom T R)

/-! ### Ordinary adjunction and composition -/

def adjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) : B.Hom (f.pushCx A) :=
  (f.intoPush (.id _) u (h.trans (Geom.id_comp f).symm)).vertical rfl

lemma counit_adjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) :
    (f.counitCx A).comp (f.adjoint u h).arrow = u := by
  rw [adjoint, CxSh.Arrow.arrow_vertical, counit_intoPush]

variable (A : CxSh S)

/-- First counit over g. -/
@[implicit_reducible]
def mid :
    ((g.comp f).pushCx A).Arrow (f.pushCx A) :=
  f.intoPush g ((g.comp f).counitCx A) rfl

end Geom

namespace Geom

variable (f : Geom S T)

/-- A representative of the derived adjoint of an actual arrow. -/
def Radjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) : B.Hom (f.Rpush A) :=
  (f.pushToR A).comp (f.adjoint u h)

lemma Rcounit_Radjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) :
    (f.Rcounit A).comp (f.Radjoint u h).arrow = A.augment.arrow.comp u := by
  rw [Radjoint, CxSh.Hom.comp_arrow, ← CxSh.Arrow.comp_assoc, Rcounit_pushToR,
      CxSh.Arrow.comp_assoc, counit_adjoint]

end Geom
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_RpushExact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exactness of derived pushforward

* Stalk API for ordinary push (also computes Rpush).
* Section and stalk criteria for exactness properties.
* Rpush preserves quasi-isomorphisms, low quasi-isomorphisms, lower
  bounds and short exact sequences.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site}
variable {A : CxSh S} {B : CxSh S} {C : CxSh S}

namespace Geom

open CategoryTheory

variable (f : Geom S T) (A)

lemma pushGermCx (q : T.pt) :
    Site.IsCxGerm (f.pushPre A) (fun U (x : T.ptOver U q) => f.pushCxGerm A x) :=
  fun i => {
    comm := fun j y s => f.pushCxGerm_res A j y i s
    surj := f.pushCxGerm_surj A i
    zero := by
      intro U x s w
      obtain ⟨V,y,j,e,d⟩ := (f.pushCxGerm_eq A x i s 0).mp (w.trans (map_zero _).symm)
      exact ⟨V,y,j,e,d.trans (map_zero _)⟩ }

end Geom

namespace CxSh

namespace Hom

variable (u : A.Hom B) (v : B.Hom C) (f : Geom S T)

def prePush : Cx.NatX (f.pushPre A) (f.pushPre B) where
  app _ := u.onSection _
  naturality _ := rfl

lemma pushGerm_maps (q : T.pt) :
    (f.pushGermCx A q).Maps (f.pushGermCx B q) (u.prePush f) ((u.push f).app q) :=
  fun _ _ => rfl

lemma test_push_of_often (t : ExactTest) (q : T.pt) (i)
    (h : Site.OftenChart q fun U =>
      t.Holds ((u.onSection (f.overSh U)).f i) ((v.onSection (f.overSh U)).f i)) :
    t.Holds (((u.push f).app q).f i) (((v.push f).app q).f i) :=
  ((u.pushGerm_maps f q).term i).test ((v.pushGerm_maps f q).term i) t h

lemma test_push (t : ExactTest) (i)
    (h : ∀ U, t.Holds ((u.onSection (f.overSh U)).f i) ((v.onSection (f.overSh U)).f i))
    (q : T.pt) :
    t.Holds (((u.push f).app q).f i) (((v.push f).app q).f i) :=
  u.test_push_of_often v f t q i (Site.oftenChart_of_forall q h)

end Hom

variable {b : ℤ}

lemma IsGE.pushCx (h : A.IsGE b) (f : Geom S T) :
    (f.pushCx A).IsGE b :=
  fun q i hi => (Hom.id A).test_push (.id _) f .trivial i
    (fun U => h.sectionCx (f.overSh U) i hi) q

lemma BoundedBelow.pushCx (h : A.BoundedBelow) (f : Geom S T) :
    (f.pushCx A).BoundedBelow :=
  h.imp fun _ h => h.pushCx f

lemma BoundedBelow.Rpush (h : A.BoundedBelow) (f : Geom S T) :
    (f.Rpush A).BoundedBelow :=
  h.god.pushCx f

end CxSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_Subcomplex
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.single_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.hZeroOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.hZero_smul _root_.OAI.NumberTheory.Transcendence.AbSh.resH_id _root_.OAI.NumberTheory.Transcendence.AbSh.resH_smul _root_.OAI.NumberTheory.Transcendence.AbSh.res_id _root_.OAI.NumberTheory.Transcendence.AbSh.res_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquivOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquiv_smul _root_.OAI.NumberTheory.Transcendence.AbSh.single.fromConst_toConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.fromPull_toPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_fromConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_fromPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_mk _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_toConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_toPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_val _root_.OAI.NumberTheory.Transcendence.AbSh.single.mk_val _root_.OAI.NumberTheory.Transcendence.AbSh.single.toConst_fromConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.toPull_fromPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.val_mk _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_H _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_app _root_.OAI.NumberTheory.Transcendence.AbSh.δ_aug _root_.OAI.NumberTheory.Transcendence.AbSh.δ_smul _root_.OAI.NumberTheory.Transcendence.AbSh.δ_δ _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.singleMap_f _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_add _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_mat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_vert _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cut.val_pull_incl _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_symm_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShift_cl _root_.OAI.NumberTheory.Transcendence.Cell.HShift_reindex _root_.OAI.NumberTheory.Transcendence.Cell.HShift_smul _root_.OAI.NumberTheory.Transcendence.Cell.HShift_symm_smul _root_.OAI.NumberTheory.Transcendence.Cell.cohEEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_hom_val _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_inv_val _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_hom_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_inv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_id _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.coneδ_smul _root_.OAI.NumberTheory.Transcendence.Cell.eShift_symm_val _root_.OAI.NumberTheory.Transcendence.Cell.eShift_val _root_.OAI.NumberTheory.Transcendence.Cell.ev_apply _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_fst_act _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_snd_act _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.peelHEquivLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullAdd_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.pull_add _root_.OAI.NumberTheory.Transcendence.Cell.pull_comp _root_.OAI.NumberTheory.Transcendence.Cell.pull_id _root_.OAI.NumberTheory.Transcendence.Cell.pull_neg _root_.OAI.NumberTheory.Transcendence.Cell.pull_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.pull_sub _root_.OAI.NumberTheory.Transcendence.Cell.pull_zero _root_.OAI.NumberTheory.Transcendence.Cell.pull_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.reindex_HShift _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.val_add _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_cohEEquiv_symm _root_.OAI.NumberTheory.Transcendence.Cell.val_cohFiberIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_inCone _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_reindex _root_.OAI.NumberTheory.Transcendence.Cell.val_smul _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.val_sum _root_.OAI.NumberTheory.Transcendence.Cell.val_toFiberCell _root_.OAI.NumberTheory.Transcendence.Cell.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.val_zsmul _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.comp_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_base _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.id_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.arrow_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_arrow _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_move _root_.OAI.NumberTheory.Transcendence.Coeffs.map_id _root_.OAI.NumberTheory.Transcendence.Coeffs.smulMap_app _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_left _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_right _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_id _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_map _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_obj _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_inclCol _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_reindex _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp' _root_.OAI.NumberTheory.Transcendence.ZArrow.act_delta _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Subcomplexes of complexes of sheaves

`CxSh.Subcomplex` amounts to a family of subcomplexes at stalks that
is open (defines a subsheaf) in each degree.

`A.cx`, `A.quot`, `A.ι`, `A.π`, `A.shortExact`. `A.Stable R` if stable under scalar.
`A.lift`, `A.desc` (and `liftArrow`, `descArrow`).
`f.MapsTo A B`; `f.restrict`, `f.mapQuot`; all as on stalks.
`f.ker`, `f.range`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

open Function

variable {S : Site} {T : Site} {V : Site}
variable {X : CxSh S} {Y : CxSh S} {Z : CxSh S} {U : CxSh T} {W : CxSh V}
variable {K L : Type*} [Ring K] [Ring L]

structure Subcomplex (X : CxSh S) where
  stalk (p : S.pt) : (X.stalk p).Subcomplex
  isOpen (i : ℤ) : (X.term i).IsOpenSub (fun p => stalk p i)

namespace Subcomplex

instance instCoeFunForallSubcomplexStalk : CoeFun X.Subcomplex (fun _ => ∀ p, (X.stalk p).Subcomplex) := ⟨stalk⟩


lemma stalk_injective : Injective (stalk (X := X)) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {A B : X.Subcomplex} (h : ∀ p, A p = B p) : A = B :=
  stalk_injective (funext h)

instance instPartialOrder : PartialOrder X.Subcomplex := PartialOrder.lift stalk stalk_injective

variable (A : X.Subcomplex)

@[implicit_reducible] def cx : CxSh S where
  stalk p := (A p).cx
  sheets i := ((X.term i).sub _ (A.isOpen i)).sheets
  additive i := ((X.term i).sub _ (A.isOpen i)).additive
  d_map h := ((X.d h).restrict (A.isOpen _) (A.isOpen _) (fun p _ => (A p).d_mem h)).map

@[implicit_reducible] def quot : CxSh S where
  stalk p := (A p).quot
  sheets i := ((X.term i).quot _ (A.isOpen i)).sheets
  additive i := ((X.term i).quot _ (A.isOpen i)).additive
  d_map h := ((X.d h).mapQuot (A.isOpen _) (A.isOpen _) (fun p _ => (A p).d_mem h)).map

def ι : A.cx.Hom X :=
  ⟨fun p => (A p).ι, fun i => ((X.term i).subtype _ (A.isOpen i)).map⟩

def π : X.Hom A.quot :=
  ⟨fun p => (A p).π, fun i => ((X.term i).mkQ _ (A.isOpen i)).map⟩

class Stable (A : X.Subcomplex) (K : Type*) [Ring K] [X.Scalar K] : Prop where
  stalk (p : S.pt) : (A p).Stable K

attribute [instance] Stable.stalk

section

variable [X.Scalar K] [A.Stable K]

instance scalarCx : A.cx.Scalar K where
  scalar p := inferInstanceAs ((A p).cx.Scalar K)
  map i r := (((X.smulMap r).term i).restrict (A.isOpen i) (A.isOpen i)
    (fun p _ => (A p).smul_mem r)).map

instance scalarQuot : A.quot.Scalar K where
  scalar p := inferInstanceAs ((A p).quot.Scalar K)
  map i r := (((X.smulMap r).term i).mapQuot (A.isOpen i) (A.isOpen i)
    (fun p _ => (A p).smul_mem r)).map

@[simp] lemma linear_ι : A.ι.Linear K := fun p => (A p).linear_ι
@[simp] lemma linear_π : A.π.Linear K := fun p => (A p).linear_π

end

/-! ## Lifting and descending -/


def lift (f : Y.Hom X) (h : ∀ p i x, (f.app p).f i x ∈ A p i) : Y.Hom A.cx where
  app p := (A p).lift _ (h p)
  map i := ((f.term i).liftSub (A.isOpen i) (fun p => h p i)).map

@[implicit_reducible]
def liftArrow (f : U.Arrow X) (h : ∀ p i x, (f.app p).f i x ∈ A p i) : U.Arrow A.cx where
  base := f.base
  app p := (A p).lift _ (h p)
  map i := ((f.term i).liftSub (A.isOpen i) (fun p => h p i)).map

def desc (f : X.Hom Y) (h : ∀ p i, ∀ x ∈ A p i, (f.app p).f i x = 0) : A.quot.Hom Y where
  app p := (A p).desc _ (h p)
  map i := ((f.term i).liftQ (A.isOpen i) (fun p _ => h p i _)).map

@[implicit_reducible]
def descArrow (f : X.Arrow U)
    (h : ∀ p i, ∀ x ∈ A (f.base p) i, (f.app p).f i x = 0) : A.quot.Arrow U where
  base := f.base
  app p := (A _).desc _ (h p)
  map i := ((f.term i).liftQ (A.isOpen i) (fun p _ => h p i _)).map

@[simp] lemma ι_lift (f : Y.Hom X) (h) : A.ι.comp (A.lift f h) = f := rfl
@[simp] lemma desc_π (f : X.Hom Y) (h) : (A.desc f h).comp A.π = f := rfl

@[simp] lemma ι_liftArrow (f : U.Arrow X) (h) : A.ι.arrow.comp (A.liftArrow f h) = f :=
  Arrow.ext (Geom.comp_id _) fun _ => .refl _

@[simp] lemma descArrow_π (f : X.Arrow U) (h) : (A.descArrow f h).comp A.π.arrow = f :=
  Arrow.ext (Geom.id_comp _) fun _ => .refl _

end Subcomplex

/-! ## Restriction -/

namespace Arrow

def MapsTo (f : X.Arrow U) (A : X.Subcomplex) (B : U.Subcomplex) : Prop :=
  ∀ p, (f.app p).MapsTo (A (f.base p)) (B p)

variable {A : X.Subcomplex} {B : U.Subcomplex} {C : W.Subcomplex}

@[implicit_reducible]
def restrict (f : X.Arrow U) (m : f.MapsTo A B) : A.cx.Arrow B.cx where
  base := f.base
  app p := (f.app p).restrict (m p)
  map i := ((f.term i).restrict (A.isOpen i) (B.isOpen i) (fun p _ hx => m p hx)).map

@[implicit_reducible]
def mapQuot (f : X.Arrow U) (m : f.MapsTo A B) : A.quot.Arrow B.quot where
  base := f.base
  app p := (f.app p).mapQuot (m p)
  map i := ((f.term i).mapQuot (A.isOpen i) (B.isOpen i) (fun p _ hx => m p hx)).map

@[simp] lemma ι_restrict (f : X.Arrow U) (m : f.MapsTo A B) :
    B.ι.arrow.comp (f.restrict m) = f.comp A.ι.arrow :=
  ext ((Geom.comp_id f.base).trans (Geom.id_comp _).symm) fun _ => .refl _

@[simp] lemma mapQuot_π (f : X.Arrow U) (m : f.MapsTo A B) :
    (f.mapQuot m).comp A.π.arrow = B.π.arrow.comp f :=
  ext ((Geom.id_comp f.base).trans (Geom.comp_id _).symm) fun _ => .refl _

@[simp] lemma mapsTo_id {A' : X.Subcomplex} : (id X).MapsTo A A' ↔ A ≤ A' := Iff.rfl

@[simp] lemma restrict_id : (id X).restrict (mapsTo_id.mpr (le_refl A)) = id _ := rfl

end Arrow

namespace Hom

def MapsTo (f : X.Hom Y) (A : X.Subcomplex) (B : Y.Subcomplex) : Prop :=
  ∀ p, (f.app p).MapsTo (A p) (B p)

variable {A : X.Subcomplex} {B : Y.Subcomplex} {C : Z.Subcomplex}

def restrict (f : X.Hom Y) (m : f.MapsTo A B) : A.cx.Hom B.cx where
  app p := (f.app p).restrict (m p)
  map i := ((f.term i).restrict (A.isOpen i) (B.isOpen i) (fun p _ hx => m p hx)).map

def mapQuot (f : X.Hom Y) (m : f.MapsTo A B) : A.quot.Hom B.quot where
  app p := (f.app p).mapQuot (m p)
  map i := ((f.term i).mapQuot (A.isOpen i) (B.isOpen i) (fun p _ hx => m p hx)).map

@[simp] lemma ι_restrict (f : X.Hom Y) (m : f.MapsTo A B) :
    B.ι.comp (f.restrict m) = f.comp A.ι := rfl

@[simp] lemma mapQuot_π (f : X.Hom Y) (m : f.MapsTo A B) :
    (f.mapQuot m).comp A.π = B.π.comp f := rfl

@[simp] lemma mapsTo_id {A' : X.Subcomplex} : (id X).MapsTo A A' ↔ A ≤ A' := Iff.rfl

@[simp] lemma restrict_id : (id X).restrict (mapsTo_id.mpr (le_refl A)) = id _ := rfl

end Hom

namespace Subcomplex

variable {A A' A'' : X.Subcomplex}

def inclusion (h : A ≤ A') : A.cx.Hom A'.cx :=
  (Hom.id X).restrict (Hom.mapsTo_id.mpr h)

def projection (h : A ≤ A') : A.quot.Hom A'.quot :=
  (Hom.id X).mapQuot (Hom.mapsTo_id.mpr h)

@[simp] lemma ι_inclusion (h : A ≤ A') : A'.ι.comp (inclusion h) = A.ι := rfl
@[simp] lemma projection_π (h : A ≤ A') : (projection h).comp A.π = A'.π := rfl

@[simp] lemma inclusion_refl : inclusion (le_refl A) = Hom.id _ := rfl

@[simp] lemma inclusion_comp (h : A ≤ A') (h' : A' ≤ A'') :
    (inclusion h').comp (inclusion h) = inclusion (h.trans h') := rfl

def pull (A : X.Subcomplex) (f : Geom T S) : (f.pullCx X).Subcomplex :=
  ⟨fun p => A (f p), fun i => (A.isOpen i).pull f⟩

@[simp] lemma pull_stalk (A : X.Subcomplex) (f : Geom T S) (p) : A.pull f p = A (f p) := rfl

def map (A : X.Subcomplex) (f : X.Hom Y) : Y.Subcomplex :=
  ⟨fun p => (A p).map (f.app p), fun i => (A.isOpen i).image (f.map i)⟩

def comap (B : Y.Subcomplex) (f : X.Hom Y) : X.Subcomplex :=
  ⟨fun p => (B p).comap (f.app p), fun i => (B.isOpen i).preimage (f.map i)⟩

@[simp] lemma map_stalk (A : X.Subcomplex) (f : X.Hom Y) (p) :
    A.map f p = (A p).map (f.app p) := rfl

@[simp] lemma comap_stalk (B : Y.Subcomplex) (f : X.Hom Y) (p) :
    B.comap f p = (B p).comap (f.app p) := rfl

end Subcomplex

namespace Hom

variable (f : X.Hom Y)

def ker : X.Subcomplex :=
  ⟨fun p => (f.app p).ker, fun i => (f.term i).kernel_open⟩

def range : Y.Subcomplex :=
  ⟨fun p => (f.app p).range, fun i => (f.term i).range_open⟩

@[simp] lemma ker_stalk (p) : f.ker p = (f.app p).ker := rfl
@[simp] lemma range_stalk (p) : f.range p = (f.app p).range := rfl

@[simp] lemma comp_ker : f.comp f.ker.ι = 0 :=
  ext fun p => (f.app p).comp_ker

@[simp] lemma range_comp : f.range.π.comp f = 0 := by
  ext p i x
  exact ((f.app p).range.π_eq_zero _).mpr ⟨x, rfl⟩

end Hom

end OAI.NumberTheory.Transcendence.CxSh
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Devissage
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dévissage of complexes of sheaves

* For `P : Cx.MapDevissage σ`, one can check `P.good` after derived
  sections on the arrows of terms (if bounded) or of cohomology sheaves
  (if cohomologically bounded).
* Corollaries for finiteness of cohomology and (flat) base change.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function


universe s t u v

variable {S : Site.{s}} {T : Site.{t}}
variable {X Y Z : CxSh.{s,u} S} {X' Y' Z' : CxSh.{t,v} T}

open CxSh

variable {A B : Type*} [CommRing A] [CommRing B] {σ : A →+* B}

/-! ### Finiteness -/

namespace AbSh

/-- Finiteness of cohomology of an abelian sheaf. -/
abbrev IsHFinite (A : Type*) [CommRing A] (F : AbSh S) [F.Scalar A] : Prop :=
  (F.single 0).Rsections.IsHFinite A

end AbSh

/-! ### Ordinary base change -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_GodData
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.single_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.hZeroOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.hZero_smul _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.AbSh.resH_id _root_.OAI.NumberTheory.Transcendence.AbSh.resH_smul _root_.OAI.NumberTheory.Transcendence.AbSh.res_id _root_.OAI.NumberTheory.Transcendence.AbSh.res_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquivOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquiv_smul _root_.OAI.NumberTheory.Transcendence.AbSh.single.fromConst_toConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.fromPull_toPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_fromConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_fromPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_mk _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_toConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_toPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_val _root_.OAI.NumberTheory.Transcendence.AbSh.single.mk_val _root_.OAI.NumberTheory.Transcendence.AbSh.single.toConst_fromConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.toPull_fromPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.val_mk _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_H _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_app _root_.OAI.NumberTheory.Transcendence.AbSh.δ_aug _root_.OAI.NumberTheory.Transcendence.AbSh.δ_smul _root_.OAI.NumberTheory.Transcendence.AbSh.δ_δ _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.singleMap_f _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_add _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_mat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_vert _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cut.val_pull_incl _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_symm_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShift_cl _root_.OAI.NumberTheory.Transcendence.Cell.HShift_reindex _root_.OAI.NumberTheory.Transcendence.Cell.HShift_smul _root_.OAI.NumberTheory.Transcendence.Cell.HShift_symm_smul _root_.OAI.NumberTheory.Transcendence.Cell.cohEEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_hom_val _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_inv_val _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_hom_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_inv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_id _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.coneδ_smul _root_.OAI.NumberTheory.Transcendence.Cell.eShift_symm_val _root_.OAI.NumberTheory.Transcendence.Cell.eShift_val _root_.OAI.NumberTheory.Transcendence.Cell.ev_apply _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_fst_act _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_snd_act _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.peelHEquivLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullAdd_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.pull_add _root_.OAI.NumberTheory.Transcendence.Cell.pull_comp _root_.OAI.NumberTheory.Transcendence.Cell.pull_id _root_.OAI.NumberTheory.Transcendence.Cell.pull_neg _root_.OAI.NumberTheory.Transcendence.Cell.pull_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.pull_sub _root_.OAI.NumberTheory.Transcendence.Cell.pull_zero _root_.OAI.NumberTheory.Transcendence.Cell.pull_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.reindex_HShift _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.val_add _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_cohEEquiv_symm _root_.OAI.NumberTheory.Transcendence.Cell.val_cohFiberIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_inCone _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_reindex _root_.OAI.NumberTheory.Transcendence.Cell.val_smul _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.val_sum _root_.OAI.NumberTheory.Transcendence.Cell.val_toFiberCell _root_.OAI.NumberTheory.Transcendence.Cell.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.val_zsmul _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.comp_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_base _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.id_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.arrow_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_arrow _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Coeffs.map_id _root_.OAI.NumberTheory.Transcendence.Coeffs.smulMap_app _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_left _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_right _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_id _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_map _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_obj _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.comap_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.descArrow_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.map_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.pull_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_liftArrow _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_inclCol _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_reindex _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp' _root_.OAI.NumberTheory.Transcendence.ZArrow.act_delta _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Product data for a Godement cochain

`A.dataEval U p x i` extracts data from degree `i` cochains on `U` at
one point `p, x`. `A.dataEval_bijective` says they are freely assignable.
This presentation is natural with respect to all arrows and pieces.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

open Cx.Tower (vdeg)
open scoped Cx.Tower

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]
variable (A : CxSh S)

/-- Product of entries at one point: entry 0 in the stalk of A,
entry n+1 in the stalk of step n. -/
@[implicit_reducible]
def godData (i : ℤ) (p : S.pt) : AddCommGrpCat :=
  AddCommGrpCat.of ((A.stalk p).E i ×
    (∀ n : ℕ, ((A.step n).stalk p).E (vdeg i (n+1))))

variable {A} {p : S.pt} {i : ℤ}

def dataHead : A.godData i p →+ (A.stalk p).E i :=
  AddMonoidHom.fst _ _

def dataTail (n : ℕ) :
    A.godData i p →+ ((A.step n).stalk p).E (vdeg i (n+1)) :=
  (Pi.evalAddMonoidHom _ n).comp (AddMonoidHom.snd _ _)

def mkData (A : CxSh S) (x : (A.stalk p).E i)
    (y : ∀ n, ((A.step n).stalk p).E (vdeg i (n+1))) :
    A.godData i p := (x, y)

@[simp] lemma dataHead_mkData (x : (A.stalk p).E i) (y) :
    dataHead (A.mkData x y) = x := rfl

@[simp] lemma dataTail_mkData (x : (A.stalk p).E i) (y) (n) :
    dataTail n (A.mkData x y) = y n := rfl

lemma data_ext {z w : A.godData i p} (h : dataHead z = dataHead w)
    (k : ∀ n, dataTail n z = dataTail n w) : z = w :=
  Prod.ext h (funext k)

def mkDataAdd (A : CxSh S) {D : Type*} [AddCommGroup D]
    (x : D →+ (A.stalk p).E i)
    (y : ∀ n, D →+ ((A.step n).stalk p).E (vdeg i (n+1))) :
    D →+ A.godData i p :=
  x.prod (AddMonoidHom.pi y)

instance (priority := low) instModuleCarrierGodDataOfScalar [A.Scalar K] : Module K (A.godData i p) :=
  (inferInstance : Module K ((A.stalk p).E i ×
    (∀ n : ℕ, ((A.step n).stalk p).E (vdeg i (n+1)))))

@[simp] lemma dataHead_scalar [A.Scalar K] (r : K) (z : A.godData i p) :
    dataHead (r • z) = r • dataHead z := rfl

@[simp] lemma dataTail_scalar [A.Scalar K] (n) (r : K) (z : A.godData i p) :
    dataTail n (r • z) = r • dataTail n z := rfl

section
variable (A)

/-- Extract at a positive step. -/
def extractNext (n : ℕ) (p : S.pt) :
    (A.step (n+1)).stalk p ⟶ₖ (A.step n).stalk p :=
  extract (A.step n).stalk p

def extractEvalNext (n : ℕ) (U : Sh S) (p : S.pt) (x : U p) :
    (A.step (n+1)).sectionCx U ⟶ₖ (A.step n).stalk p :=
  (A.extractNext n p).comp ((A.step (n+1)).sectionEval U p x)

lemma extractEvalNext_bijective (n : ℕ) (U : Sh S) (i : ℤ) :
    Function.Bijective (fun s p x => (A.extractEvalNext n U p x).f i s) :=
  extractEval_bijective (A.step n).stalk U i

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def dataOfTot (p : S.pt) (i : ℤ) :
    (A.cosimp.stalk p).tot.E i →+ A.godData i p :=
  A.mkDataAdd
    (((A.stalk p).reindex (by 
                                exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@id (@Eq Int (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg i (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) i) (@Decidable.byContradiction (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i) (Int.instDecidableEq (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i) fun (a : Not (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i)) ↦ @Or.elim (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i) (@LT.lt Int Int.instLTInt i (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))) False (@Int.lt_or_gt_of_ne (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i a) (fun (h₁ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk
    (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) Int.instLEInt (@Int.sub_nonneg_of_le i (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i h₁)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate
    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.nil Int))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.nil Int)))
    (@id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))))))))) fun (h₂ : @LT.lt Int Int.instLTInt i (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i
    (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt i (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) h₂)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))
    (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.nil Int))) (@id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.add_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.nil Int))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))))))))))))).comp
      (((extract A.stalk p).f _).comp (Cx.Tower.eval 0)))
    (fun n => ((A.extractNext n p).f _).comp (Cx.Tower.eval (n+1)))

lemma dataTail_ofTot (n : ℕ) (z : (A.cosimp.stalk p).tot.E i) :
    dataTail n (A.dataOfTot p i z) =
      (A.extractNext n p).f _ (Cx.Tower.eval (n+1) z) := rfl

def dataExtract (p : S.pt) (i : ℤ) : (A.god.stalk p).E i →+ A.godData i p :=
  (A.dataOfTot p i).comp ((A.godProj p).f i)

def dataEval (U : Sh S) (p : S.pt) (x : U p) (i : ℤ) :
    (A.cochains U).E i →+ A.godData i p :=
  (A.dataExtract p i).comp ((A.god.sectionEval U p x).f i)

variable {U : Sh S}

lemma dataTail_eval (n : ℕ) (x : U p) (s : (A.cochains U).E i) :
    dataTail n (A.dataEval U p x i s) =
      (A.extractEvalNext n U p x).f _ (Cx.Tower.eval (n+1) ((A.cochainUnpack U).f i s)) :=
  rfl

end

namespace Arrow
variable {B : CxSh T} {C : CxSh R}
variable (u : A.Arrow B)

lemma extractNext (n : ℕ) (q : T.pt) :
    (B.extractNext n q).comp ((u.step (n+1)).app q) =
      ((u.step n).app q).comp (A.extractNext n (u.base q)) :=
  (u.step n).extract_sky q

def dataMap (q : T.pt) (i : ℤ) : A.godData i (u.base q) →+ B.godData i q :=
  B.mkDataAdd
    (((u.app q).f i).comp dataHead)
    (fun n => (((u.step n).app q).f _).comp (dataTail n))

variable {q : T.pt}

@[simp] lemma dataHead_map (z : A.godData i (u.base q)) :
    dataHead (u.dataMap q i z) = (u.app q).f i (dataHead z) :=
  rfl

@[simp] lemma dataTail_map (n : ℕ) (z : A.godData i (u.base q)) :
    dataTail n (u.dataMap q i z) = ((u.step n).app q).f _ (dataTail (p := u.base q) n z) :=
  rfl

end Arrow

namespace Hom
variable {B : CxSh S} (u : A.Hom B)

def dataMap (p : S.pt) (i : ℤ) : A.godData i p →+ B.godData i p :=
  B.mkDataAdd
    (((u.app p).f i).comp dataHead)
    (fun n => (((u.step n).app p).f _).comp (dataTail n))

@[simp] lemma dataHead_map (z : A.godData i p) :
    dataHead (u.dataMap p i z) = (u.app p).f i (dataHead z) :=
  rfl

@[simp] lemma dataTail_map (n : ℕ) (z : A.godData i p) :
    dataTail n (u.dataMap p i z) = ((u.step n).app p).f _ (dataTail n z) :=
  rfl

end Hom
end OAI.NumberTheory.Transcendence.CxSh
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_Fiber
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fiber of a map of complexes of sheaves

Uses `Cx.fiber` on stalks, with product sheet structure. Its complex
of sections identifies with the fiber of the map on sections.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

variable {S : Site} {A : CxSh S} {B : CxSh S} {A' : CxSh S} {B' : CxSh S}
variable {i : ℤ}

@[implicit_reducible]
def fiber (u : A.Hom B) : CxSh S where
  stalk p := Cx.fiber (u.app p)
  sheets i := (A.sheets i).prod (B.sheets (i-1))
  additive i := inferInstanceAs (((A.sheets i).prod (B.sheets _)).Additive)
  d_map {i j} h _ _ hs := ⟨A.d_map h hs.1,
    (B.map_reindex (show i = j-1 by omega) (u.map i hs.1)).sub
      (B.d_map (by omega) hs.2)⟩

end OAI.NumberTheory.Transcendence.CxSh
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_GodAug
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Godement augmentation

* The augmentation is a quasi-isomorphism for bounded below complexes.
* On any domain, in the lowest degree it gives isomorphism
  from sections cohomology to hypercohomology (and injective in next degree).
* Also: tower stalk comparison whenever finite diagonal.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site}

namespace CxSh

namespace Tower

open Cx.Tower (vdeg)
open scoped Cx.Tower

variable {X : ℕ → CxSh S} (T : Tower X)

lemma proj_injective_local (p : S.pt) (i : ℤ)
    (h : Site.OftenChart p fun U =>
      ∃ N : ℕ, ∀ n ≥ N, ∀ q, S.ptOver U q → Subsingleton (((X n).stalk q).E (vdeg i n))) :
    Function.Injective ((T.proj p).f i) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨U,x,s,rfl,N,hN⟩ := (T.tot.chartGerm p i).surj_often h a
  let z := fun q (y : S.ptOver U q) => (T.tot.chartEval y).f i s
  have hz : (T.tot.sheets i).Good z := (T.tot.map_sectionEval s).good
  let P := fun n q y => (T.component i n).app q (z q y) = 0
  have hh (n : Fin N) : Site.Near x (P n) := by
    refine ((X n).sheets _).local_eq ((T.component i n).map hz) (Sheets.good_zero _ U) x ?_
    change Cx.Tower.eval n.val ((T.proj p).f i ((T.tot.chartEval x).f i s)) = 0
    rw [ha, map_zero]
  obtain ⟨V,y,j,w,d⟩ := Site.Near.all hh
  change z p x = 0
  rw [← w]
  refine T.good_ext_proj (hz.res j) (Sheets.good_zero _ V)
    (fun q v => ?_) p y
  rw [Pi.zero_apply, Pi.zero_apply, map_zero]
  refine Cx.Tower.tot_ext fun n => ?_
  rw [map_zero]
  rcases lt_or_ge n N with e|e
  · exact d q v ⟨n,e⟩
  · exact (hN n e q (S.map j q v)).elim ..

lemma lift_finite (p : S.pt) (i : ℤ) (a : (T.stalk p).tot.E i)
    (N : ℕ) (ha : ∀ n ≥ N, Cx.Tower.eval n a = 0) :
    ∃ b, (T.proj p).f i b = a := by
  choose U x s hs using (fun n : Fin N => (X n).chartEval_surj _ (Cx.Tower.eval n a))
  obtain ⟨V,y,j,w⟩ := S.refine_family x
  have lift (n : ℕ) :
      ∃ t, ((X n).chartEval y).f _ t = Cx.Tower.eval n a := by
    rcases lt_or_ge n N with h|h
    · let k : Fin N := ⟨n,h⟩
      change ∃ t, ((X k).chartEval y).f _ t = Cx.Tower.eval k.val a
      exact ⟨((X k).chartRes (j k)).f _ (s k), by rw [chartEval_res, w, hs]⟩
    · exact ⟨0, by rw [map_zero, ha n h]⟩
  choose t ht using lift
  exact ⟨(T.germ y).f i ((T.sec _).pack t), Cx.Tower.tot_ext ht⟩

lemma proj_bijective_local (p : S.pt) (i : ℤ)
    (h : Site.OftenChart p fun U =>
      ∃ N : ℕ, ∀ n ≥ N, ∀ q, S.ptOver U q → Subsingleton (((X n).stalk q).E (vdeg i n))) :
    Function.Bijective ((T.proj p).f i) := by
  refine ⟨T.proj_injective_local p i h, fun a => ?_⟩
  obtain ⟨U,⟨x⟩⟩ := S.inhabited p
  obtain ⟨V,y,_,_,N,hN⟩ := h U x
  exact T.lift_finite p i a N (fun n hn => (hN n hn p y).elim ..)

end Tower

variable (A : CxSh S)

/-- Extra codegeneracy on the semicosimplicial stalk complex. -/
def godExtra (p : S.pt) :
    (A.cosimp.stalk p).Extra (A.coact.app p) where
  r := extract A.stalk p
  s n := A.extractNext n p
  retract := extract_coact p
  s_zero n := by
    change (A.extractNext n p).comp ((A.coface 0).app p) = _
    rw [A.coface_zero]
    exact extract_coact (A := A.step n) p
  s_one := A.coact.extract_sky p
  s_succ i := (A.coface i).extract_sky p

lemma qiso_proj_augment (p : S.pt) :
    ((A.godProj p).comp (A.augment.app p)).Qiso := by
  rw [godProj_augment]
  exact (A.godExtra p).qiso_aug _

end CxSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_SkySplit
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.hZeroOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.hZero_smul _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.AbSh.resH_id _root_.OAI.NumberTheory.Transcendence.AbSh.resH_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquivOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquiv_smul _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_H _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_vert _root_.OAI.NumberTheory.Transcendence.Cell.shift_d _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.val_cohFiberIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_toFiberCell _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.comap_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.descArrow_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.map_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.pull_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_liftArrow _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_inclCol _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_reindex _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Godement-acyclic sheaves

Sky-split = admits a splitting of the coaction, i.e. a retract of
a product of skyscrapers. These are acyclic on every object.
Also Leray quasi-isomorphism, idempotence on cohomology,
compatibility with composition and adjunction.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site}

namespace AbSh

/-- Acyclic for sections over U, tested on the explicit
Godement resolution. -/
def ExactOn (A : AbSh S) (U : Sh S) : Prop :=
  ∀ n, Function.Exact (A.δ U n) (A.δ U (n+1))

def SkySplit (A : AbSh S) : Prop :=
  ∃ r : A.sky.Hom A, r.comp A.coact = .id _

namespace SkySplit

variable {A : AbSh S}

section

variable (r : A.sky.Hom A) (h : r.comp A.coact = .id _)

/-- Extra degeneracy (at the right). -/
def degen (n : ℕ) : (A.step (n+1)).Hom (A.step n) :=
  Nat.rec (motive := fun n => (A.step (n+1)).Hom (A.step n))
    r.sky (fun _ s => s.sky) n

include h in
lemma degen_last (n : ℕ) :
    (degen r n).comp (A.coface (Fin.last _)) = .id _ := by
  induction n with
  | zero =>
    change r.sky.comp A.coact.sky = _
    rw [← Hom.sky_comp, h, Hom.sky_id]
    rfl
  | succ n ih =>
    change (degen r n).sky.comp (A.coface (Fin.last _)).sky = _
    rw [← Hom.sky_comp, ih, Hom.sky_id]
    rfl

lemma degen_castSucc {n : ℕ} (i : Fin (n+2)) :
    (degen r (n+1)).comp (A.coface i.castSucc) = (A.coface i).comp (degen r n) := by
  have h0 (m : ℕ) : (degen r (m+1)).comp (A.coface 0) = (A.coface 0).comp (degen r m) := by
    rw [coface_zero, coface_zero]
    exact (degen r m).coact.symm
  induction n with
  | zero =>
    cases i using Fin.cases
    · exact h0 _
    rename_i i
    obtain rfl : i = 0 := Subsingleton.elim ..
    change r.sky.sky.comp A.sky.coact.sky = A.coact.sky.comp r.sky
    rw [← Hom.sky_comp, ← Hom.sky_comp, r.coact]
  | succ n ih =>
    cases i using Fin.cases
    · exact h0 _
    rename_i i
    change (degen r (n+1)).sky.comp (A.coface i.castSucc).sky =
      (A.coface i).sky.comp (degen r n).sky
    rw [← Hom.sky_comp, ← Hom.sky_comp, ih]

include h

lemma degen_δ (U : Sh S) (n : ℕ) (x : A.Cell U (n+1)) :
    (degen r (n+1)).onSection U (A.δ U (n+1) x) =
      A.δ U n ((degen r n).onSection U x) + Cx.sign ((n+2 : ℕ) : ℤ) • x := by
  have w (i : Fin (n+2)) :
      (degen r (n+1)).onSection U ((A.coface i.castSucc).onSection U x) =
        (A.coface i).onSection U ((degen r n).onSection U x) :=
    congrArg (fun f => f.onSection U x) (degen_castSucc r i)
  have e :
      (degen r (n+1)).onSection U ((A.coface (Fin.last _)).onSection U x) = x :=
    congrArg (fun f => f.onSection U x) (degen_last r h (n+1))
  rw [δ_apply, Cx.Semi.map_alt, Cx.Semi.alt_last, e, δ_apply]
  simp only [w]

end

lemma exactOn (ha : A.SkySplit) (U : Sh S) : A.ExactOn U := by
  obtain ⟨r,h⟩ := ha
  intro n x
  constructor
  · intro hx
    have e := degen_δ r h U n x
    rw [hx, map_zero, eq_comm, ← eq_neg_iff_add_eq_zero] at e
    exact ⟨-(Cx.sign ((n+2 : ℕ) : ℤ) • (degen r n).onSection U x),
      by rw [map_neg, map_zsmul, e]; simp⟩
  · rintro ⟨y,rfl⟩
    exact δ_δ ..

end SkySplit
end AbSh

namespace Geom

variable {A : AbSh S} {B : AbSh T}
variable (f : Geom S T)

lemma pushAb_ext {u v : B.Hom (f.pushAb A)}
    (h : ∀ p x, (f.counitAb A).app p (u.app (f p) x) = (f.counitAb A).app p (v.app (f p) x)) :
    u = v := by
  let g (m : B.Hom (f.pushAb A)) : B.sheets.Hom (f.pushSheets A.sheets) := ⟨_,m.map⟩
  have e : g u = g v := f.push_ext h
  exact AbSh.Hom.ext (funext fun q => AddMonoidHom.ext fun x => congrArg (fun w => w q x) e)

def transposeAb (u : (f.pullAb B).Hom A) : B.Hom (f.pushAb A) :=
  (f.adjoint (AbSh.Arrow.ofHom f u).flatCx rfl).term 0

lemma counit_transposeAb (u : (f.pullAb B).Hom A) (p x) :
    (f.counitAb A).app p ((f.transposeAb u).app (f p) x) = u.app p x :=
  congrArg (fun w => w.f 0 x)
    (eq_of_heq (CxSh.Arrow.congr_heq_app
      (f.counit_adjoint (AbSh.Arrow.ofHom f u).flatCx rfl) p))

end Geom

namespace AbSh

variable {A : AbSh S}

lemma SkySplit.push (ha : A.SkySplit) (f : Geom S T) : (f.pushAb A).SkySplit := by
  obtain ⟨r,h⟩ := ha
  let v := Arrow.ofHom f (f.counitAb A)
  let u := r.comp v.sky.hom
  refine ⟨f.transposeAb u, f.pushAb_ext fun p x => ?_⟩
  change (f.counitAb A).app p
    ((f.transposeAb u).app (f p) ((f.pushAb A).coact.app (f p) x)) = _
  rw [f.counit_transposeAb]
  exact (congrArg (r.app p) (v.coact_app p x).symm).trans
    (congrArg (fun w => w.app p (v.app p x)) h)

open Site (G) in
lemma skySplit_sky (A : AbSh S) : A.sky.SkySplit := by
  let X := fun p => (A.stalk p : Type _)
  refine ⟨⟨fun _ => G.mapAddHom (fun _ => G.extractAddHom), G.sheets_map _⟩, ?_⟩
  refine Hom.ext (funext fun p => AddMonoidHom.ext fun x => ?_)
  change G.map (fun _ => G.extract) ((G.sheets X).coact p x) = x
  rw [G.coact_sheets]
  exact G.map_extract_dup x

lemma skySplit_step (A : AbSh S) (n : ℕ) : (A.step n).SkySplit := by
  cases n with
  | zero => exact A.skySplit_sky
  | succ n => exact (A.step n).skySplit_sky

end AbSh

namespace CxSh

namespace Tower

open Cx.Tower (vdeg)

variable {X : ℕ → CxSh S} (T : Tower X) {B : AbSh S}

lemma term_ext (i) {f g : B.Hom (T.tot.term i)}
    (h : ∀ n, (T.component i n).comp f = (T.component i n).comp g) : f = g := by
  have e : (⟨_,f.map⟩ : B.sheets.Hom (T.tot.sheets i)) = ⟨_,g.map⟩ :=
    T.sheets_ext_proj fun p x =>
      Cx.Tower.tot_ext fun n => congrArg (fun w => w.app p x) (h n)
  exact AbSh.Hom.ext (funext fun p => AddMonoidHom.ext fun x =>
    congrArg (fun w => w p x) e)

lemma exists_lift_term (i)
    (f : ∀ n, B.Hom ((X n).term (vdeg i n))) :
    ∃ g : B.Hom (T.tot.term i), ∀ n, (T.component i n).comp g = f n := by
  let z : ∀ p, B.stalk p →+ (T.stalk p).tot.E i :=
    fun p => (T.stalk p).packAdd (fun n => (f n).app p)
  let r := T.liftSheets B.sheets (fun p => z p) (fun n => (f n).map)
  have e (p x) : (T.proj p).f i (r p x) = z p x := T.proj_liftSheets ..
  have rz (p) : r p 0 = 0 := by
    obtain ⟨U,⟨x⟩⟩ := S.inhabited p
    refine T.good_ext_proj (r.map (B.sheets.good_zero U)) (Sheets.good_zero _ U) ?_ p x
    intro q y
    change (T.proj q).f i (r q 0) = (T.proj q).f i 0
    rw [e, map_zero, map_zero]
  have ra (p) (x y) : r p (x+y) = r p x + r p y := by
    obtain ⟨W,w,s,t,rfl,rfl⟩ := B.flatCx.chartEval_surj₂ B.flatCx 0 0 x y
    have gs := (B.flatCx.map_sectionEval s).good
    have gt := (B.flatCx.map_sectionEval t).good
    refine T.good_ext_proj (r.map (gs.add gt))
      ((r.map gs).add (r.map gt)) ?_ p w
    intro q v
    simp only [Pi.add_apply, e, map_add]
    exact (map_add (z q) _ _)
  exact ⟨⟨fun p => ⟨⟨r p,rz p⟩,ra p⟩, r.map⟩, fun n =>
    AbSh.Hom.ext (funext fun p => AddMonoidHom.ext fun x =>
      congrArg (Cx.Tower.eval n) (e p x))⟩

lemma skySplit_term (i)
    (h : ∀ n, ((X n).term (vdeg i n)).SkySplit) :
    (T.tot.term i).SkySplit := by
  choose r hr using h
  obtain ⟨g,w⟩ := T.exists_lift_term i (fun n => (r n).comp (T.component i n).sky)
  refine ⟨g,T.term_ext i (fun n => ?_)⟩
  rw [← AbSh.Hom.comp_assoc, w, AbSh.Hom.comp_assoc, ← AbSh.Hom.coact,
    ← AbSh.Hom.comp_assoc, hr]
  rfl

end Tower

lemma skySplit_god (A : CxSh S) (i) : (A.god.term i).SkySplit :=
  A.cosimp.tower.skySplit_term i fun n => (A.term _).skySplit_step n

lemma skySplit_Rpush (A : CxSh S) (f : Geom S T) (i) :
    ((f.Rpush A).term i).SkySplit :=
  (A.skySplit_god i).push f

lemma intoCochains_qiso_local (A : CxSh S) (U : Sh S)
    {b} (hb : ∀ p, U p → (A.stalk p).IsGE b)
    (h : ∀ i, (A.term i).ExactOn U) :
    (A.intoCochains U).Qiso := by
  apply (A.cochainUnpack_qiso U).cancel_left
  rw [cochainUnpack_into]
  refine Cx.Tower.qiso_aug _ _ (b := b) ?_ (fun i => (A.term i).aug_injective U) ?_ ?_
  · exact fun n i hi => (Hom.id A).test_step_onSection (.id _) U .trivial i
      (fun p x => hb p x i hi) n
  · intro i
    rw [tower_d_f]
    exact (A.term i).exact_aug U
  · intro n i
    rw [tower_d_f, tower_d_f]
    exact h i n

lemma intoCochains_qiso (A : CxSh S) (hb : A.BoundedBelow) (U : Sh S)
    (h : ∀ i, (A.term i).ExactOn U) :
    (A.intoCochains U).Qiso := by
  obtain ⟨_,hb⟩ := hb
  exact A.intoCochains_qiso_local U (fun p _ => hb p) h

lemma god_intoCochains_qiso (A : CxSh S) (h : A.BoundedBelow) (U : Sh S) :
    (A.god.intoCochains U).Qiso :=
  A.god.intoCochains_qiso h.god U fun i => (A.skySplit_god i).exactOn U

end CxSh

namespace Geom

variable (f : Geom S T) {A : CxSh S}

lemma Rpush_intoCochains_qiso (h : A.BoundedBelow) (U : Sh T) :
    ((f.Rpush A).intoCochains U).Qiso :=
  (f.Rpush A).intoCochains_qiso (h.Rpush f) U fun i => (A.skySplit_Rpush f i).exactOn U

end Geom

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_AbExactOn
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Acyclicity and column exactness

Bridge between `AbSh.AcyclicOn` and `ExactOn`, and immediate consequences.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {S : Site} {T : Site}

namespace CxSh.AsSingle
variable {X : CxSh S} {m i : ℤ} {A : AbSh S}
variable (a : X.AsSingle m A)

lemma bdry_iff (U : Sh S) (n : ℕ) (h : ((n+1 : ℕ) : ℤ) + m = i)
    (x : (X.cochains U).E i) :
    (X.cochains U).Bdry x ↔ ∃ y, A.δ U n y = a.col U (n+1) h x := by
  have g : (n : ℤ) + m + 1 = i := by omega
  rw [Cx.bdry_iff g]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_, (a.col_d n rfl g y).symm⟩
  · rintro ⟨y,e⟩
    obtain ⟨y,rfl⟩ := (a.col U n rfl).surjective y
    exact ⟨y,(a.col U (n+1) h).injective ((a.col_d n rfl g y).trans e)⟩

include a in
lemma vanishes_iff (U : Sh S) (n : ℕ) (h : ((n+1 : ℕ) : ℤ) + m = i) :
    Subsingleton ((X.cochains U).H i) ↔ Exact (A.δ U n) (A.δ U (n+1)) := by
  rw [Cx.exact_iff]
  constructor
  · intro hvan y
    constructor
    · obtain ⟨x,rfl⟩ := (a.col U (n+1) h).surjective y
      exact fun hx => (a.bdry_iff U n h x).mp (hvan x ((a.cycle_iff _ h x).mpr hx))
    · rintro ⟨z,rfl⟩
      exact A.δ_δ ..
  · exact fun he x hx => (a.bdry_iff U n h x).mpr ((he _).mp ((a.cycle_iff _ h x).mp hx))

end CxSh.AsSingle
namespace AbSh

lemma acyclicOn_iff_exactOn (A : AbSh S) (U : Sh S) :
    A.AcyclicOn U ↔ A.ExactOn U := by
  constructor
  · intro ha n
    exact ((A.asSingle 0).vanishes_iff U n (add_zero _)).mp (ha _ (by omega))
  · intro he i hi
    exact ((A.asSingle 0).vanishes_iff U (i.toNat-1) (i := i) (by omega)).mpr (he _)

variable {A : AbSh S} {U : Sh S}

lemma ExactOn.acyclicOn (h : A.ExactOn U) : A.AcyclicOn U :=
  (acyclicOn_iff_exactOn A U).mpr h

end AbSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_Slice
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slice invariance

Invariance of discontinuous data for an arrow is enough to get
invariance of cochains for pieces bijective on total points.

Given `Piece.IsSlice`, invariance of stalks implies invariance of
data, ordinary and Godement sections, and resolution. We also get
quasi-isomorphism versions for cochains.
-/

section

open Function

namespace OAI.NumberTheory.Transcendence.CxSh.Arrow

variable {S : Site} {T : Site}
variable {A : CxSh T} {B : CxSh S}
variable {U : Sh T} {V : Sh S}
variable (u : A.Arrow B) {k : Sh.Piece u.base U V}

lemma bijective_sky_of_slice (hk : k.IsSlice) (i : ℤ)
    (h : ∀ p, V p → Bijective ((u.app p).f i)) (p) (x : V p) :
    Bijective ((u.sky.app p).f i) :=
  hk.bijective_gOver (A := fun p => (A.stalk p).E i) h p x

lemma bijective_step_of_slice (hk : k.IsSlice) (i : ℤ)
    (h : ∀ p, V p → Bijective ((u.app p).f i)) (n : ℕ) (p) (x : V p) :
    Bijective (((u.step n).app p).f i) := by
  induction n generalizing p with
  | zero => exact u.bijective_sky_of_slice hk i h p x
  | succ n ih => exact (u.step n).bijective_sky_of_slice hk i ih p x

section

variable (hk : k.IsSlice) (h : ∀ p, V p → ∀ i, Bijective ((u.app p).f i))
include hk h

lemma bijective_dataMap (p) (x : V p) (i) : Bijective (u.dataMap p i) :=
  (h p x i).prodMap <| Bijective.piMap <|
    fun n => u.bijective_step_of_slice hk (Cx.Tower.vdeg i (n+1)) (fun q z => h q z _) n p x

end

lemma onCochains_factorPull (k : Sh.Piece u.base U V) :
    u.onCochains k =
      (u.hom.onCochains V).comp ((u.base.pullCxArrow A).onCochains k) := by
  rw [← Hom.onCochains_arrow, ← onCochains_comp]
  exact onCochains_congr (ext (Geom.comp_id _).symm fun _ => .refl _) (fun _ _ _ => rfl)

end OAI.NumberTheory.Transcendence.CxSh.Arrow
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_DirectImage
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct-image and slice criteria for cohomology

* The `IsPush` condition on arrows of (complexes of) sheaves, via
  `Geom.IsPush` on sheets. Thus `IsPush` says that the arrow identifies
  its source with the (termwise) direct image.
* The induced map on cohomology is bijective if there is a basis over
  whose preimages the target is acyclic, or along a closed embedding.
* Consequently the same holds for sheaves of modules.
* Also slice wrappers. On spaces, the slice criterion of `Geo.Topos.Slice`
  is equivalent to homeomorphism on the étalé spaces via `k.etaleMap`.
  This gives the `TopSite.LocalSlice` assembly step.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

section General

variable {S T : Site}

namespace AbSh.Arrow

variable {A : AbSh S} {B : AbSh T} {u : A.Arrow B}

/-- An arrow identifies its source with direct image. -/
def IsPush (u : A.Arrow B) : Prop :=
  u.base.IsPush (a := B.sheets) (b := A.sheets) ⟨fun p => u.app p, u.map⟩

lemma isPush_iff_chart :
    u.IsPush ↔ ∀ U, Bijective (u.onSection (U := S.yon U)
      (V := u.base.overSh U) (.chart ((u.base.over U).id))) :=
  Geom.isPush_iff_sec

end AbSh.Arrow

namespace CxSh.Arrow

variable {A : CxSh S} {B : CxSh T} {u : A.Arrow B}

/-- An arrow identifies its source with termwise direct image. -/
def IsPush (u : A.Arrow B) : Prop :=
  ∀ i, (u.term i).IsPush

lemma cong {u v : A.Arrow B} (e : u = v) (p : T.pt) : HEq (u.app p) (v.app p) := by
  cases e; rfl

lemma counit_adjoint_app (u : A.Arrow B) (p : T.pt) :
    ((u.base.counitCx B).app p).comp ((u.base.adjoint u rfl).app (u.base p)) = u.app p :=
  eq_of_heq (cong (u.base.counit_adjoint u rfl) p)

lemma isPush_iff_adjoint :
    u.IsPush ↔ ∀ i q, Bijective (((u.base.adjoint u rfl).app q).f i) := by
  refine forall_congr' fun i => ?_
  let a : (u.base.pullSheets (A.sheets i)).Hom (B.sheets i) :=
    ⟨fun p => (u.term i).app p, (u.term i).map⟩
  let b : (A.sheets i).Hom (u.base.pushSheets (B.sheets i)) :=
    ⟨fun q => ((u.base.adjoint u rfl).app q).f i, (u.base.adjoint u rfl).map i⟩
  have e : u.base.transpose a = b :=
    u.base.transpose_unique _ _ fun p x => Cx.Hom.congr_f (u.counit_adjoint_app p) x
  change (∀ q, Bijective (u.base.transpose a q)) ↔ _
  rw [e]

lemma IsPush.qiso_adjoint (h : u.IsPush) :
    (u.base.adjoint u rfl).Qiso :=
  fun q => Cx.Hom.qiso_of_bijective _ fun i => isPush_iff_adjoint.mp h i q

lemma IsPush.qiso_Radjoint (h : u.IsPush) (hp : (u.base.pushToR B).Qiso) :
    (u.base.Radjoint u rfl).Qiso :=
  hp.comp h.qiso_adjoint

end CxSh.Arrow

lemma AbSh.Arrow.IsPush.single {A : AbSh S} {B : AbSh T} {u : A.Arrow B}
    (h : u.IsPush) (n : ℤ) : (u.single n).IsPush := by
  intro i
  rw [isPush_iff_chart]
  intro U
  let k : Sh.Piece u.base (S.yon U) (u.base.overSh U) := .chart ((u.base.over U).id)
  change Bijective (((u.single n).onSection k).f i)
  apply ((A.singleSections_bijective (S.yon U) n i).of_comp_iff _).mp
  change Bijective ((((u.single n).onSection k).comp (A.singleSections _ n)).f i)
  rw [singleSections]
  have b : Bijective (u.onSection k) := isPush_iff_chart.mp h U
  exact (B.singleSections_bijective _ n i).comp
    ⟨Cx.single.map_f_injective n i _ b.1, Cx.single.map_f_surjective n i _ b.2⟩

variable {U : Sh S} {V : Sh T}

/-- Over any piece exhibiting the target sheet as inverse image of the
source sheet, derived counit induces a qiso on cochains. -/
lemma Geom.Rcounit_qiso_onCochains (f : Geom T S)
    {B : CxSh T} (hb : B.BoundedBelow)
    (k : Sh.Piece f U V) (hk : ∀ p, Bijective (k.app p)) :
    ((f.Rcounit B).onCochains k).Qiso := by
  apply (f.Rpush_intoCochains_qiso hb U).cancel_right
  rw [← CxSh.Arrow.intoCochains]
  apply (B.god_intoCochains_qiso hb V).comp
  apply Cx.Hom.qiso_of_bijective
  intro i
  exact (k.hom.precomp_bijective hk (B.god.sheets i)).comp
    (f.pushSection_bijective B.god U i)

namespace CxSh.Arrow

variable {A : CxSh S} {B : CxSh T}

lemma Radjoint_onCochains (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    ((u.base.Rcounit B).onCochains k).comp ((u.base.Radjoint u rfl).onCochains U) =
      (B.augment.onCochains V).comp (u.onCochains k) := by
  rw [← Hom.onCochains_arrow, ← Hom.onCochains_arrow, ← onCochains_comp, ← onCochains_comp]
  exact onCochains_congr (u.base.Rcounit_Radjoint u rfl) (fun _ _ _ => rfl)

end CxSh.Arrow

namespace AbSh

/-- Acyclic for direct image: direct image computes derived direct image. -/
def AcyclicFor (B : AbSh T) (f : Geom T S) : Prop :=
  (f.pushToR (B.single 0)).Qiso

end AbSh

end General

section Top

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Acyclicity over a topological space -/

/-- Piece from an inclusion into the preimage of an open. -/
def Geom.pieceLE (f : Geom (TopSite Y) (TopSite X))
    {U : Opens X} {V : Opens Y} (h : V ≤ f.invOpen U) :
    Sh.Piece f ((TopSite X).yon U) ((TopSite Y).yon V) :=
  .chart ⟨fun _ x => ⟨h x.down⟩, fun _ _ _ => TopSite.over_good ..⟩

/-! ### Closed embeddings -/

variable {f : Geom (TopSite Y) (TopSite X)}
variable {B : CxSh (TopSite Y)} {B' : CxSh (TopSite Y)}
variable {A : CxSh (TopSite X)}

lemma Geom.subsingleton_pushCx (f : Geom (TopSite Y) (TopSite X))
    (B : CxSh (TopSite Y)) {x : X} (hx : x ∉ closure (Set.range f)) (i : ℤ) :
    Subsingleton (((f.pushCx B).stalk x).E i) :=
  f.subsingleton_push (B.sheets i) hx

/-! ### Slice invariance on spaces -/

/-- Identify points of the étalé space with total points of a sheaf. -/
def Sh.etaleTotalEquiv (U : Sh (TopSite X)) : U.sheets.Total ≃ U.Total where
  toFun z := ⟨z.base, z.fiber⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace Sh.Piece

variable {U : Sh (TopSite X)} {V : Sh (TopSite Y)}

/-- `total` as a map of étalé spaces. -/
def etaleMap (k : Piece f U V) (z : V.sheets.Total) : U.sheets.Total :=
  ⟨f z.base, k.app _ z.fiber⟩

lemma continuous_etaleMap (k : Piece f U V) : Continuous k.etaleMap := by
  obtain ⟨g,rfl⟩ := TopSite.map_bijective.surjective f
  exact Sheets.Total.continuous_iff.mpr fun _ s =>
    (Sheets.good_pull_iff_continuous g).mp (k.hom.map s.good)

lemma bijective_etaleMap_iff (k : Piece f U V) :
    Bijective k.etaleMap ↔ Bijective k.total := by
  rw [← U.etaleTotalEquiv.bijective.of_comp_iff']
  exact V.etaleTotalEquiv.bijective.of_comp_iff k.total

lemma isHomeomorph_etaleMap (k : Piece f U V)
    (hf : IsLocalHomeomorph f) (hk : Bijective k.total) :
    IsHomeomorph k.etaleMap := by
  have h : IsLocalHomeomorph k.etaleMap :=
    (show IsLocalHomeomorph (Sheets.Total.base ∘ k.etaleMap)
      from hf.comp (Sheets.Total.isLocalHomeomorph_base V.sheets)).of_comp
      (Sheets.Total.isLocalHomeomorph_base U.sheets) k.continuous_etaleMap
  exact ⟨k.continuous_etaleMap, h.isOpenMap, k.bijective_etaleMap_iff.mpr hk⟩

lemma chart_ext {P : Opens X} (z z' : ((TopSite X).yon P).Total) (e : z.1 = z'.1) :
    z = z' := by
  obtain ⟨x,⟨_⟩⟩ := z
  obtain ⟨y,⟨_⟩⟩ := z'
  obtain rfl : x = y := e
  rfl

lemma chart_bijective {P : Opens X} {Q : Opens Y}
    (k : Piece f ((TopSite X).yon P) ((TopSite Y).yon Q)) (hk : Set.BijOn f Q P) :
    Bijective k.total := by
  constructor
  · intro z z' e
    exact chart_ext _ _ (hk.injOn z.2.down z'.2.down (congrArg Sigma.fst e))
  · intro z
    obtain ⟨y,hy,e⟩ := hk.surjOn z.2.down
    exact ⟨⟨y,⟨hy⟩⟩, chart_ext _ _ e⟩

lemma isSlice_of_homeo {k : Piece f U V} (hk : IsHomeomorph k.etaleMap) :
    k.IsSlice where
  bijective := k.bijective_etaleMap_iff.mp hk.bijective
  refine := by
    intro (P : Opens X) l (Q : Opens Y) m a e y hy
    let s : V.sheets.Sec Q := m
    -- The composite Q → V → U is open embedding. Moreover,
    -- its image lies on the graph of l.
    have ho : IsOpen (f.pt '' Q) := by
      have h := ((Sheets.Total.isOpenMap_base U.sheets).comp hk.isOpenMap)
        _ s.good.isOpen_range_graph
      rw [← Set.range_comp] at h
      change IsOpen (Set.range (f.pt ∘ (Subtype.val : Q → Y))) at h
      rwa [Set.range_comp, Subtype.range_val] at h
    let b (x : Q) : ((TopSite X).yon P).Total := ⟨f x, a.app x ⟨x.property⟩⟩
    let t (z : ((TopSite X).yon P).Total) : U.sheets.Total := ⟨z.1, l _ z.2⟩
    have et (x : Q) : k.etaleMap (V.sheets.graph s x) = t (b x) :=
      congrArg (Sheets.Total.mk _) (e x _)
    have hi : Set.InjOn f Q := by
      intro x hx z hz h
      have h' : V.sheets.graph s ⟨x,hx⟩ = V.sheets.graph s ⟨z,hz⟩ := by
        apply hk.bijective.1
        rw [et, et]
        exact congrArg t (chart_ext _ _ h)
      exact congrArg Sheets.Total.base h'
    let D : Opens X := ⟨_, ho⟩

    have hd : D ≤ P := by
      rintro _ ⟨x,hx,rfl⟩
      exact (a.app x ⟨hx⟩).down
    have hq : Q ≤ f.invOpen D := fun _ hx => ⟨_,hx,rfl⟩
    refine ⟨D,Q,(TopSite X).yonMap hd.hom,Sheets.id _,f.pieceLE hq,hy,
      chart_bijective _ hi.bijOn_image, rfl, ?_⟩
    intro q z
    rfl

lemma isSlice_of_local (k : Piece f U V)
    (hf : IsLocalHomeomorph f) (hk : Bijective k.total) :
    k.IsSlice :=
  isSlice_of_homeo (k.isHomeomorph_etaleMap hf hk)

end Sh.Piece

/-! ### Restricting to opens -/

namespace Geom

variable (f : Geom (TopSite Y) (TopSite X))

/-- Piece from global to an open. -/
def pieceOpen {U : Opens X} (h : ∀ y, f y ∈ U) :
    Sh.Piece f ((TopSite X).yon U) (Sh.const (TopSite Y) Unit) :=
  .chart ⟨fun y _ => ⟨h y⟩, fun _ _ _ => TopSite.over_good ..⟩

lemma isSlice_pieceOpen {U : Opens X} (h : ∀ y, f y ∈ U)
    (hf : IsOpenEmbedding f) (hs : (U : Set X) ⊆ Set.range f) :
    (f.pieceOpen h).IsSlice := by
  refine Sh.Piece.isSlice_of_local _ hf.isLocalHomeomorph ⟨?_,?_⟩
  · rintro ⟨y,⟨⟩⟩ ⟨z,⟨⟩⟩ e
    obtain rfl : y = z := hf.injective (congrArg Sigma.fst e)
    rfl
  · rintro ⟨x,⟨hx⟩⟩
    obtain ⟨y,rfl⟩ := hs hx
    exact ⟨⟨y,()⟩, rfl⟩

end Geom

end Top
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_FromSections
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Maps from groups to derived sections
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.AbSh

attribute [local implicit_reducible] Sh.const

variable {S T : Site}
  {G L : Type*} [AddCommGroup G] [AddCommGroup L]
  {U : Sh S} {V : Sh T}

section

variable (A : AbSh S)

/-- Given a map to sections, the induced map of complexes. -/
def fromSectionsOn (m : ℤ) (f : G →+ A.SectionsOn U) :
    Cx.single m G ⟶ₖ (A.single m).cochains U :=
  ((A.single m).intoCochains U).comp
    ((A.singleSections U m).comp (Cx.single.map m f))

open Function

end

variable {A : AbSh S} {B : AbSh T} {A' : AbSh S}

theorem Arrow.fromSectionsOn (u : A.Arrow B) (k : Sh.Piece u.base U V)
    (m : ℤ) (f : G →+ A.SectionsOn U) :
    ((u.single m).onCochains k).comp (A.fromSectionsOn m f) =
      B.fromSectionsOn m ((u.onSection k).comp f) := by
  unfold AbSh.fromSectionsOn
  rw [← Cx.Hom.comp_assoc, ← CxSh.Arrow.intoCochains, Cx.Hom.comp_assoc,
    ← Cx.Hom.comp_assoc ((u.single m).onSection k), singleSections]
  rfl

end OAI.NumberTheory.Transcendence.AbSh
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_ToposInterop_AbelianSheaves
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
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

scoped instance instCategoryAbSh (S : Site.{u}) : Category (AbSh.{u,v} S) where
  Hom := AbSh.Hom
  id := AbSh.Hom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {C : Type u} [Category.{0} C]

scoped instance wAb (J : GrothendieckTopology C) :
    J.WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_,_,_,_,max u v} J

end ToposInterop

open scoped ToposInterop

namespace AbSh

@[implicit_reducible]
def presheaf (A : AbSh.{u,v} S) : S.Objᵒᵖ ⥤ AddCommGrpCat.{max u v} where
  obj U := AddCommGrpCat.of (A.Sec U.unop)
  map f := AddCommGrpCat.ofHom (A.res (S.yonMap f.unop))
  map_id _ := by ext s p x; exact congrArg (s p) (S.map_id ..)
  map_comp _ _ := by ext s p x; exact congrArg (s p) (S.map_comp ..)

theorem isSheaf (A : AbSh S) : Presheaf.IsSheaf S.topology A.presheaf :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (forget _) A.toSh.isSheaf

@[implicit_reducible]
def toSheaf (A : AbSh.{u,v} S) {J : GrothendieckTopology S.Obj}
    (h : S.topology = J) : Sheaf J AddCommGrpCat.{max u v} :=
  ⟨A.presheaf, h ▸ A.isSheaf⟩

variable {A B : AbSh.{u,v} S}

def Hom.onPresheaf (f : A.Hom B) : A.presheaf ⟶ B.presheaf where
  app U := AddCommGrpCat.ofHom (f.onSection (S.yon U.unop))
  naturality _ _ _ := rfl

lemma Hom.bijective_onPresheaf : Function.Bijective (onPresheaf : A.Hom B → _) := by
  constructor
  · intro f g h
    ext p x
    obtain ⟨U,y,s,rfl⟩ := A.sheets.exists_sec x
    exact congrArg (fun k : A.presheaf ⟶ B.presheaf =>
      (k.app (op U) s).app p y) h
  · intro k
    obtain ⟨f,hf⟩ := (Sh.bijective_onPresheaf (A := A.toSh)
      (B := B.toSh)).surjective (Functor.whiskerRight k (forget _))
    have hf' (U : S.Obj) (s : A.Sec U) :
        f.comp s = k.app (op U) s :=
      congrArg (fun g => g.app (op U) s) hf
    have h (p : S.pt) (a b : A.stalk p) : f p (a + b) = f p a + f p b := by
      obtain ⟨U,x,s,rfl⟩ := A.sheets.exists_sec a
      obtain ⟨V,y,i,rfl,t,rfl⟩ := A.sheets.exists_sec_over x b
      have e : f.comp (s.res i + t) = f.comp (s.res i) + f.comp t := by
        rw [hf', hf', hf']
        exact map_add (k.app (op V)).hom _ _
      exact congrArg (fun z : B.Sec V => z p y) e
    exact ⟨⟨fun p => AddMonoidHom.mk' (f p) (h p), f.map⟩,
      NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ (hf' U.unop))⟩

end AbSh

namespace Site

variable (S : Site.{u}) {J : GrothendieckTopology S.Obj}

@[implicit_reducible]
def abFunctor (h : S.topology = J) : AbSh.{u,v} S ⥤ Sheaf J AddCommGrpCat.{max u v} where
  obj A := A.toSheaf h
  map f := ⟨AbSh.Hom.onPresheaf f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (P : S.Objᵒᵖ ⥤ AddCommGrpCat.{max u v})

def unitAssocAb : P ⟶ (S.assocAb P).presheaf where
  app _ := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun s => Sheets.mkSec _ _ (S.abGerm_good P s))
    (fun s t => Sheets.Hom.ext (funext fun _ => funext fun x => map_add (S.abGerm P x) s t)))
  naturality _ _ f := by
    refine ConcreteCategory.hom_ext _ _ ?_
    intro s
    exact Sheets.Hom.ext (funext fun _ => funext fun y => S.abGerm_map P f.unop y s)

instance instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb : Presheaf.IsLocallyInjective S.topology (S.unitAssocAb P) where
  equalizerSieve_mem {U} s t e := by
    rw [S.mem_topology_iff]
    intro p x
    exact (S.abGerm_eq P x s t).mp
      (congrArg (fun a : (S.assocAb P).Sec U.unop => a p x) e)

instance instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb : Presheaf.IsLocallySurjective S.topology (S.unitAssocAb P) where
  imageSieve_mem {U} s := by
    rw [S.mem_topology_iff]
    intro p x
    change (S.assocAb P).Sec U at s
    obtain ⟨V,y,f,e,t,h⟩ := s.good p x
    exact ⟨V,y,f,e,t, Sheets.Hom.ext h⟩

theorem w_unitAssocAb (h : S.topology = J) : J.W (S.unitAssocAb P) := by
  subst J
  exact S.topology.W_of_isLocallyBijective _

def eqvAssocAb (h : S.topology = J) (X : Sheaf J AddCommGrpCat.{max u v}) :
    X ≅ (S.assocAb X.obj).toSheaf h :=
  let f : X ⟶ (S.assocAb X.obj).toSheaf h := ⟨S.unitAssocAb X.obj⟩
  have := (J.W_sheafToPresheaf_map_iff_isIso f).mp (S.w_unitAssocAb _ h)
  asIso f

instance instEssSurjAbShSheafObjAddCommGrpCatAbFunctor (h : S.topology = J) : (abFunctor.{u,max u v} S h).EssSurj where
  mem_essImage X := ⟨_, ⟨(S.eqvAssocAb h X).symm⟩⟩

end Site

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_ModSh_Comparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd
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

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C} {p : S.pt}

lemma exists_sec₂ (a : Sheets A) (b : Sheets B) (x : A p) (y : B p) :
    ∃ (U : S.Obj) (i : S.ptOver U p) (s : a.Sec U) (t : b.Sec U),
      s p i = x ∧ t p i = y := by
  obtain ⟨U, i, s, rfl⟩ := a.exists_sec x
  obtain ⟨V, j, f, rfl, t, rfl⟩ := b.exists_sec_over i y
  exact ⟨V, j, s.res f, t, rfl, rfl⟩

lemma exists_sec₃ (a : Sheets A) (b : Sheets B) (c : Sheets C)
    (x : A p) (y : B p) (z : C p) :
    ∃ (U : S.Obj) (i : S.ptOver U p) (s : a.Sec U) (t : b.Sec U) (v : c.Sec U),
      s p i = x ∧ t p i = y ∧ v p i = z := by
  obtain ⟨U, i, s, t, rfl, rfl⟩ := a.exists_sec₂ b x y
  obtain ⟨V, j, f, rfl, v, rfl⟩ := c.exists_sec_over i z
  exact ⟨V, j, s.res f, t.res f, v, rfl, rfl, rfl⟩

lemma exists_op (m : ∀ U, a.Sec U → b.Sec U → c.Sec U)
    (h : ∀ ⦃U V⦄ (f : V ⟶ U) s t, m V (s.res f) (t.res f) = (m U s t).res f) :
    ∃ op : ∀ p, A p → B p → C p, a.Map₂ b c op ∧
      ∀ (U : S.Obj) (s : a.Sec U) (t : b.Sec U) p x,
        op p (s p x) (t p x) = m U s t p x := by
  let F := (Sh.mk _ a).presheaf
  let G := (Sh.mk _ b).presheaf
  let op (p : S.pt) : A p → B p → C p := fun x y =>
    S.germLift₂ F G (fun U i s t => m U s t p i)
      (fun U V f i s t => congrArg (fun z : c.Sec V => z p i) (h f s t))
      (secLift (a := a) (fun _ => S.germ F) (fun _ _ => S.germ_map F) x)
      (secLift (a := b) (fun _ => S.germ G) (fun _ _ => S.germ_map G) y)
  have eq (U : S.Obj) (s : a.Sec U) (t : b.Sec U) p x :
      op p (s p x) (t p x) = m U s t p x := by
    dsimp only [op]
    erw [secLift_app, secLift_app, Site.germLift₂_germ]
  exact ⟨op, fun U s t hs ht =>
    (m U (a.mkSec s hs) (b.mkSec t ht)).good.congr
      (fun p x => (eq U _ _ p x).symm), eq⟩

end Sheets

/-- Module structures on sections lift to module structures on stalks. -/
lemma AbSh.exists_module (A : AbSh S) (R : RingSh S) [∀ U, Module (R.Sec U) (A.Sec U)]
    (h : ∀ ⦃U V : S.Obj⦄ (f : V ⟶ U) (r : R.Sec U) (s : A.Sec U),
      (r • s).res f = r.res f • s.res f) :
    ∃ _ : ∀ p, Module (R p) (A.stalk p),
      R.sheets.HasSMul A.sheets ∧
      ∀ (U : S.Obj) (r : R.Sec U) (s : A.Sec U) p x, r p x • s p x = (r • s) p x := by
  obtain ⟨m, hm, eq⟩ := Sheets.exists_op
    (fun U (r : R.Sec U) (s : A.Sec U) => r • s) (fun _ _ f r s => (h f r s).symm)
  let inst (p) : SMul (R p) (A.stalk p) := ⟨m p⟩
  change ∀ U (r : R.Sec U) (s : A.Sec U) p x, r p x • s p x = (r • s) p x at eq
  have ra U (r r' : R.Sec U) p x : r p x + r' p x = (r + r') p x := rfl
  have sa U (s s' : A.Sec U) p x : s p x + s' p x = (s + s') p x := rfl
  refine ⟨fun p => {
    one_smul x := by
      obtain ⟨U, i, s, rfl⟩ := A.sheets.exists_sec x
      change (1 : R.Sec U) p i • s p i = _
      rw [eq, one_smul]
    mul_smul x y z := by
      obtain ⟨U, i, s, t, v, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ R.sheets A.sheets x y z
      change (s*t) p i • v p i = _
      rw [eq, eq, eq, mul_smul]
    smul_zero x := by
      obtain ⟨U, i, s, rfl⟩ := R.sheets.exists_sec x
      change s p i • (0 : A.Sec U) p i = _
      rw [eq, smul_zero]; rfl
    zero_smul x := by
      obtain ⟨U, i, s, rfl⟩ := A.sheets.exists_sec x
      change (0 : R.Sec U) p i • s p i = _
      rw [eq, zero_smul]; rfl
    smul_add x y z := by
      obtain ⟨U, i, s, t, v, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ A.sheets A.sheets x y z
      rw [sa, eq, eq, eq, sa, smul_add]
    add_smul x y z := by
      obtain ⟨U, i, s, t, v, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ R.sheets A.sheets x y z
      rw [ra, eq, eq, eq, sa, add_smul] }, ⟨hm⟩, eq⟩

namespace RingSh

/-- A comparison identifies a concrete ring sheaf with a Mathlib ring sheaf on the
same site. Allows for propositionally equal topologies (such as for the usual site
on a space). -/
structure Realization (R : RingSh S) (R' : Sheaf J RingCat) where
  topology_eq : S.topology = J
  app (U : S.Obj) : R'.obj.obj (op U) ≃+* R.Sec U
  naturality {U V : S.Obj} (f : V ⟶ U) (r : R'.obj.obj (op U)) :
    app V (R'.obj.map f.op r) = (app U r).res f

namespace Realization

section Helpers

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Sheaf J RingCat}
  {M N : SheafOfModules.{u} R}

def homMk (f : ∀ U, M.val.obj (op U) →+ N.val.obj (op U))
    (nat : ∀ ⦃U V : C⦄ (i : V ⟶ U) x,
      f V (M.val.restrictₛₗ i.op x) = N.val.restrictₛₗ i.op (f U x))
    (smul : ∀ U (r : R.obj.obj (op U)) x, f U (r • x) = r • f U x) : M ⟶ N :=
  ⟨PresheafOfModules.homMk {
    app U := AddCommGrpCat.ofHom (f U.unop)
    naturality _ _ i := ConcreteCategory.hom_ext _ _ (nat i.unop)
  } (fun U => smul U.unop)⟩

lemma isIso_iff_bijective (f : M ⟶ N) :
    IsIso f ↔ ∀ U, Function.Bijective (f.val.app (op U)) := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.forget R),
      ← isIso_iff_of_reflects_iso _ (PresheafOfModules.toPresheaf R.obj),
      NatTrans.isIso_iff_isIso_app]
  simp only [ConcreteCategory.isIso_iff_bijective]
  exact ⟨fun h U => h (op U), fun h U => h U.unop⟩

def isoMk (f : ∀ U, M.val.obj (op U) ≃+ N.val.obj (op U))
    (nat : ∀ ⦃U V : C⦄ (i : V ⟶ U) x,
      f V (M.val.restrictₛₗ i.op x) = N.val.restrictₛₗ i.op (f U x))
    (smul : ∀ U (r : R.obj.obj (op U)) x, f U (r • x) = r • f U x) : M ≅ N :=
  let g : M ⟶ N := homMk (fun U => (f U).toAddMonoidHom) nat smul
  have : IsIso g := (isIso_iff_bijective g).mpr (fun U => (f U).bijective)
  asIso g

end Helpers

variable {R : RingSh S} {R' : Sheaf J RingCat}
variable (e : Realization R R')

lemma naturality_symm {U V : S.Obj} (f : V ⟶ U) (r : R.Sec U) :
    (e.app V).symm (r.res f) = R'.obj.map f.op ((e.app U).symm r) := by
  apply (e.app V).injective
  rw [RingEquiv.apply_symm_apply, naturality, RingEquiv.apply_symm_apply]

open scoped ToposInterop

scoped instance instCategoryModSh (R : RingSh S) : Category (ModSh R) where
  Hom := ModSh.Hom
  id := ModSh.Hom.id
  comp f g := g.comp f
  id_comp := ModSh.Hom.comp_id
  comp_id := ModSh.Hom.id_comp
  assoc _ _ _ := (ModSh.Hom.comp_assoc ..).symm

@[implicit_reducible]
def modObj (M : ModSh.{_, _, w} R) : SheafOfModules.{max u w} R' :=
  let inst (U : S.Objᵒᵖ) : Module (R'.obj.obj U) (M.toAbSh.presheaf.obj U) :=
    Module.compHom (M.Sec U.unop) (e.app U.unop).toRingHom
  ⟨PresheafOfModules.ofPresheaf M.toAbSh.presheaf (by
    intro U V i r m
    change M.Sec U.unop at m
    change (e.app U.unop r • m).res i.unop = e.app V.unop (R'.obj.map i.unop.op r) • m.res i.unop
    rw [e.naturality i.unop]
    rfl), (M.toAbSh.toSheaf e.topology_eq).property⟩

@[implicit_reducible]
def modFunctor : ModSh.{_, _, w} R ⥤ SheafOfModules.{max u w} R' where
  obj := e.modObj
  map f := homMk
    (fun U => (ModSh.Hom.sec f U).toAddMonoidHom)
    (fun _ _ _ _ => rfl)
    (fun U r x => (ModSh.Hom.sec f U).map_smul (e.app U r) x)
  map_id _ := rfl
  map_comp _ _ := rfl

instance instFaithfulModShSheafOfModulesObjModFunctor : e.modFunctor.Faithful where
  map_injective {M N f g} h := by
    refine ModSh.Hom.ext <| funext fun p => LinearMap.ext fun x => ?_
    obtain ⟨U, i, s, rfl⟩ := M.sheets.exists_sec x
    exact congrArg (fun a : e.modObj M ⟶ e.modObj N =>
      (show N.Sec U from a.val.app (op U) s) p i) h

instance instFullModShSheafOfModulesObjModFunctor : e.modFunctor.Full where
  map_surjective {M N} g := by
    obtain ⟨f, hf⟩ := AbSh.Hom.bijective_onPresheaf
      (A := M.toAbSh) (B := N.toAbSh) |>.surjective
      ((PresheafOfModules.toPresheaf _).map g.val)
    have hg (U : S.Obj) (s : M.Sec U) p i :
        (show N.Sec U from g.val.app (op U) s) p i = f.app p (s p i) :=
      congrArg (fun a : M.toAbSh.presheaf ⟶ N.toAbSh.presheaf =>
        (a.app (op U) s).app p i) hf.symm
    have smul (p : S.pt) (r : R p) (x : M p) :
        (f.app p (r • x) : N p) = r • (f.app p x : N p) := by
      obtain ⟨U, i, t, s, rfl, rfl⟩ := R.sheets.exists_sec₂ M.sheets r x
      obtain ⟨r, rfl⟩ := (e.app U).surjective t
      change (f.app p ((e.app U r • s) p i) : N p) = _
      rw [← hg, ← hg]
      exact congrArg (fun s : N.Sec U => s p i) ((g.val.app (op U)).hom.map_smul r s)
    let f' : M.Hom N := ⟨fun p => { f.app p with map_smul' := smul p }, f.map⟩
    exact ⟨f', SheafOfModules.hom_ext ((PresheafOfModules.toPresheaf _).map_injective hf)⟩

lemma mem_modEssImage (M : SheafOfModules.{max u w} R') (A : AbSh.{u, w} S)
    (d : ∀ U, A.Sec U ≃+ M.val.obj (op U))
    (hd : ∀ ⦃U V : S.Obj⦄ (i : V ⟶ U) x, d V (x.res i) = M.val.restrictₛₗ i.op (d U x)) :
    (e.modFunctor : ModSh.{_, _, w} R ⥤ _).essImage M := by
  let inst (U : S.Obj) : Module (R.Sec U) (A.Sec U) :=
    letI := Module.compHom (M.val.obj (op U)) (e.app U).symm.toRingHom
    (d U).module _
  have act (U : S.Obj) (r : R.Sec U) (x : A.Sec U) :
      d U (r • x) = (e.app U).symm r • d U x := (d U).apply_symm_apply _
  obtain ⟨mod, smul, eq⟩ := A.exists_module R (by
    intro U V i r x
    apply (d V).injective
    rw [hd, act, LinearMap.map_smulₛₗ, act, hd, e.naturality_symm]
    )
  let N : ModSh R := {
    stalk p := A.stalk p
    sheets := A.sheets
    good_zero := A.sheets.good_zero _
    good_add := Sheets.Good.add
    good_neg := Sheets.Good.neg
    good_smul := Sheets.Good.smul }
  refine ⟨N, ⟨isoMk d hd ?_⟩⟩
  intro U r x
  change A.Sec U at x
  exact (congrArg (d U) (Sheets.Hom.ext
    (funext fun p => funext fun i => eq U (e.app U r) x p i))).trans
    ((act U _ x).trans (by rw [RingEquiv.symm_apply_apply]; rfl))

instance instEssSurjModShSheafOfModulesObjModFunctor : (e.modFunctor : ModSh.{_, _, max u w} R ⥤ _).EssSurj where
  mem_essImage M := by
    obtain ⟨A, ⟨d⟩⟩ := Functor.EssSurj.mem_essImage (Site.abFunctor.{u, max u w} S e.topology_eq)
      ((SheafOfModules.toSheaf _).obj M)
    let d' := (sheafToPresheaf _ _).mapIso d
    exact e.mem_modEssImage M A
      (fun U => (d'.app (op U)).addCommGroupIsoToAddEquiv)
      (fun _ _ i x => CategoryTheory.congr_fun (d'.hom.naturality i.op) x)

instance instIsEquivalenceModShSheafOfModulesObjModFunctor : (e.modFunctor : ModSh.{_, _, max u w} R ⥤ _).IsEquivalence := { }

@[implicit_reducible]
def modEquivalence : ModSh.{_, _, max u w} R ≌ SheafOfModules.{max u w} R' :=
  e.modFunctor.asEquivalence

variable {R : RingSh.{u, v} S} {R' : Sheaf J RingCat.{max u v}}
variable (e : Realization R R')

def unitIso : e.modFunctor.obj R.self ≅ SheafOfModules.unit R' :=
  (isoMk (fun U => (e.app U).toAddEquiv)
    (fun _ _ i x => e.naturality i x) (fun U r x => map_mul (e.app U) r x)).symm

end Realization

/-! ## Ring sheaves -/

open Limits

open scoped Realization

@[implicit_reducible]
def presheaf (R : RingSh.{u, v} S) : S.Objᵒᵖ ⥤ CommRingCat.{max u v} where
  obj U := CommRingCat.of (R.Sec U.unop)
  map i := CommRingCat.ofHom (R.res i.unop)
  map_id _ := by ext s p x; exact congrArg (s p) (S.map_id ..)
  map_comp _ _ := by ext s p x; exact congrArg (s p) (S.map_comp ..)

end RingSh

/-! ## Isomorphisms -/

open scoped RingSh.Realization

namespace RingSh.Realization

variable {R : RingSh S} {R' : Sheaf J RingCat} (e : Realization R R')
variable {M N : ModSh.{_, _, w} R}

/-- The sections are unchanged; scalar action transported. -/
def modSec (M : ModSh.{_, _, w} R) (U : S.Obj) :
    (e.modFunctor.obj M).val.obj (op U) ≃+ M.Sec U :=
  AddEquiv.refl _

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Site_Points
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Points and fibers

Our points give a conservative family in the sense of Mathlib.
Identification of our stalks with Mathlib fibers, normalized by
section-to-germ maps (so also applicable when lifting universes).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite
open CategoryTheory.GrothendieckTopology
open scoped ToposInterop

universe u v

namespace Site

variable (S : Site.{u})

@[implicit_reducible]
def fiberUp (p : S.pt) : S.Obj ⥤ Type v where
  obj U := ULift (S.ptOver U p)
  map f := ↾(fun x => ⟨S.map f p x.down⟩)
  map_id _ := by ext; exact S.map_id ..
  map_comp _ _ := by ext; exact S.map_comp ..

instance instIsCofilteredElementsObjFiberUp (p : S.pt) : IsCofiltered (S.fiberUp p).Elements where
  nonempty := by
    obtain ⟨U, y⟩ := S.inhabited p
    exact ⟨(S.fiberUp p).elementsMk U ⟨y.some⟩⟩
  cone_objs X Y := by
    obtain ⟨W,z,f,g,h,k⟩ := S.refine_pair X.2.down Y.2.down
    exact ⟨(S.fiberUp p).elementsMk W ⟨z⟩, ⟨f,ULift.ext _ _ h⟩, ⟨g,ULift.ext _ _ k⟩, trivial⟩
  cone_maps X Y f g := by
    obtain ⟨W,z,i,h,k⟩ := S.refine_eq f.1 g.1 X.2.down (congrArg ULift.down (f.2.trans g.2.symm))
    exact ⟨(S.fiberUp p).elementsMk W ⟨z⟩, ⟨i,ULift.ext _ _ h⟩, by ext; exact k⟩

variable {J : GrothendieckTopology S.Obj} (h : S.topology = J)

@[implicit_reducible]
def toPoint (h : S.topology = J) (p : S.pt) : Point.{max u v} J where
  fiber := S.fiberUp p
  initiallySmall := by apply initiallySmall_of_essentiallySmall
  jointly_surjective _ hr x := by
    rw [← h, S.mem_topology_iff] at hr
    obtain ⟨V,y,f,e,hf⟩ := hr p x.down
    exact ⟨V,f,hf,⟨y⟩,ULift.ext _ _ e⟩

end Site

variable {S : Site.{u}} {J : GrothendieckTopology S.Obj}

namespace AbSh

variable (A : AbSh.{u,v} S) (h : S.topology = J) (p : S.pt)

@[implicit_reducible]
def stalkFunctor : AbSh.{u,v} S ⥤ AddCommGrpCat.{v} where
  obj B := B.stalk p
  map f := AddCommGrpCat.ofHom (f.app p)
  map_id _ := rfl
  map_comp _ _ := rfl

end AbSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_ToposInterop_ExactStalks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exactness at arbitrary universe levels

`Sh` and `AbSh` embed fully faithfully in the ordinary sheaf
categories as the full subcategories with small enough stalks.
These are closed under finite limits and colimits, and the stalk
functors are exact and conservative. The abelian subcategory is
abelian.

We exploit the pullback-like setup:

    concrete sheaves -------> sheaves
          |                      |
          v                      v
    stalks in lower U ------> stalks in higher U

in which both horizontal arrows are fully faithful.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Limits

namespace ToposInterop

variable {C D A B : Type*}
variable [Category* C] [Category* D] [Category* A] [Category* B]
variable {ι : Type*}

variable [Preadditive C] [HasFiniteLimits C] [HasFiniteColimits C] [Abelian D]

@[implicit_reducible]
def abelianBack (F : C ⥤ D) [F.ReflectsIsomorphisms] [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Abelian C :=
  have : ∀ {X Y : C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := by
    intro X Y f
    rw [← isIso_iff_of_reflects_iso _ F]
    exact (Arrow.isIso_iff_isIso_of_isIso
      (Abelian.PreservesCoimageImageComparison.iso F f).hom).mpr (by infer_instance)
  Abelian.ofCoimageImageComparisonIsIso

end ToposInterop

open scoped ToposInterop

universe u v

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_ToposInterop_ChartMaps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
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

namespace Geom

open scoped ToposInterop
open Opposite

universe u v w

variable {S : Site.{u}} {T : Site.{v}}

/-- Chart-level witness that a geometric map induces the usual map on
sheaves for a given functor on charts. The given sections identify
the two inverse images of each representable. -/
structure Models (f : Geom S T) (F : T.Obj ⥤ S.Obj) where
  sec (U : T.Obj) : (f.over U).Sec (F.obj U)
  bijective (U : T.Obj) (p : S.pt) : Function.Bijective (sec U p)
  natural {U V : T.Obj} (i : U ⟶ V) (p : S.pt) (x : S.ptOver (F.obj U) p) :
    T.map i (f p) (sec U p x) = sec V p (S.map (F.map i) p x)

end Geom
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_RingSh_DirectImage
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets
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

@[implicit_reducible]
def pushFunctor : ModSh.{x, a, v} R ⥤ ModSh.{y, b, max x y v} S where
  obj := φ.pushMod
  map := φ.pushHom
  map_id := φ.pushHom_id
  map_comp u v := φ.pushHom_comp v u

@[implicit_reducible]
def pullFunctor : ModSh.{y, b, v} S ⥤ ModSh.{x, a, max a v} R where
  obj := φ.pullMod
  map := φ.pullHom
  map_id := φ.pullHom_id
  map_comp u v := φ.pullHom_comp v u

end RingSh.Map

variable {J : GrothendieckTopology X.Obj} {K : GrothendieckTopology Y.Obj}
variable {R' : Sheaf J RingCat.{z}} {S' : Sheaf K RingCat.{z}}
variable {F : Y.Obj ⥤ X.Obj} [F.IsContinuous K J]

namespace RingSh.Realization

variable (e : Realization R R') (d : Realization S S') (m : f.Models F)
variable (φ : RingSh.Map f S R)

variable (φ' : S' ⟶ (F.sheafPushforwardContinuous RingCat K J).obj R')

/-- The ringed site map represents the given concrete ring map. -/
def Compatible : Prop :=
  ∀ (U : Y.Obj) (s : S'.obj.obj (op U)),
    e.app (F.obj U) (φ'.hom.app (op U) s) = φ.sec (m.sec U) (d.app U s)

/-! ## Pushforward and pullback of modules -/

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_TopSite_Coverage
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! TopSite has the ordinary coverage. Comparison with ordinary sheaves. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TopSite
open CategoryTheory
open scoped ToposInterop

universe v

theorem topology_eq (X : Type) [TopologicalSpace X] :
    (TopSite X).topology = Opens.grothendieckTopology X := by
  ext U R
  rw [(TopSite X).mem_topology_iff, Opens.mem_grothendieckTopology]
  constructor
  · intro h x hx
    obtain ⟨V,y,f,_,hf⟩ := h x ⟨hx⟩
    exact ⟨V,f,hf,y.down⟩
  · intro h x hx
    obtain ⟨V,f,hf,hx'⟩ := h x hx.down
    exact ⟨V,⟨hx'⟩,f,rfl,hf⟩

end OAI.NumberTheory.Transcendence.TopSite
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Sheets_Stalks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp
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

namespace Sheets

variable {C : Type*} [Category.{0} C] {CC : C → Type} {FC : C → C → Type*}
  [∀ M N, FunLike (FC M N) (CC M) (CC N)] [ConcreteCategory C FC]

/-- Identification with a Mathlib (pre)sheaf on sections. -/
structure TopRealization {A : X → Type*} (a : TopSheets A) (F : X.Presheaf C) where
  app (U : Opens X) : ToType (F.obj (op U)) ≃ a.Sec U
  naturality {U V : Opens X} (i : V ⟶ U) s :
    app V (F.map i.op s) = (app U s).res i

namespace TopRealization

variable {A : X → Type*} {a : TopSheets A} {F : X.Presheaf C}
variable (e : TopRealization a F)

lemma naturality_symm {U V : Opens X} (i : V ⟶ U) (s : a.Sec U) :
    (e.app V).symm (s.res i) = F.map i.op ((e.app U).symm s) := by
  apply (e.app V).injective
  rw [Equiv.apply_symm_apply, naturality, Equiv.apply_symm_apply]

variable [HasColimits.{0} C]

def toStalk (x : X) : A x → ToType (F.stalk x) :=
  secLift (a := a) (fun U hx s => F.germ U x hx.down ((e.app U).symm s))
    (fun _ _ i hx s => by rw [naturality_symm, F.germ_res_apply])

lemma toStalk_eval (U : Opens X) (x : X) (hx) (s : a.Sec U) :
    e.toStalk x (s x hx) = F.germ U x hx.down ((e.app U).symm s) :=
  secLift_app _ _ hx s

variable [PreservesFilteredColimits (forget C)]

lemma bijective_toStalk (x : X) : Function.Bijective (e.toStalk x) := by
  constructor
  · intro y z eq
    obtain ⟨U, hx, s, t, rfl, rfl⟩ := a.exists_sec₂ a y z
    rw [e.toStalk_eval U, e.toStalk_eval U] at eq
    obtain ⟨V, hx', i, j, eq'⟩ := F.germ_eq _ _ _ _ _ eq
    rw [← naturality_symm, ← naturality_symm] at eq'
    exact congrArg (fun s : a.Sec V => s x ⟨hx'⟩) ((e.app V).symm.injective eq')
  · intro y
    obtain ⟨U, hx, s, rfl⟩ := F.exists_germ_eq y
    exact ⟨e.app U s x ⟨hx⟩, by rw [e.toStalk_eval, Equiv.symm_apply_apply]⟩

def stalk (x : X) : ToType (F.stalk x) ≃ A x :=
  (Equiv.ofBijective _ (e.bijective_toStalk x)).symm

lemma stalk_germ (U : Opens X) (x : X) (hx : x ∈ U) s :
    e.stalk x (F.germ U x hx s) = e.app U s x ⟨hx⟩ := by
  apply (e.stalk x).symm.injective
  rw [Equiv.symm_apply_apply]
  change _ = e.toStalk _ _
  rw [e.toStalk_eval, Equiv.symm_apply_apply]

lemma exists_germ₂ {D : Type*} [Category.{0} D] {CD : D → Type} {FD : D → D → Type*}
    [∀ M N, FunLike (FD M N) (CD M) (CD N)] [ConcreteCategory D FD]
    [HasColimits.{0} D] [PreservesFilteredColimits (forget D)]
    (F : X.Presheaf C) (G : X.Presheaf D) {x : X} (s : ToType (F.stalk x))
    (t : ToType (G.stalk x)) :
    ∃ (U : Opens X) (hx : x ∈ U) (u : ToType (F.obj (op U))) (v : ToType (G.obj (op U))),
      F.germ U x hx u = s ∧ G.germ U x hx v = t := by
  obtain ⟨U, hx, u, rfl⟩ := F.exists_germ_eq s
  obtain ⟨V, i, hx', v, rfl⟩ := G.exists_le_germ_eq t hx
  exact ⟨V, hx', _, v, F.germ_res_apply (homOfLE i) x hx' u, rfl⟩

lemma stalk_map {B : X → Type*} {b : TopSheets B} {G : X.Presheaf C}
    (d : TopRealization b G) (f : F ⟶ G) (x : X) (g : A x → B x)
    (h : ∀ U hx s, d.app U (f.app (op U) s) x hx = g (e.app U s x hx))
    (s : ToType (F.stalk x)) :
    d.stalk x ((TopCat.Presheaf.stalkFunctor C x).map f s) = g (e.stalk x s) := by
  obtain ⟨U, hx, s, rfl⟩ := F.exists_germ_eq s
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, stalk_germ, stalk_germ, h]

end TopRealization

end Sheets

namespace AbSh

variable (A : AbSh.{0, 0} (TopSite X))

abbrev topPresheaf : X.Presheaf AddCommGrpCat.{0} := A.presheaf

def topRealization : A.sheets.TopRealization A.topPresheaf where
  app U := _root_.Equiv.refl (A.sheets.Sec U)
  naturality _ _ := rfl

/-- Comparison with topological stalks of the presheaf of sections. -/
def topStalk (x : X) : A.topPresheaf.stalk x ≃+ A.stalk x where
  toEquiv := A.topRealization.stalk x
  map_add' s t := by
    obtain ⟨U, hx, u, v, rfl, rfl⟩ := Sheets.TopRealization.exists_germ₂ _ _ s t
    simp only [_root_.Equiv.toFun_as_coe]
    rw [← map_add, A.topRealization.stalk_germ, A.topRealization.stalk_germ,
        A.topRealization.stalk_germ]
    rfl

lemma topStalk_germ (U : Opens X) (x : X) (hx : x ∈ U) (s : A.sheets.Sec U) :
    A.topStalk x (A.topPresheaf.germ U x hx s) = s x ⟨hx⟩ :=
  A.topRealization.stalk_germ U x hx s

variable {A} {B : AbSh.{0, 0} (TopSite X)}

lemma topStalk_map (f : A.Hom B) (x : X) (s : A.topPresheaf.stalk x) :
    B.topStalk x ((TopCat.Presheaf.stalkFunctor _ x).map
      (f.onPresheaf) s) = f.app x (A.topStalk x s) :=
  A.topRealization.stalk_map B.topRealization (f.onPresheaf)
    x (f.app x) (fun _ _ _ => rfl) s

end AbSh

namespace RingSh.Realization

variable {R : RingSh.{0, 0} (TopSite X)} {R' : X.Sheaf RingCat.{0}}
variable (e : Realization R R')

variable (M : ModSh.{0, 0, 0} R)

abbrev topModPresheaf : PresheafOfModules R'.presheaf := (e.modObj M).val

abbrev topModAb : X.Presheaf AddCommGrpCat.{0} := (e.topModPresheaf M).presheaf

/-- Comparison for modules, on underlying abelian groups. -/
def topModStalk (x : X) : (e.topModAb M).stalk x ≃+ M x :=
  M.toAbSh.topStalk x

lemma topModStalk_germ (U : Opens X) (x : X) (hx : x ∈ U) s :
    e.topModStalk M x ((e.topModAb M).germ U x hx s) = e.modSec M U s x ⟨hx⟩ :=
  M.toAbSh.topStalk_germ U x hx s

section CommRing

variable {R' : X.Sheaf CommRingCat.{0}}
  (e : Realization R ((sheafCompose _ (forget₂ _ RingCat)).obj R'))
  (M : ModSh.{0, 0, 0} R)

abbrev topModCommRing :
    PresheafOfModules (R'.presheaf ⋙ forget₂ _ RingCat) := e.topModPresheaf M

abbrev topModCommAb : X.Presheaf AddCommGrpCat.{0} := (e.topModCommRing M).presheaf

lemma topModStalk_smul_comm (x : X) (ρ : R'.presheaf.stalk x → R x)
    (h : ∀ U hx u, ρ (R'.presheaf.germ U x hx u) = e.app U u x ⟨hx⟩)
    (r : R'.presheaf.stalk x) (s : (e.topModCommAb M).stalk x) :
    e.topModStalk M x (show (e.topModCommAb M).stalk x from r • s) =
    ρ r • e.topModStalk M x s := by
  obtain ⟨U, hx, u, v, rfl, rfl⟩ := Sheets.TopRealization.exists_germ₂ _ _ r s
  rw [← (e.topModCommRing M).germ_smul x U hx u v, h]
  erw [e.topModStalk_germ M U x hx, e.topModStalk_germ M U x hx]
  rfl

end CommRing

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_TopSite_FunctorComparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Identification with pull and push of TopCat sheaves.
For pullback at higher coefficient universes than the TopCat API,
apply the general `pullbackIso` / `pullbackAbIso` for site functors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TopSite

open CategoryTheory TopologicalSpace
open scoped ToposInterop

universe v

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

def model : (map f.hom).Models (Opens.map f) where
  sec _ := ⟨fun _ x => x, fun _ _ _ => trivial⟩
  bijective _ _ := Function.bijective_id
  natural _ _ _ := rfl

end OAI.NumberTheory.Transcendence.TopSite
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_RingSh_SchemeModules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

variable {X Y Z : Scheme.{0}}


namespace AlgebraicGeometry.Scheme

local instance instIsRightAdjointSheafOfModulesOpensCarrierCarrierCommRingCatRingCatSheafPushforwardToRingCatSheafHom_solutions_r35ec9d_1 (f : X ⟶ Y) : (SheafOfModules.pushforward.{0} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
variable (X)

@[implicit_reducible]
def ringRealization : RingSh.Realization X.𝒪 X.ringCatSheaf where
  topology_eq := TopSite.topology_eq X
  app := X.secEquiv
  naturality := X.secEquiv_res

def modEquivalence : ModSh.{0, 0, 0} X.𝒪 ≌ X.Modules :=
  X.ringRealization.modEquivalence

abbrev modFunctor := X.modEquivalence.functor

def modUnitIso :
    X.modFunctor.obj X.𝒪.self ≅ .unit X.ringCatSheaf :=
  X.ringRealization.unitIso

variable (M : ModSh.{0, 0, 0} X.𝒪)

/-- Sections comparison. -/
def modSec (U : X.Opens) : Γ(X.modFunctor.obj M, U) ≃+ M.Sec U :=
  X.ringRealization.modSec M U

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.RingSh.Realization

local instance instIsRightAdjointSheafOfModulesOpensCarrierCarrierCommRingCatRingCatSheafPushforwardToRingCatSheafHom_solutions_r35ec9d_2 (f : X ⟶ Y) : (SheafOfModules.pushforward.{0} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
/-- The Mathlib `PresheafOfModules` stalk action, for Scheme.Modules. -/
scoped instance instModuleOsCarrierStalkAbPresheaf (M : X.Modules) (x : X) :
    Module (X.Os x) (M.presheaf.stalk x) :=
  let M' : PresheafOfModules (X.presheaf ⋙ forget₂ _ RingCat) := M.val
  inferInstanceAs (Module (X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk M'.presheaf x))

end OAI.NumberTheory.Transcendence.RingSh.Realization

namespace AlgebraicGeometry.Scheme

local instance instIsRightAdjointSheafOfModulesOpensCarrierCarrierCommRingCatRingCatSheafPushforwardToRingCatSheafHom_solutions_r35ec9d_3 (f : X ⟶ Y) : (SheafOfModules.pushforward.{0} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
variable (X) (M : ModSh.{0, 0, 0} X.𝒪)

/-- Stalks comparison. -/
def modStalk (x : X) : (X.modFunctor.obj M).presheaf.stalk x ≃ₗ[X.Os x] M x where
  toAddEquiv := X.ringRealization.topModStalk M x
  map_smul' r s := X.ringRealization.topModStalk_smul_comm
    (R' := X.sheaf) M x (fun y => y) (fun _ _ _ => rfl) r s

lemma modStalk_germ (U : X.Opens) (x : X) (hx : x ∈ U) s :
    X.modStalk M x ((X.modFunctor.obj M).presheaf.germ U x hx s) =
      X.modSec M U s x ⟨hx⟩ :=
  X.ringRealization.topModStalk_germ M U x hx s

variable {M} {N : ModSh.{0, 0, 0} X.𝒪}

lemma modStalk_map (f : M.Hom N) (x : X) s :
    X.modStalk N x ((TopCat.Presheaf.stalkFunctor _ x).map
      (X.modFunctor.map f).mapPresheaf s) = f x (X.modStalk M x s) :=
  AbSh.topStalk_map f.toAbSh x s

namespace Hom

local instance instIsRightAdjointSheafOfModulesOpensCarrierCarrierCommRingCatRingCatSheafPushforwardToRingCatSheafHom_solutions_r35ec9d_4 (f : X ⟶ Y) : (SheafOfModules.pushforward.{0} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
variable {X} (f : X ⟶ Y)

theorem map𝒪_compatible : X.ringRealization.Compatible Y.ringRealization
    (TopSite.model f.base) f.map𝒪 f.toRingCatSheafHom :=
  f.secEquiv_app

end Hom

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_LogFam_DifferentialSheaf
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite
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

/-- Type of derivations for a Mathlib sheaf of modules. -/
abbrev RelDerivation (M : X.Modules) :=
  PresheafOfModules.Derivation (F := TopologicalSpace.Opens.map f.base) M.val f.c

namespace RelDerivation

variable {f} {M N P : X.Modules}

def post (d : RelDerivation f M) (u : M ⟶ N) : RelDerivation f N :=
  d.postcomp u.val

/-- Universal property of Kähler differential sheaf. -/
def Universal (d : RelDerivation f M) : Prop :=
  ∀ N, Function.Bijective (d.post (N := N))

end RelDerivation

variable {f} {M N : ModSh.{0,0,0} X.𝒪} {P : PrelogSh X.𝒪} {Q : PrelogSh S.𝒪}
  {φ : Q.Map P f.map𝒪}

abbrev ODer (φ : Q.Map P f.map𝒪) (N : ModSh X.𝒪) :=
  (DiffSh.rel φ).OrdinaryDerivation N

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

@[no_expose] def relativeDx (φ : Q.Map P f.map𝒪) :
    RelDerivation f (X.modFunctor.obj (DiffSh.rel φ).omega) :=
  toRel (DiffSh.rel φ).derivation.ordinary

end AlgebraicGeometry.Scheme
end
end
end


