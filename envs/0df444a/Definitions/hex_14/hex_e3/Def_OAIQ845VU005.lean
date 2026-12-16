-- Prove2me | Definitions.hex_14.hex_e3.Def_OAIQ845VU005
-- name    : OAIQ845VU005
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T05:58:42.994027+00:00
-- url     : https://prove2.me/theorems/14e3fee5-c913-5741-89ae-329cb9540712
-- title:
--   Definitions bundle OAIQ845VU005 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1110 declarations of OpenAI's Lean: 267 definitions, 29 inductive types or structures, 66 instances and 748 theorems. The definitions and types are `AlgebraicGeometry.IsAffineOpen.affineData`, `AlgebraicGeometry.IsAffineOpen.genericPt`, `AlgebraicGeometry.IsProjective`, `AlgebraicGeometry.IsQuasiProjective`, `AlgebraicGeometry.PSpace.HasCoords`, `AlgebraicGeometry.PSpace.HasCoords.line`, `AlgebraicGeometry.PSpace.HasCoords.unit`, `AlgebraicGeometry.PSpace.Incidence`, `AlgebraicGeometry.PSpace.O1`, `AlgebraicGeometry.PSpace.X`, `AlgebraicGeometry.PSpace.Xatlas`, `AlgebraicGeometry.PSpace.relO1`, `AlgebraicGeometry.PSpace.relX`, `AlgebraicGeometry.PSpace.segre`, `AlgebraicGeometry.ProjectiveLine.Lands`, `AlgebraicGeometry.ProjectiveLine.Lands.coord`, `AlgebraicGeometry.ProjectiveLine.chart`, `AlgebraicGeometry.ProjectiveLine.ratio`, `AlgebraicGeometry.SFT.CModel`, `AlgebraicGeometry.SFT.CModel.Enlarge`, `AlgebraicGeometry.SFT.CModel.Ext`, `AlgebraicGeometry.SFT.CModel.ofOpen`, `AlgebraicGeometry.SFT.Cart.x`, `AlgebraicGeometry.SFT.Compactifiable`, `AlgebraicGeometry.SFT.Hom.x`, `AlgebraicGeometry.SFT.TruePair`, `AlgebraicGeometry.SFT.XHom`, `AlgebraicGeometry.SFT.XHom.comp`, `AlgebraicGeometry.SFT.XHom.ofId`, `AlgebraicGeometry.SFT.XHom.post`, `AlgebraicGeometry.SFT.XHom.pre`, `AlgebraicGeometry.SFT.anConj`, `AlgebraicGeometry.SFT.closedImm`, `AlgebraicGeometry.SFT.closedModel`, `AlgebraicGeometry.SFT.closedSub`, `AlgebraicGeometry.SFT.ratPt`, `AlgebraicGeometry.SFT.sectionEquiv`, `AlgebraicGeometry.Scheme.AmpleUnit`, `AlgebraicGeometry.Scheme.Fn`, `AlgebraicGeometry.Scheme.Hom.An` and 256 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Deep_Comonad_Algebra`, `Transcendence_Deep_Comonad_Basic`, `Transcendence_Deep_Comonad_Geom`, `Transcendence_Deep_Frob_Scheme`, `Transcendence_Deep_ProjectiveLine_Gm`, `Transcendence_Deep_ProjectiveLine_Line`, `Transcendence_Geo_An_Basic`, `Transcendence_Geo_An_Conj`, `Transcendence_Geo_An_Eval`, `Transcendence_Geo_An_Plots`, `Transcendence_Geo_An_Polynomial`, `Transcendence_Geo_An_Proper`, `Transcendence_Geo_An_Separated`, `Transcendence_Geo_Analytic_Conjugate`, `Transcendence_Geo_Analytic_SCV`, `Transcendence_Geo_Blowup_AffineSpace`, `Transcendence_Geo_Blowup_Basic`, `Transcendence_Geo_Blowup_Construction`, `Transcendence_Geo_Blowup_Projection`, `Transcendence_Geo_Blowup_Projective`, `Transcendence_Geo_Blowup_Proper`, `Transcendence_Geo_Blowup_Smooth`, `Transcendence_Geo_Cx_Basic`, `Transcendence_Geo_Deligne_Excise`, `Transcendence_Geo_Ideal_Basic`, `Transcendence_Geo_Ideal_Colon`, `Transcendence_Geo_Ideal_FG`, `Transcendence_Geo_Ideal_Line`, `Transcendence_Geo_Ideal_Smooth`, `Transcendence_Geo_Ideal_Sp`, `Transcendence_Geo_Log_AssocSh`, `Transcendence_Geo_Log_Chart`, `Transcendence_Geo_Log_LogSch`, `Transcendence_Geo_Log_PrelogSh`, `Transcendence_Geo_ModSh_Defs`, `Transcendence_Geo_ModSh_Map`, `Transcendence_Geo_ModSh_Sections`, `Transcendence_Geo_ModSh_Sub`, `Transcendence_Geo_ModSh_Top`, `Transcendence_Geo_ModSh_TopMap`, `Transcendence_Geo_PD_Defs`, `Transcendence_Geo_PD_Smooth`, `Transcendence_Geo_Point_AChart`, `Transcendence_Geo_Point_Basic`, `Transcendence_Geo_Point_Cart`, `Transcendence_Geo_Point_Limits`, `Transcendence_Geo_Point_Local`, `Transcendence_Geo_Point_Residue`, `Transcendence_Geo_Point_SFT`, `Transcendence_Geo_Point_Section`, `Transcendence_Geo_Point_Sub`, `Transcendence_Geo_Proj_Ample`, `Transcendence_Geo_Proj_BaseChange`, `Transcendence_Geo_Proj_Chart`, `Transcendence_Geo_Proj_Defs`, `Transcendence_Geo_Proj_Line`, `Transcendence_Geo_Proj_LinePull`, `Transcendence_Geo_Proj_LineScheme`, `Transcendence_Geo_Proj_Projective`, `Transcendence_Geo_Proj_Segre`, `Transcendence_Geo_Proj_Tautological`, `Transcendence_Geo_Proj_Twist`, `Transcendence_Geo_Proj_UnitOpen`, `Transcendence_Geo_QC_AffineModel`, `Transcendence_Geo_QC_Scheme`, `Transcendence_Geo_Scheme_Sheaf`, `Transcendence_Geo_Scheme_Stalk`, `Transcendence_Geo_Smooth_Affine`, `Transcendence_Geo_Smooth_Basic`, `Transcendence_Geo_Smooth_Closed`, `Transcendence_Geo_Smooth_Criterion`, `Transcendence_Geo_Smooth_Defs`, `Transcendence_Geo_Smooth_Difference`, `Transcendence_Geo_Smooth_Dimension`, `Transcendence_Geo_Smooth_DimensionSmooth`, `Transcendence_Geo_Smooth_NilLift`, `Transcendence_Geo_Smooth_Rdim`, `Transcendence_Geo_Smooth_RegularSmooth`, `Transcendence_Geo_Smooth_RingBasic`, `Transcendence_Geo_Smooth_RingCriterion`, `Transcendence_Geo_Smooth_RingTangent`, `Transcendence_Geo_Smooth_SNCBasic`, `Transcendence_Geo_Smooth_SNCExponent`, `Transcendence_Geo_Smooth_Tangent`, `Transcendence_Geo_Smooth_TangentDefs`, `Transcendence_Geo_TopSite_Basic`, `Transcendence_Geo_TopSite_Local`, `Transcendence_Geo_TopSite_Reg`, `Transcendence_Geo_Topos_AbArrow`, `Transcendence_Geo_Topos_Basic`, `Transcendence_Geo_Topos_CxSh`, `Transcendence_Geo_Topos_Geom`, `Transcendence_Geo_Topos_Quotient`, `Transcendence_PeriodRelations_CompactSupports_Compactification`, `Vojta_Geometry_Scheme_FunctionField`.
--
--   **Imports.** It imports the bundles `OAIQ845VU000` and `OAIQ845VU001` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ845VU010`, `OAIQ845VU011`, `OAIQ845VU012`, `OAIQ845VU013` and `OAIQ845VU014`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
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
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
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
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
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
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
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
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_04.hex_6e.Def_OAIQ845VU000
import Definitions.hex_92.hex_03.Def_OAIQ845VU001

section
-- module Solutions.OAIQ845VU.Transcendence_Deep_Comonad_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Geom.comp_id _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.Geom.id_comp _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.res_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.id_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkGlobal_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkSec_app _root_.OAI.NumberTheory.Transcendence.Sheets.regOn_univ _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Germs of arbitrary sections

For a site with points and a family `A` indexed by its points, `G A` is the
family of germs of arbitrary sections of `A`. This is the comonad of the
Godement resolution. Its coalgebras are sheaves.

This file develops the elementary germ calculus and comonad operations.

* `Site.G A`, `germ`, `lift` invariant under restriction,
  elimination via `inductionOn` (also subscripts `₂`, `₃`, `₄` for tuples).
* `map`, `map₂`, `global`, `pair`, `Pred` (germ of a relation).
* `extract`, `dup` and comonad identities.
* `Sheets.coact`, `Sheets.ofCoalgebra` are mutually inverse.
* `Sheets.map_iff_coact`: sheaf maps = coalgebra homs.
* `Site.G.sheets`: right adjoint of stalks (`skyEquiv`).

One use is constructing new sheaves whose stalks are defined by some universal
property in a finitary algebraic category (e.g. tensor product):
`G` preserves the algebraic structure, so `coact` and its laws are induced by
the universal property.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory
universe u v

variable {S : Site.{u}} {A : S.pt → Type v}

open Site (G)

/-! ## Coinduced sheaves -/

namespace Site.G
variable {B : S.pt → Type*} {C : S.pt → Type*}

theorem sheets_map₂ (f : ∀ p, A p → B p → C p) :
    (sheets A).Map₂ (sheets B) (sheets C) (fun _ => map₂ f) :=
  ((sheets A).map₂_iff_coact ..).2 (by simp [dup_map₂])

theorem sheets_global (f : ∀ p, A p) : (sheets A).Global (global f) :=
  ((sheets A).global_iff_coact _).2 (by simp)

end Site.G
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Deep_Comonad_Algebra
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Geom.comp_id _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.Geom.id_comp _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.res_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.id_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkGlobal_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkSec_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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

section
variable [∀ q, IntCast (A q)]

theorem global_intCast (n : ℤ) : global (A := A) (fun q => (n : A q)) p = n := rfl

end

instance instAddGroupWithOne [∀ q, AddGroupWithOne (A q)] : AddGroupWithOne (G A p) where
  intCast_ofNat n := by
    change ((n : ℤ) : G A p) = n
    rw [← global_intCast, ← global_natCast]
    simp
  intCast_negSucc n := by
    change ((Int.negSucc n : ℤ) : G A p) = -((n+1 : ℕ) : G A p)
    rw [← global_intCast, ← global_natCast, ← global_neg]
    simp

instance instMonoidWithZero [∀ q, MonoidWithZero (A q)] : MonoidWithZero (G A p) where

instance instNonUnitalSemiring [∀ q, NonUnitalSemiring (A q)] : NonUnitalSemiring (G A p) where

instance instSemiring [∀ q, Semiring (A q)] : Semiring (G A p) where

instance instRing [∀ q, Ring (A q)] : Ring (G A p) where

instance instCommRing [∀ q, CommRing (A q)] : CommRing (G A p) where


/-! ## Maps -/

section Ring
variable [∀ q, Semiring (A q)] [∀ q, Semiring (B q)]

theorem mapRingHom_apply (f : ∀ q, A q →+* B q) (a : G A p) :
    mapRingHom f a = G.map (fun q => f q) a := rfl

end Ring

/-! ## Additive sheaves -/

instance instAdditiveSheets [∀ q, AddCommGroup (A q)] : Sheets.Additive (sheets A) where
  zero := sheets_global (fun _ => 0)
  add := sheets_map₂ (fun _ => (· + ·))
  neg := sheets_map (fun _ => (- ·))

end OAI.NumberTheory.Transcendence.Site.G
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Topos_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Core API. Generation from a basis; chart and constant sheaves;
sections are maps from chart sheaves; abelian group structure. -/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : S.Obj}

def Sh.const (S : Site) (X : Type*) : Sh S := ⟨_, Sheets.const S X⟩

namespace Sheets

def evalAdd (a : Sheets A) [∀ p, AddCommGroup (B p)] (b : Sheets B) [b.Additive]
    (p : S.pt) (x : A p) : a.Hom b →+ B p where
  toFun f := f p x
  map_zero' := rfl
  map_add' _ _ := rfl

end Sheets

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Topos_Geom
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse image along a geometric map

A map is specified by points-to-points and by the inverse image on charts
(over those points). To pull a sheaf back, compose on stalks; as generators,
use all composites with sections of the inverse images of charts.
-/

section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

namespace Geom

variable {R : Site} {S : Site} {T : Site}
variable (f : Geom S T)
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {D : S.Obj}

lemma pull_const (X : Type*) : f.pullSheets (Sheets.const T X) = Sheets.const S X :=
  Eq.symm <| Sheets.eq_of_le <| Sheets.map_from_const fun x => f.pull_global (Sheets.global_const T x)

end Geom

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Deep_Comonad_Geom
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Functoriality across sites of the Godement comonad

We construct the maps `gMap` that move germs through a geometric morphism,
and prove compatibility with the comonad structure, coalgebras, base change,
and algebra.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site (G)
open CategoryTheory

namespace Geom

variable {R : Site} {S : Site} {T : Site}
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable (f : Geom S T)
variable {p : S.pt} {U : T.Obj} {D : S.Obj}

theorem coact_pull (a : Sheets A) (p : S.pt) (x : A (f p)) :
    (f.pullSheets a).coact p x = f.gMap (a.coact (f p) x) := by
  obtain ⟨U, v, s, e, hs, rfl⟩ := a.coact_repr (f p) x
  rw [e]
  obtain ⟨_, _, u, hu, rfl⟩ := (f.over U).exists_good v
  rw [f.gMap_germ_good _ hu]
  exact (f.pullSheets a).coact_good (f.pull_good hu hs) _

theorem comp_gMap (g : Geom R S) (p : R.pt) (a : G A (f (g p))) :
    (f.comp g).gMap (p := p) a = g.gMap (f.gMap a) := by
  induction a using G.inductionOn with | _ U s x =>
  rw [f.gMap_germ, g.gMap_map]
  exact congrArg (G.map (fun q => s (f (g q)))) (g.coact_pull (f.over U) p x)

/-! ## Germ maps over a geometric morphism -/

variable {X : S.pt → Type*} {Y : S.pt → Type*}

variable (m : ∀ p, A (f p) → X p)

theorem map_gOver (n : ∀ q, X q → Y q) (a : G A (f p)) :
    G.map n (f.gOver m a) = f.gOver (fun q x => n q (m q x)) a :=
  G.map_map ..

theorem gOver_map (k : ∀ q, B q → A q) (a : G B (f p)) :
    f.gOver m (G.map k a) = f.gOver (fun q x => m q (k (f q) x)) a := by
  simp [gOver, gMap_map, G.map_map]

theorem map_pull_iff_coact (a : Sheets A) (b : Sheets X) :
    (f.pullSheets a).Map b m ↔
    ∀ p x, b.coact p (m p x) = f.gOver m (a.coact (f p) x) := by
  rw [Sheets.map_iff_coact]
  simp [coact_pull, gOver]

theorem gOver_gOver {Z : R.pt → Type*} (g : Geom R S)
    (n : ∀ q, X (g q) → Z q) (p : R.pt) (a : G A (f (g p))) :
    g.gOver n (f.gOver m a) =
    (f.comp g).gOver (fun q x => n q (m (g q) x)) (p := p) a := by
  unfold gOver
  erw [gMap_map, G.map_map]
  exact congrArg _ (f.comp_gMap g p a).symm

def gOverRingHom [∀ q, Semiring (A q)] [∀ p, Semiring (X p)]
    (h : ∀ p, A (f p) →+* X p) : G A (f p) →+* G X p where
  __ := f.gOverMulHom (fun p => (h p).toMonoidHom)
  __ := f.gOverAddHom (fun p => (h p).toAddMonoidHom)

theorem gOverRingHom_apply [∀ q, Semiring (A q)] [∀ p, Semiring (X p)]
    (h : ∀ p, A (f p) →+* X p) (a : G A (f p)) :
    f.gOverRingHom h a = f.gOver (fun p => h p) a := rfl

end Geom

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Point_Basic
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Points of a scheme

We use the syntax `X.pt A` for the type of A-valued points of X.
Working with the functor of points lets us do diagram chases with schemes
by elementwise reasoning over variable rings.
-/

section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {R S A B C : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]

namespace Sp

def ptEquiv : (Sp R).pt A ≃ (R →+* A) where
  toFun := Scheme.pt.toRingHom
  invFun := pt
  left_inv := pt_toRingHom
  right_inv := toRingHom_pt

end Sp

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Scheme_Stalk
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pointwise regular functions on a scheme

We use Mathlib's scheme and structure sheaf unchanged. For faster elaboration,
`X.Os x` is a short synonym for the stalk of the structure sheaf at `x`.
We also work pointwise: a raw function (`X.Raw`) assigns each point an arbitrary
element of its stalk. There is a local predicate `X.RegAt` of regularity at a point.
-/

section
noncomputable section
namespace AlgebraicGeometry.Scheme
universe u
open CategoryTheory Filter Topology

variable (X : Scheme.{u})

variable {X} {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

namespace Hom

instance instIsLocalHomOsRingHomMapOs' (x : X) (y : Y) (h : f x = y) : IsLocalHom (f.mapOs' x y h) := by
  subst y
  exact inferInstanceAs <| IsLocalHom (f.mapOs x)

lemma comp_mapOs' (x : X) (y : Y) (z : Z) (h : f x = y) (i : g y = z) :
    (f ≫ g).mapOs' x z ((congrArg g h).trans i) =
      (f.mapOs' x y h).comp (g.mapOs' y z i) := by
  subst y z; exact f.comp_mapOs g x

end Hom

variable (X)

variable {X} {x : X} {s t : X.Raw}

lemma RegAt.exists_regOn (h : X.RegAt x s) : ∃ U : X.Opens, x ∈ U ∧ X.RegOn U s := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact ⟨U, hx, fun _ hy ↦ ⟨U, hy, a, ha⟩⟩

variable {U : Set X}

lemma RegAt.sub (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s - t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a - b, fun y hy ↦ by rw [Pi.sub_apply, ha y hy, hb y hy, map_sub]⟩

variable (X)

variable {X}

lemma RegAt.exists_inv (h : X.RegAt x s) (u : IsUnit (s x)) :
    ∃ t, X.RegAt x t ∧ ∀ᶠ y in 𝓝 x, s y * t y = 1 := by
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp u
  obtain ⟨t, ht, rfl⟩ := X.exists_regAt a
  exact ⟨t, ht, (h.mul ht).eventuallyEq (X.regAt_one x) ha⟩

lemma RegAt.eventually_isUnit (h : X.RegAt x s) (u : IsUnit (s x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (s y) := by
  obtain ⟨t, _, ht⟩ := h.exists_inv u
  exact ht.mono fun _ e ↦ isUnit_iff_exists_inv.mpr ⟨_, e⟩

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Point_Local
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Points valued in a local ring

Here we spell out a working interface between points (`X.pt`) and stalks
(`X.Os`), including evaluation of raw functions and regularity. The results
are classical; we build directly on Mathlib's `fromSpecStalk` API.

`x.support` (for `x : X.pt A` with A local) is the image of the closed point,
i.e., the point in the underlying space of X that we picture as
"where x lives". We can evaluate there in multiple ways:

* `x.eval` evaluates raw functions
* `x.evalOs`, `x.evalOs'` are for evaluation on the stalk itself
* `X.ptOs y` is the tautological local point at y with values in the stalk

Support and evaluation on all raw functions are natural with respect to
local maps of local rings. Evaluation of regular functions is natural
with respect to arbitrary maps of local rings.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

namespace Scheme

lemma Hom.pt_injective (f : X ⟶ Y) [Mono f] : Function.Injective (f.pt : X.pt A → _) :=
  fun _ _ h => pt.ext <| (cancel_mono f).mp (congrArg pt.hom h)

namespace pt

variable [IsLocalRing A] [IsLocalRing B]

instance instIsLocalHomOsSupportRingHomEvalOs (x : X.pt A) : IsLocalHom x.evalOs :=
  isLocalHom_stalkClosedPointTo' x.hom


lemma evalOs'_rfl (x : X.pt A) : x.evalOs' _ rfl = x.evalOs := rfl

instance instIsLocalHomOsRingHomEvalOs' (x : X.pt A) (y : X) (h : x.support = y) : IsLocalHom (x.evalOs' y h) := by
  subst y; rw [evalOs'_rfl]; infer_instance

lemma eq_of_evalOs' (x x' : X.pt A) (y : X) (h : x.support = y) (h' : x'.support = y)
    (e : x.evalOs' y h = x'.evalOs' y h') : x = x' := by
  exact (x.ptOs_map_evalOs' y h).symm.trans ((congrArg _ e).trans (x'.ptOs_map_evalOs' y h'))

lemma eval_congr (x : X.pt A) {s t : X.Raw} (h : s x.support = t x.support) :
    x.eval s = x.eval t :=
  congrArg x.evalOs h

lemma eq_of_eval_reg (x x' : X.pt A) (h : x.support = x'.support)
    (e : ∀ s : X.Raw, X.RegAt x.support s → x.eval s = x'.eval s) : x = x' := by
  apply eq_of_evalOs' _ _ _ rfl h.symm
  apply RingHom.ext
  intro a
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  simpa only [x.eval_def' _ rfl, x'.eval_def' _ h.symm] using e s hs

lemma mem_range_pt_iff (f : Y ⟶ X) [IsOpenImmersion f] (x : X.pt A) :
    x ∈ Set.range f.pt ↔ x.support ∈ Set.range f := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.support, rfl⟩
  · exact fun h => ⟨_, x.pt_lift f h⟩

end pt

lemma Hom.ext_ptOs (f g : X ⟶ Y) (h : ∀ x : X, f.pt (X.ptOs x) = g.pt (X.ptOs x)) :
    f = g := by
  have hb (x : X) : f x = g x := by
    simpa using congrArg Scheme.pt.support (h x)
  refine Hom.ext (by ext x; exact hb x) fun U => ?_
  ext s
  apply X.germOs_ext
  intro x hx
  rw [ConcreteCategory.comp_apply, X.germOs_res]
  have h' : f x ∈ U := by rw [hb]; exact hx
  let t := Y.rawOf U s
  have H : (f.pt (X.ptOs x)).eval t = (g.pt (X.ptOs x)).eval t := by rw [h]
  change g x ∈ U at hx
  dsimp only [t] at H
  rw [pt.eval_pt, pt.eval_pt, pt.eval_ptOs, pt.eval_ptOs, Hom.rawMap_apply,
    Hom.rawMap_apply, Y.rawOf_apply s h', Y.rawOf_apply s hx,
    Hom.mapOs_germOs, Hom.mapOs_germOs] at H
  exact H

lemma Hom.ext_local_pt (f g : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A), f.pt x = g.pt x) :
    f = g :=
  f.ext_ptOs g (fun _ => h _)

end Scheme

/-! ## Raw coordinates for spectra -/

namespace Scheme.Hom

lemma comp_spCoord (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    (f ≫ g).spCoord r = f.rawMap (g.spCoord r) := by
  rw [spCoord_def, comp_rawMap]; rfl

lemma ext_spCoord (f g : X ⟶ Sp R) (h : ∀ r, f.spCoord r = g.spCoord r) : f = g := by
  apply ext_local_pt
  intro A _ _ x
  refine Sp.ptEquiv.injective (RingHom.ext fun r => ?_)
  change (f.pt x).toRingHom r = _
  rw [← eval_spCoord, h, eval_spCoord]; rfl

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_ModSh_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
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

namespace RingSh

variable (R : RingSh S)

abbrev Good {U : S.Obj} := R.sheets.Good (U := U)

/-- The regular module over a sheaf of rings. -/
abbrev self : ModSh R where
  stalk := R
  sheets := R.sheets
  good_zero := R.good_zero
  good_add := R.good_add
  good_neg := R.good_neg
  good_smul := R.good_mul

end RingSh

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_ModSh_Sections
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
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

variable {a : Sheets A} {b : Sheets B} {U : S.Obj}

section

variable [∀ p, SMul (A p) (B p)] [hs : a.HasSMul b]

lemma Good.smul {s : S.Fam A U} {t : S.Fam B U}
    (h : a.Good s) (h' : b.Good t) : b.Good (s • t) :=
  hs.smul h h'

end

end Sheets

variable {R : RingSh S}

variable {U V : S.Obj} {E : S.pt → Type*} {e : Sheets E}
open CategoryTheory

namespace ModSh.Equiv

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}

noncomputable def ofBijective (f : M.Hom N) (h : ∀ p, Function.Bijective (f p)) :
    M.Equiv N where
  stalk p := LinearEquiv.ofBijective (f p) (h p)
  good := f.good

end ModSh.Equiv

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_ModSh_Map
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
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

namespace RingSh.Map

variable (φ : Map f S R)

lemma rawMap_apply (s : S.Raw) (p : X.pt) : φ.rawMap s p = φ p (s (f p)) := rfl

/-- Stalk map with specified target point. -/
def stalk' (p : X.pt) (q : Y.pt) (h : f p = q) : S q →+* R p :=
  h ▸ φ p

lemma ext_raw {φ ψ : Map f S R} (h : ∀ s, φ.rawMap s = ψ.rawMap s) : φ = ψ := by
  classical
  ext p v
  let s := Function.update (0 : S.Raw) (f p) v
  simpa only [rawMap_apply, s, Function.update_self] using congrFun (h s) p

end RingSh.Map

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Log_PrelogSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
attribute [-simp] _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.IsStrict.desc_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.apply_inv _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_id _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.inv_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.liftAssoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_unit _root_.OAI.NumberTheory.Transcendence.Prelog.α_toAssoc _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaf pre-log structures

All on concrete sites. `P : PrelogSh A` has `P.stalk p : Prelog (A p)`,
with sheets on the monoids `P.M`. `P.IsLog` is the usual log condition
(checked on stalks; we also prove on sections). Over any ringed geometry
`a : RingSh.Map f A B`, a morphism is `φ : P.Map Q a`; `φ.stalk p`
is the pre-log ring morphism and `φ.map p` the monoid morphism.
`φ.rawMap` works like `RingSh.Map.rawMap`, allowing commutative square statements
without base equality transports.

Use `def`, not abbrev, when defining a `PrelogSh` (compare `RingSh` advice).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

universe u v w

structure PrelogSh {X : Site.{u}} (A : RingSh.{u,v} X) where
  stalk (p : X.pt) : Prelog.{v,w} (A p)
  sheets : Sheets (fun p => (stalk p).M)
  hasMul : sheets.HasMul
  good : sheets.Map A.sheets (fun p => (stalk p).α)

attribute [instance] PrelogSh.hasMul

namespace PrelogSh

variable {X : Site} {Y : Site} {Z : Site}
variable {A : RingSh X} {B : RingSh Y} {C : RingSh Z}
variable {f : Geom Y X} {g : Geom Z Y}

variable (P : PrelogSh A)

abbrev M (p : X.pt) := (P.stalk p).M
abbrev α (p : X.pt) := (P.stalk p).α

def IsLog : Prop := ∀ p, (P.stalk p).IsLog

abbrev Fam := X.Fam P.M
abbrev Good {U : X.Obj} := P.sheets.Good (U := U)
abbrev Raw := ∀ p, P.M p

/-- `α` on discontinuous sections. -/
def raw : P.Raw →* A.Raw where
  toFun x p := P.α p (x p)
  map_one' := funext fun p => map_one (P.α p)
  map_mul' _ _ := funext fun p => map_mul (P.α p) _ _

def Injective : Prop := ∀ p, Function.Injective (P.α p)

/-- Morphism over a ringed geometry. -/
@[ext]
structure Map (Q : PrelogSh B) (a : RingSh.Map f A B) where
  stalk (p : Y.pt) : (P.stalk (f p)).Hom (Q.stalk p) (a p)
  good : (f.pullSheets P.sheets).Map Q.sheets (fun p => (stalk p).map)

variable {P}
variable {Q : PrelogSh B} {R : PrelogSh C}
variable {a : RingSh.Map f A B} {b : RingSh.Map g B C}

namespace Map

variable (ψ : Q.Map R b) (φ : P.Map Q a)

abbrev map (p : Y.pt) := (φ.stalk p).map

lemma comm (p : Y.pt) (m : P.M (f p)) :
    Q.α p (φ.map p m) = a p (P.α (f p) m) :=
  (φ.stalk p).comm m

def rawMap : P.Raw →* Q.Raw where
  toFun x p := φ.map p (x (f p))
  map_one' := funext fun p => map_one (φ.map p)
  map_mul' _ _ := funext fun p => map_mul (φ.map p) _ _

lemma rawMap_apply (x : P.Raw) (p : Y.pt) :
    φ.rawMap x p = φ.map p (x (f p)) := rfl

@[simp] lemma comm_raw (x : P.Raw) :
    Q.raw (φ.rawMap x) = a.rawMap (P.raw x) :=
  funext fun p => φ.comm p _

def stalk' (p : Y.pt) (q : X.pt) (e : f p = q) :
    (P.stalk q).Hom (Q.stalk p) (a.stalk' p q e) := by
  subst q
  exact φ.stalk p

@[simp] lemma stalk'_rfl (p : Y.pt) : φ.stalk' p _ rfl = φ.stalk p := rfl

lemma rawMap_apply' (x : P.Raw) (p : Y.pt) (q : X.pt) (e : f p = q) :
    φ.rawMap x p = (φ.stalk' p q e).map (x q) := by subst q; rfl

lemma stalk'_eq_of_rawMap {f' : Geom Y X} {a' : RingSh.Map f' A B}
    (φ' : P.Map Q a') (h : ∀ x, φ.rawMap x = φ'.rawMap x)
    (p : Y.pt) (q : X.pt) (e : f p = q) (e' : f' p = q) :
    (φ.stalk' p q e).map = (φ'.stalk' p q e').map := by
  classical
  ext m
  have H := congrFun (h (Function.update 1 q m)) p
  rwa [φ.rawMap_apply' _ _ _ e, φ'.rawMap_apply' _ _ _ e', Function.update_self] at H

lemma ext_raw {φ φ' : P.Map Q a} (h : ∀ x, φ.rawMap x = φ'.rawMap x) : φ = φ' :=
  Map.ext (funext fun p => Prelog.Hom.ext (φ.stalk'_eq_of_rawMap φ' h p _ rfl rfl))

def id (P : PrelogSh A) : P.Map P (RingSh.Map.id A) where
  stalk p := Prelog.Hom.id _
  good := by rw [Geom.pull_id]; exact Sheets.Map.id _

@[simp] lemma id_stalk (p : X.pt) : (id P).stalk p = Prelog.Hom.id _ := rfl

@[simp] lemma id_rawMap : (id P).rawMap = MonoidHom.id _ := rfl

def comp (ψ : Q.Map R b) (φ : P.Map Q a) : P.Map R (b.comp a) where
  stalk p := (ψ.stalk p).comp (φ.stalk (g p))
  good := φ.good.pull_trans ψ.good

@[simp] lemma comp_rawMap_apply (x : P.Raw) :
    (ψ.comp φ).rawMap x = ψ.rawMap (φ.rawMap x) := rfl

def castBase {f' : Geom Y X} (a' : RingSh.Map f' A B) (e : f = f')
    (h : ∀ s, a'.rawMap s = a.rawMap s) : P.Map Q a' := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  exact φ

@[simp] lemma castBase_rawMap {f' : Geom Y X} (a' : RingSh.Map f' A B) (e : f = f')
    (h : ∀ s, a'.rawMap s = a.rawMap s) :
    (φ.castBase a' e h).rawMap = φ.rawMap := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  rfl

def ofInj (a : RingSh.Map f A B) (i : ∀ p, P.M (f p) → Q.M p)
    (h : ∀ p m, Q.α p (i p m) = a p (P.α (f p) m)) (hinj : Q.Injective) :
    P.Map Q a where
  stalk p := Prelog.Hom.ofInj (i p) (h p) (hinj p)
  good := by
    intro _ _ hg
    exact Q.good.reflect hinj <|
      (a.good (f.pull_map P.good hg)).congr fun p _ => (h p _).symm

@[simp] lemma ofInj_map_apply (a : RingSh.Map f A B) (i : ∀ p, P.M (f p) → Q.M p)
    (h hinj) (p : Y.pt) (m : P.M (f p)) : (ofInj a i h hinj).map p m = i p m := rfl

end Map

/-- Pullback (without logifying). -/
@[implicit_reducible]
def push (P : PrelogSh A) (a : RingSh.Map f A B) : PrelogSh B where
  stalk p := (P.stalk (f p)).push (a p)
  sheets := f.pullSheets P.sheets
  hasMul := f.pull_hasMul P.sheets
  good := a.good.comp (f.pull_map P.good)

def pushMap (P : PrelogSh A) (a : RingSh.Map f A B) : P.Map (P.push a) a where
  stalk p := (P.stalk (f p)).pushHom (a p)
  good := Sheets.Map.id _

@[implicit_reducible]
def triv (A : RingSh X) : PrelogSh A where
  stalk p := Prelog.triv (A p)
  sheets := Sheets.const X Unit
  hasMul := {
    one := Sheets.global_const X ()
    mul := fun _ _ _ _ _ => Sheets.global_const X () _ }
  good := fun _ _ _ => A.good_one

section Inj

variable (L : ∀ p, Prelog (A p))
variable (hi : ∀ p, Function.Injective (L p).α)

/-- Every element occurs in a section with regular α. -/
def HasSections : Prop :=
  ∀ (p : X.pt) (m : (L p).M), ∃ (U : X.Obj) (x : X.ptOver U p)
    (s : X.Fam (fun q => (L q).M) U), A.Good (fun q y => (L q).α (s q y)) ∧ s p x = m

variable (hs : HasSections L)

include hi hs in
@[implicit_reducible]
def ofInj : PrelogSh A where
  stalk := L
  sheets := {
    Good := fun s => A.Good (fun q y => (L q).α (s q y))
    res f _ h := A.sheets.res f h
    locality h := A.sheets.locality h
    exists_good m := hs _ m
    local_eq h h' _ x e := by
      obtain ⟨V, y, i, e, hh⟩ := A.sheets.local_eq h h' x (congrArg _ e)
      exact ⟨V, y, i, e, fun q z => hi q (hh q z)⟩ }
  hasMul := {
    one _ := A.good_one.congr fun p _ => (map_one (L p).α).symm
    mul _ _ _ h h' := (A.good_mul h h').congr fun p _ => (map_mul (L p).α _ _).symm }
  good _ _ h := h

end Inj

section Sub

variable (S : ∀ p, Submonoid (A p))

def IsOpenSub : Prop :=
  ∀ (p : X.pt) (a : A p), a ∈ S p → ∃ (U : X.Obj) (x : X.ptOver U p)
    (s : A.Fam U), A.Good s ∧ s p x = a ∧ ∀ q y, s q y ∈ S q

@[implicit_reducible]
def submonoid (h : IsOpenSub S) : PrelogSh A :=
  ofInj (fun p => Prelog.submonoid (S p)) (fun _ => Subtype.val_injective) fun p m => by
    obtain ⟨U, x, s, hs, hx, h⟩ := h p _ m.property
    exact ⟨U, x, fun q y => ⟨_, h q y⟩, hs, Subtype.ext hx⟩

lemma submonoid_injective (h) : (submonoid S h).Injective :=
  fun _ => Subtype.val_injective

lemma submonoid_isLog (h) (hu : ∀ p (u : (A p)ˣ), (u : A p) ∈ S p) :
    (submonoid S h).IsLog :=
  fun p => Prelog.submonoid_isLog (hu p)

end Sub

lemma hasSections_units (A : RingSh X) :
    HasSections (fun p => Prelog.units (A p)) := by
  intro p u
  change (A p)ˣ at u
  obtain ⟨U, x, s, hs, hx⟩ := A.sheets.exists_good (u : A p)
  obtain ⟨V, y, i, rfl, t, ht, hy⟩ := A.sheets.exists_good_over x (↑u⁻¹ : A p)
  obtain ⟨W, z, j, rfl, h⟩ := A.sheets.local_eq
    (A.good_mul (hs.res i) ht) A.good_one y
    (by change s _ _ * t p y = 1; rw [hx, hy, Units.mul_inv])
  exact ⟨W, z, fun q w => Units.mkOfMulEqOne _ _ (h q w),
    (hs.res i).res j, Units.ext hx⟩

/-- Units log structure. -/
@[implicit_reducible]
def units (A : RingSh X) : PrelogSh A :=
  ofInj (fun p => Prelog.units (A p)) (fun _ => Units.val_injective) (hasSections_units A)

lemma units_isLog (A : RingSh X) : (units A).IsLog :=
  fun p => Prelog.units_isLog (A p)

lemma units_injective (A : RingSh X) : (units A).Injective :=
  fun _ => Units.val_injective

def unitsMap (a : RingSh.Map f A B) : (units A).Map (units B) a :=
  Map.ofInj a (fun p => Units.map (a p)) (fun _ _ => rfl) (units_injective B)

namespace IsLog

variable (h : P.IsLog)

include h in
lemma good_of_units {U : X.Obj} {s : P.Fam U}
    (hs : A.Good (fun p x => P.α p (s p x)))
    (hu : ∀ p x, IsUnit (P.α p (s p x))) : P.Good s := by
  apply P.sheets.locality
  intro p x
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := P.sheets.exists_good_over x (s p x)
  obtain ⟨W, z, j, rfl, he⟩ := A.sheets.local_eq (hs.res i) (P.good ht) y
    (congrArg _ e.symm)
  refine ⟨W, z, j ≫ i, X.map_comp .., (ht.res j).congr fun q w => ?_⟩
  rw [X.map_comp]
  exact ((h q).inj (hu q _) (he q w)).symm

lemma good_unit : (units A).sheets.Map P.sheets (fun p => (h p).unit) := by
  intro U s hs
  apply h.good_of_units
  · exact ((units A).good hs).congr fun p _ => ((h p).α_unit _).symm
  · exact fun p _ => (((h p).α_unit _).symm ▸ Units.isUnit _)

lemma raw_unique_of_units (hq : Q.IsLog) (hu : ∀ p m, IsUnit (P.α p m))
    {f' : Geom Y X} {a' : RingSh.Map f' A B}
    (φ : P.Map Q a) (φ' : P.Map Q a') (he : ∀ s, a.rawMap s = a'.rawMap s)
    (m : P.Raw) : φ.rawMap m = φ'.rawMap m := by
  funext p
  apply (hq p).inj
  · rw [Map.rawMap_apply, Map.comm]; exact (hu _ _).map _
  · change Q.raw _ p = Q.raw _ p
    rw [Map.comm_raw, Map.comm_raw, he]

lemma unique_units (hq : Q.IsLog) (φ φ' : (units A).Map Q a) : φ = φ' :=
  Map.ext_raw (hq.raw_unique_of_units (fun _ _ => Units.isUnit _) φ φ' (fun _ => rfl))

end IsLog

def fromUnits (hq : Q.IsLog) (a : RingSh.Map f A B) : (units A).Map Q a where
  stalk p := Prelog.unitsHom (hq p) (a p)
  good := hq.good_unit.comp (unitsMap a).good

section Sections

variable {D : X.pt → Type*} {d : Sheets D} {E : Y.pt → Type*} {e : Sheets E}

abbrev Over (P : PrelogSh A) (d : Sheets D) := d.Hom P.sheets
abbrev Sections (P : PrelogSh A) := P.sheets.Sections

lemma good_pow {U : X.Obj} {s : P.Fam U} (h : P.Good s) (n : ℕ) :
    P.Good (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact P.sheets.good_one _
  | succ _ ih => rw [pow_succ]; exact Sheets.Good.mul ih h

instance instPowOverNat : Pow (P.Over d) ℕ :=
  ⟨fun s n => ⟨s.app ^ n, fun _ _ h => good_pow (s.map h) n⟩⟩

instance instCommMonoidOver : CommMonoid (P.Over d) :=
  Function.Injective.commMonoid Sheets.Hom.app Sheets.Hom.app_injective
    rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma pow_app (s : P.Over d) (n : ℕ) : (s ^ n).app = s.app ^ n := rfl

variable (P)

/-- Sections form a pre-log ring. -/
abbrev «over» (d : Sheets D) : Prelog (A.Over d) where
  M := P.Over d
  α := {
    toFun := fun s => ⟨_, P.good.comp s.map⟩
    map_one' := Sheets.Hom.ext (funext fun p => funext fun _ => map_one (P.α p))
    map_mul' := fun _ _ => Sheets.Hom.ext (funext fun p => funext fun _ => map_mul (P.α p) _ _) }

abbrev sections : Prelog A.Sections := P.over _

@[simp] lemma over_α_apply (s : P.Over d) (p : X.pt) (x : D p) :
    (P.over d).α s p x = P.α p (s p x) := rfl

def eval (d : Sheets D) (p : X.pt) (x : D p) :
    (P.over d).Hom (P.stalk p) (A.eval d p x) where
  map := {
    toFun := fun s => s p x
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  comm _ := rfl

@[simp] lemma eval_map (p : X.pt) (x : D p) (s : P.Over d) :
    (P.eval d p x).map s = s p x := rfl

variable {P}

def Map.over (φ : P.Map Q a) (m : e.Hom (f.pullSheets d)) :
    (P.over d).Hom (Q.over e) (a.over m) where
  map := {
    toFun := fun s => ⟨_, φ.good.comp ((f.pull_map s.map).comp m.map)⟩
    map_one' := Sheets.Hom.ext (funext fun p => funext fun _ => map_one (φ.map p))
    map_mul' := fun _ _ => Sheets.Hom.ext (funext fun p => funext fun _ =>
      map_mul (φ.map p) _ _) }
  comm _ := Sheets.Hom.ext (funext fun p => funext fun _ => φ.comm p _)

def Map.sections (φ : P.Map Q a) : P.sections.Hom Q.sections a.sections :=
  φ.over (d := Sheets.const X Unit) (e := Sheets.const Y Unit) {
    app _ _ := ()
    map := fun U _ _ => f.pull_global (Sheets.global_const X ()) U }

@[simp] lemma Map.over_map_apply (φ : P.Map Q a) (m : e.Hom (f.pullSheets d))
    (s : P.Over d) (p : Y.pt) (x : E p) :
    (φ.over m).map s p x = φ.map p (s (f p) (m p x)) := rfl

@[simp] lemma Map.sections_map_apply (φ : P.Map Q a) (s : P.Sections) (p : Y.pt) (x : Unit) :
    φ.sections.map s p x = φ.map p (s (f p) x) := rfl

end Sections

end PrelogSh

/-- A sheaf of pre-log rings, bundled. -/
structure PLRingSh (X : Site.{u}) where
  A : RingSh.{u,v} X
  log : PrelogSh.{u,v,w} A

variable {X : Site} {Y : Site} {Z : Site}
variable {f : Geom Y X} {g : Geom Z Y}

abbrev PrelogSh.bundle {A : RingSh X} (P : PrelogSh A) : PLRingSh X := ⟨A, P⟩

namespace PLRingSh

variable (P : PLRingSh X)

abbrev stalk (p : X.pt) : PLRing := (P.log.stalk p).bundle

abbrev raw : PLRing where
  A := P.A.Raw
  log := { M := P.log.Raw, α := P.log.raw }

structure Map (Q : PLRingSh Y) (f : Geom Y X) where
  ring : RingSh.Map f P.A Q.A
  log : P.log.Map Q.log ring

namespace Map

variable {P}
variable {Q : PLRingSh Y} {R : PLRingSh Z}

abbrev stalk (φ : P.Map Q f) (p : Y.pt) : (P.stalk (f p)).Hom (Q.stalk p) :=
  (φ.log.stalk p).bundle

abbrev raw (φ : P.Map Q f) : P.raw.Hom Q.raw :=
  ⟨φ.ring.rawMap, φ.log.rawMap, φ.log.comm_raw⟩

@[ext] lemma ext {φ φ' : P.Map Q f} (h : φ.raw = φ'.raw) : φ = φ' := by
  rcases φ with ⟨a, u⟩
  rcases φ' with ⟨b, v⟩
  obtain rfl : a = b := RingSh.Map.ext_raw (DFunLike.congr_fun (congrArg PLRing.Hom.ring h))
  obtain rfl : u = v := PrelogSh.Map.ext_raw (DFunLike.congr_fun (congrArg PLRing.Hom.map h))
  rfl

def id (P : PLRingSh X) : P.Map P (Geom.id X) := ⟨_, PrelogSh.Map.id _⟩

def comp (ψ : Q.Map R g) (φ : P.Map Q f) : P.Map R (f.comp g) := ⟨_, ψ.log.comp φ.log⟩

@[simp] lemma id_raw : (id P).raw = PLRing.Hom.id _ := rfl

@[simp] lemma comp_raw (ψ : Q.Map R g) (φ : P.Map Q f) :
    (ψ.comp φ).raw = ψ.raw.comp φ.raw := rfl

end Map

end PLRingSh

variable {A : RingSh X} {B : RingSh Y} {P : PrelogSh A} {Q : PrelogSh B}

abbrev PrelogSh.Map.bundle {a : RingSh.Map f A B} (φ : P.Map Q a) :
    P.bundle.Map Q.bundle f := ⟨a, φ⟩

@[implicit_reducible]
def PrelogSh.const (X : Site) {K : Type*} [CommRing K] (P : Prelog K) :
    PrelogSh (RingSh.const X K) where
  stalk _ := P
  sheets := Sheets.const X P.M
  hasMul := ⟨Sheets.global_const X 1, Sheets.map₂_const X (fun a b : P.M => a * b)⟩
  good := Sheets.map_const X P.α

@[implicit_reducible]
def PLRingSh.const (X : Site) (K : PLRing) : PLRingSh X :=
  (PrelogSh.const X K.log).bundle

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Log_AssocSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder
attribute [-simp] _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Associated log structure and strictness on sites

For a sheaf of pre-log rings we construct its associated log structure.
Apply logification stalkwise; construct sheets via the induced coaction
of the Godement comonad on the family of monoids.
For morphisms over a geometric map we define strictness, prove its
universal mapping property, and construct log pullback.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site

variable {X : Site} {Y : Site} {Z : Site}
variable {f : Geom Y X} {g : Geom Z Y}

namespace Site.G

section

variable {R : X.pt → Type*} [∀ p, CommRing (R p)]
variable (P : ∀ p, Prelog (R p))
variable {p : X.pt}

/-- The Godement comonad applied to a family of pre-log rings. -/
abbrev prelog (p : X.pt) : Prelog (G R p) where
  M := G (fun p => (P p).M) p
  α := mapMulHom (fun p => (P p).α)

lemma prelog_α (m : (prelog P p).M) :
    (prelog P p).α m = map (fun q => (P q).α) m := rfl

abbrev extractPrelog : (prelog P p).Hom (P p) extractRingHom :=
  ⟨extractMulHom, fun m => (extract_map (fun q => (P q).α) m).symm⟩

abbrev dupPrelog : (prelog P p).Hom (prelog (prelog P) p) dupRingHom :=
  ⟨dupMulHom, fun m => (dup_map (fun q => (P q).α) m).symm⟩

variable {P} {S : X.pt → Type*} [∀ q, CommRing (S q)] {Q : ∀ q, Prelog (S q)}

abbrev mapPrelog {a : ∀ q, R q →+* S q} (φ : ∀ q, (P q).Hom (Q q) (a q)) :
    (prelog P p).Hom (prelog Q p) (mapRingHom a) where
  map := mapMulHom (fun q => (φ q).map)
  comm m := by
    simp only [mapRingHom_apply, mapMulHom_apply, map_map, Prelog.Hom.comm]

variable {T : Y.pt → Type*} [∀ q, CommRing (T q)] {U : ∀ q, Prelog (T q)}

abbrev _root_.OAI.NumberTheory.Transcendence.Geom.gOverPrelog (f : Geom Y X)
    {a : ∀ q, R (f q) →+* T q} (φ : ∀ q, (P (f q)).Hom (U q) (a q)) {p : Y.pt} :
    (prelog P (f p)).Hom (prelog U p) (f.gOverRingHom a) where
  map := f.gOverMulHom (fun q => (φ q).map)
  comm m := by
    simp only [mapMulHom_apply, Geom.gOverRingHom_apply, Geom.gOverMulHom_apply,
      f.map_gOver, f.gOver_map, Prelog.Hom.comm]

lemma prelog_isLog (h : ∀ q, (P q).IsLog) (p : X.pt) : (prelog P p).IsLog := by
  classical
  let l (q) (x : R q) := if hx : IsUnit x then (h q).unit hx.unit else 1
  intro u
  have hu : Pred (fun q => IsUnit (M := R q)) (u : G R p) := by
    suffices ∀ v w : G R p, v * w = 1 → Pred (fun q => IsUnit (M := R q)) v from
      this _ _ u.mul_inv
    intro v w
    induction v, w using inductionOn₂ with | _ V s t x =>
    intro e
    rw [← germ_mul, ← germ_one x, germ_eq] at e
    obtain ⟨W, y, i, he, e⟩ := e
    exact (pred_germ_iff ..).mpr ⟨W, y, i, he, fun q z =>
      (Units.mkOfMulEqOne _ _ (e q z)).isUnit⟩
  refine ⟨map l u, ?_, ?_⟩
  · beta_reduce
    rw [prelog_α, map_map]
    refine Eq.trans ?_ (map_id (u : G R p))
    rw [← pred_eq_iff]
    exact hu.mono fun q x hx => by simp [l, hx]
  · intro m hm
    rw [prelog_α] at hm
    rw [← hm, map_map]
    rw [← hm, pred_map_iff] at hu
    exact (map_id m).symm.trans ((pred_eq_iff ..).mp
      (hu.mono fun q x hx => by simp [l, hx]))

end

end Site.G

namespace Sheets

variable {R : X.pt → Type*} [∀ p, MulOneClass (R p)] (a : Sheets R) [h : a.HasMul]

def coactMulHom (p : X.pt) : R p →* G R p where
  toFun := a.coact p
  map_one' := h.one.coact p
  map_mul' := h.mul.coact p

end Sheets

def RingSh.coact (A : RingSh X) (p : X.pt) : A p →+* G A p where
  __ := A.sheets.coactAddHom p
  __ := A.sheets.coactMulHom p

variable {A : RingSh X} {B : RingSh Y} {C : RingSh Z}

lemma RingSh.Map.coact (a : RingSh.Map f A B) (p : Y.pt) (x : A (f p)) :
    B.coact p (a p x) = f.gOver (fun p => a p) (A.coact (f p) x) :=
  (f.map_pull_iff_coact ..).mp a.good p x

lemma Prelog.Hom.IsStrict.map_ext {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {P : Prelog R} {Q : Prelog S} {U : Prelog T}
    {f : R →+* S} {g g' : S →+* T} {φ : P.Hom Q f}
    (h : φ.IsStrict) (hu : U.IsLog) (ψ : Q.Hom U g) (τ : Q.Hom U g')
    (hg : ∀ x, g x = g' x) (h' : ∀ m, ψ.map (φ.map m) = τ.map (φ.map m))
    (x) : ψ.map x = τ.map x := by
  obtain rfl := RingHom.ext hg
  rw [h.ext hu h']

namespace PrelogSh

variable {a : RingSh.Map f A B} {b : RingSh.Map g B C}
variable {P : PrelogSh A} {Q : PrelogSh B} {R : PrelogSh C}

def coact (P : PrelogSh A) (p : X.pt) :
    (P.stalk p).Hom (G.prelog P.stalk p) (A.coact p) :=
  ⟨P.sheets.coactMulHom p, fun x => (P.good.coact p x).symm⟩

lemma Map.coact (φ : P.Map Q a) (p : Y.pt) (m : P.M (f p)) :
    Q.sheets.coact p (φ.map p m) =
      f.gOver (fun p => φ.map p) (P.sheets.coact (f p) m) :=
  (f.map_pull_iff_coact ..).mp φ.good p m

section

variable (P)

def assocCoact (p : X.pt) :
    (P.stalk p).assoc.Hom (G.prelog (fun q => (P.stalk q).assoc) p) (A.coact p) := by
  let φ := (G.mapPrelog (fun q => (P.stalk q).toAssoc)).comp (P.coact p)
  exact (φ.ofEq (f' := A.coact p) (RingHom.ext fun x => G.map_id (A.coact p x))).liftAssoc
    (G.prelog_isLog (fun q => (P.stalk q).assoc_isLog) p)

lemma assocCoact_toAssoc (p : X.pt) (m : P.M p) :
    (P.assocCoact p).map ((P.stalk p).toAssoc.map m) =
      G.map (fun q => (P.stalk q).toAssoc.map) (P.sheets.coact p m) := by
  rw [assocCoact, Prelog.Hom.liftAssoc_toAssoc]; rfl

lemma assocCoact_isCoaction :
    G.IsCoaction (fun p x => (P.assocCoact p).map x) := by
  let L (p : X.pt) := (P.stalk p).assoc
  have hl (p : X.pt) : (L p).IsLog := (P.stalk p).assoc_isLog
  constructor
  · intro p x
    refine (P.stalk p).toAssoc_strict.map_ext (hl p)
      ((G.extractPrelog L).comp (P.assocCoact p)) (.id _)
      (A.sheets.extract_coact p) ?_ x
    intro m
    change G.extract ((P.assocCoact p).map _) = (P.stalk p).toAssoc.map m
    rw [assocCoact_toAssoc, G.extract_map, Sheets.extract_coact]
  · intro p x
    refine (P.stalk p).toAssoc_strict.map_ext (G.prelog_isLog (G.prelog_isLog hl) p)
      ((G.dupPrelog L).comp (P.assocCoact p))
      ((G.mapPrelog P.assocCoact).comp (P.assocCoact p))
      (A.sheets.dup_coact p) ?_ x
    intro m
    change G.dup ((P.assocCoact p).map _) =
      G.map (fun q => (P.assocCoact q).map) ((P.assocCoact p).map _)
    rw [assocCoact_toAssoc, G.dup_map, Sheets.dup_coact, G.map_map, G.map_map]
    exact congrArg (fun f => G.map f (P.sheets.coact p m))
      (funext fun q => funext fun n => (P.assocCoact_toAssoc q n).symm)

/-- Associated log structure. -/
@[implicit_reducible]
def assoc : PrelogSh A where
  stalk p := (P.stalk p).assoc
  sheets := Sheets.ofCoalgebra _ P.assocCoact_isCoaction
  hasMul := {
    one := by
      rw [Sheets.global_iff_coact, Sheets.coact_ofCoalgebra]
      exact fun p => map_one (P.assocCoact p).map
    mul := by
      rw [Sheets.map₂_iff_coact, Sheets.coact_ofCoalgebra]
      exact fun p x y => map_mul (P.assocCoact p).map x y }
  good := by
    rw [Sheets.map_iff_coact, Sheets.coact_ofCoalgebra]
    exact fun p m => ((P.assocCoact p).comm m).symm

lemma assoc_isLog : P.assoc.IsLog := fun _ => Prelog.assoc_isLog _

def toAssoc : P.Map P.assoc (RingSh.Map.id A) where
  stalk p := (P.stalk p).toAssoc
  good := by
    erw [Geom.pull_id, Sheets.map_iff_coact]
    simp only [assoc, Sheets.coact_ofCoalgebra]
    exact P.assocCoact_toAssoc

end

namespace Map

/-- Strict on every stalk (after logification). -/
def IsStrict (φ : P.Map Q a) : Prop := ∀ p, (φ.stalk p).IsStrict

variable {φ : P.Map Q a} {ψ : Q.Map R b}

namespace IsStrict

/-- A would-be morphism to a sheaf log ring is regular if it is after
precomposition with a strict morphism. -/
lemma good (h : φ.IsStrict) (hr : R.IsLog)
    (τ : ∀ p, (Q.stalk (g p)).Hom (R.stalk p) (b p))
    (ht : ((f.comp g).pullSheets P.sheets).Map R.sheets
      (fun p x => (τ p).map (φ.map (g p) x))) :
    (g.pullSheets Q.sheets).Map R.sheets (fun p => (τ p).map) := by
  rw [Geom.map_pull_iff_coact] at ht ⊢
  intro p x
  refine (h (g p)).map_ext (G.prelog_isLog hr p)
    ((R.coact p).comp (τ p)) ((g.gOverPrelog τ).comp (Q.coact (g p)))
    (b.coact p) ?_ x
  intro m
  change R.sheets.coact p ((τ p).map (φ.map (g p) m)) =
    g.gOver (fun q => (τ q).map) (Q.sheets.coact (g p) (φ.map (g p) m))
  refine (ht p m).trans ?_
  erw [φ.coact, Geom.gOver_gOver]
  rfl

/-- Descent across a strict map. -/
def desc (h : φ.IsStrict) (hr : R.IsLog) (b : RingSh.Map g B C)
    (τ : P.Map R (b.comp a)) : Q.Map R b where
  stalk p := (h (g p)).desc (hr p) (b p) (τ.stalk p)
  good := h.good hr _ fun _ _ hg => (τ.good hg).congr fun p _ =>
    ((h (g p)).desc_apply (hr p) (b p) (τ.stalk p) _).symm

@[simp] lemma desc_rawMap (h : φ.IsStrict) (hr : R.IsLog) (b : RingSh.Map g B C)
    (τ : P.Map R (b.comp a)) (m : P.Raw) :
    (h.desc hr b τ).rawMap (φ.rawMap m) = τ.rawMap m :=
  funext fun p => (h (g p)).desc_apply (hr p) (b p) (τ.stalk p) _

def descOf (h : φ.IsStrict) (hr : R.IsLog) (b : RingSh.Map g B C)
    {g' : Geom Z X} {c : RingSh.Map g' A C}
    (τ : P.Map R c) (e : g' = f.comp g) (he : ∀ s, b.rawMap (a.rawMap s) = c.rawMap s) :
    Q.Map R b :=
  h.desc hr b (τ.castBase _ e he)

@[simp] lemma descOf_rawMap (h : φ.IsStrict) (hr : R.IsLog) (b : RingSh.Map g B C)
    {g' : Geom Z X} {c : RingSh.Map g' A C}
    (τ : P.Map R c) (e : g' = f.comp g) (he : ∀ s, b.rawMap (a.rawMap s) = c.rawMap s)
    (m : P.Raw) : (h.descOf hr b τ e he).rawMap (φ.rawMap m) = τ.rawMap m := by
  erw [descOf, desc_rawMap, castBase_rawMap]

end IsStrict

end Map

abbrev Vertical (P P' : PrelogSh A) := P.Map P' (RingSh.Map.id A)

namespace Map

lemma good_id {P' : PrelogSh A} (φ : P.Vertical P') :
    P.sheets.Map P'.sheets (fun p => φ.map p) := by
  have h := φ.good
  rw [Geom.pull_id] at h
  exact h

def pre {P' : PrelogSh A} (φ : P.Map Q a) (u : P'.Vertical P) : P'.Map Q a where
  stalk p := (φ.stalk p).comp (u.stalk (f p))
  good := φ.good.comp (f.pull_map u.good_id)

def post {Q' : PrelogSh B} (φ : P.Map Q a) (v : Q.Vertical Q') : P.Map Q' a where
  stalk p := (v.stalk p).comp (φ.stalk p)
  good := v.good_id.comp φ.good

@[simp] lemma pre_rawMap_apply {P' : PrelogSh A} (φ : P.Map Q a) (u : P'.Vertical P)
    (m : P'.Raw) :
    (φ.pre u).rawMap m = φ.rawMap (u.rawMap m) := rfl

@[simp] lemma post_rawMap_apply {Q' : PrelogSh B} (φ : P.Map Q a) (v : Q.Vertical Q')
    (m : P.Raw) :
    (φ.post v).rawMap m = v.rawMap (φ.rawMap m) := rfl

end Map

/-- Log pullback (even from pre-log structures). -/
@[implicit_reducible]
def pull (P : PrelogSh A) (a : RingSh.Map f A B) : PrelogSh B :=
  (P.push a).assoc

lemma pull_isLog (P : PrelogSh A) (a : RingSh.Map f A B) : (P.pull a).IsLog :=
  (P.push a).assoc_isLog

def pullMap (P : PrelogSh A) (a : RingSh.Map f A B) : P.Map (P.pull a) a :=
  (P.pushMap a).post (P.push a).toAssoc

end PrelogSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_TopSite_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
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

section
variable {S : Site}

theorem TopSite.over_good (f : Geom S (TopSite X)) (U : Opens X) {V : S.Obj}
    (s : S.Fam (fun x => (TopSite X).ptOver U (f x)) V) : (f.over U).Good s := by
  refine (f.over U).locality fun x hx => ?_
  obtain ⟨W, y, t, ht, -⟩ := (f.over U).exists_good (s x hx)
  obtain ⟨Z, z, i, j, hi, -⟩ := S.refine_pair hx y
  refine ⟨Z, z, i, hi, ?_⟩
  have : (fun p hp => s p (S.map i p hp)) = (fun p hp => t p (S.map j p hp)) :=
    Subsingleton.elim _ _
  rw [this]
  exact (f.over U).res j ht

/-- Geometric maps to a topological site are determined on points. -/
theorem TopSite.geom_ext {f g : Geom S (TopSite X)} (h : ∀ x, f x = g x) : f = g := by
  have hf := TopSite.over_good f
  have hg := TopSite.over_good g
  rcases f with ⟨p, a, _⟩
  rcases g with ⟨q, b, _⟩
  obtain rfl : p = q := funext h
  suffices a = b by subst b; rfl
  funext U
  have hU : @(a U).Good = @(b U).Good := by
    funext V s
    exact propext ⟨fun _ => hg U s, fun _ => hf U s⟩
  revert hU
  cases a U
  cases b U
  exact (Sheets.mk.injEq ..).mpr

end

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_TopSite_Reg
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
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

section

variable {f : ∀ x, A x → B x} {g : ∀ x, A x → B x → D x} {r : ∀ x, B x}

theorem Map₂.regAt (hg : a.Map₂ b d g) (hs : a.RegAt x s) (hr : b.RegAt x r) :
    d.RegAt x (fun y => g y (s y) (r y)) := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (hs.eventually.and hr.eventually)
  have hus : a.RegOn U s := fun _ hy => (hU _ hy).1
  have hur : b.RegOn U r := fun _ hy => (hU _ hy).2
  exact ⟨U, hx, hg hus.good hur.good⟩

variable [∀ x, Nonempty (A x)]

theorem eq_of_regAt {a' : TopSheets A}
    (h : ∀ x s, a.RegAt x s ↔ a'.RegAt x s) : a = a' := by
  have h1 : a.Map a' (fun _ x => x) := map_of_regAt fun x s => (h x s).mp
  have h2 : a'.Map a (fun _ x => x) := map_of_regAt fun x s => (h x s).mpr
  have : @a.Good = @a'.Good :=
    funext fun _ => funext fun _ => propext ⟨fun hs => h1 hs, fun hs => h2 hs⟩
  cases a; cases a'; exact (Sheets.mk.injEq ..).mpr this

end

section Additive

variable [∀ x, AddCommGroup (A x)] [a.Additive]

theorem regAt_zero (a : TopSheets A) [a.Additive] (x : X) : a.RegAt x 0 :=
  (Additive.zero (a := a) inferInstance).regAt x

theorem RegAt.add (hs : a.RegAt x s) (ht : a.RegAt x t) : a.RegAt x (s + t) :=
  (Additive.add (a := a) inferInstance).regAt hs ht

theorem RegAt.neg (hs : a.RegAt x s) : a.RegAt x (-s) :=
  (Additive.neg (a := a) inferInstance).regAt hs

theorem RegAt.sub (hs : a.RegAt x s) (ht : a.RegAt x t) : a.RegAt x (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

end Additive

end Sheets

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_TopSite_Local
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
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

namespace TopSite

theorem map_comp (f : C(Y, Z)) (g : C(X, Y)) : map (f.comp g) = (map f).comp (map g) :=
  geom_ext (fun _ => rfl)

end TopSite

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_ModSh_Top
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

variable [∀ x, SMul (A x) (B x)] [hs : a.HasSMul b] {m : ∀ x, B x}

lemma RegAt.smul (h : a.RegAt x s) (h' : b.RegAt x m) : b.RegAt x (s • m) :=
  hs.smul.regAt h h'

end

section

variable [∀ x, One (A x)] [∀ x, Mul (A x)]

lemma regAt_one (a : TopSheets A) [a.HasMul] (x : X) : a.RegAt x 1 :=
  a.global_one.regAt x

variable [hm : a.HasMul]

lemma RegAt.mul (h : a.RegAt x s) (h' : a.RegAt x t) : a.RegAt x (s * t) :=
  hm.mul.regAt h h'

end

section

variable [∀ x, CommRing (A x)] [a.HasMul]

lemma RegAt.exists_inv (h : a.RegAt x s) (hu : IsUnit (s x)) :
    ∃ t, a.RegAt x t ∧ ∀ᶠ y in 𝓝 x, s y * t y = 1 := by
  obtain ⟨b, e⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨t, ht, rfl⟩ := a.exists_regAt b
  exact ⟨t, ht, (h.mul ht).eventuallyEq (a.regAt_one x) e⟩

lemma RegAt.of_smul [∀ x, AddCommGroup (B x)] [∀ x, Module (A x) (B x)]
    [a.HasSMul b] {m : ∀ x, B x} (hm : b.RegAt x (s • m)) (h : a.RegAt x s)
    (hu : IsUnit (s x)) : b.RegAt x m := by
  obtain ⟨t, ht, e⟩ := h.exists_inv hu
  refine (ht.smul hm).congr (e.mono fun y hy ↦ ?_)
  change t y • s y • m y = _
  rw [← mul_smul, mul_comm, hy, one_smul]

end

/-- Reflection of regularity by an injective family of maps. -/
lemma regAt_reflect [∀ x, Nonempty (A x)] {f : ∀ x, A x → B x}
    (hf : ∀ ⦃t⦄, a.RegAt x t → b.RegAt x (fun y ↦ f y (t y)))
    (hi : ∀ᶠ y in 𝓝 x, Function.Injective (f y))
    (hs : b.RegAt x (fun y ↦ f y (s y))) :
    a.RegAt x s := by
  obtain ⟨t, ht, e⟩ := a.exists_regAt (s x)
  apply ht.congr
  filter_upwards [hi, (hf ht).eventuallyEq hs (congrArg _ e)] with y h h' using h h'

end Sheets

variable {R : RingSh (TopSite X)}

namespace RingSh

variable (M : RingSh (TopSite X))

lemma regAt_zero (x : X) : M.RegAt x 0 := M.sheets.regAt_zero x
lemma regAt_one (x : X) : M.RegAt x 1 := M.sheets.regAt_one x

end RingSh

namespace ModSh

variable (M : ModSh R)

abbrev RegOn (W : Set X) (s : M.Raw) : Prop := M.sheets.RegOn W s

lemma exists_regAt (v : M x) : ∃ s, M.RegAt x s ∧ s x = v :=
  M.sheets.exists_regAt v

lemma regAt_zero (x : X) : M.RegAt x 0 := M.sheets.regAt_zero x

variable {M} {N : ModSh R} {s : M.Raw}

lemma Hom.regAt (f : M.Hom N) (h : M.RegAt x s) : N.RegAt x (f.rawMap s) :=
  f.good.regAt h

end ModSh

namespace ModSh

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}
  {f g : ∀ x, M x →ₗ[R x] N x} {s : M.Raw}

lemma Hom.homRegOn (f : M.Hom N) (W : Set X) : M.HomRegOn N W f :=
  fun _ _ _ h ↦ f.regAt h

namespace HomRegOn

variable (hf : M.HomRegOn N W f)
include hf

lemma congr (h : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, f y = g y) : M.HomRegOn N W g := by
  intro x hx s hs
  exact (hf hx hs).congr ((h x hx).mono fun y e ↦ DFunLike.congr_fun e (s y))

end HomRegOn
end ModSh

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_ModSh_TopMap
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

namespace ModSh

lemma Map.mapRegOn (u : Map φ N M) (W : Set X) : MapRegOn φ N M W u :=
  fun _ _ _ h ↦ u.regAt h

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Scheme_Sheaf
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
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

lemma RegAt.to𝒪 {x : X} {s : X.Raw} (h : X.RegAt x s) : X.𝒪.RegAt x s :=
  X.regAt_𝒪.mpr h

variable {Y Z : Scheme.{0}}

namespace Hom

variable (f : X ⟶ Y)

lemma map𝒪_id :
    (𝟙 X : X ⟶ X).map𝒪 = RingSh.Map.topId X.𝒪 :=
  RingSh.Map.ext (funext id_mapOs)

lemma map𝒪_comp (g : Y ⟶ Z) :
    (f ≫ g).map𝒪 = f.map𝒪.topComp g.map𝒪 :=
  RingSh.Map.ext (funext (f.comp_mapOs g))

end Hom

variable (X)

lemma secEquiv_res {U V : X.Opens} (i : V ⟶ U) (s : Γ(X, U)) :
    X.secEquiv V (X.presheaf.map i.op s) = (X.secEquiv U s).res i := by
  ext x hx
  exact X.germOs_res i x hx.down s

variable {X}

lemma Hom.secEquiv_app (f : X ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) :
    X.secEquiv (f ⁻¹ᵁ U) (f.app U s) = f.map𝒪.app U (Y.secEquiv U s) := by
  ext x hx
  exact (f.mapOs_germOs U x hx.down s).symm

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.ModSh.Map

open AlgebraicGeometry

variable {X Y Z : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ Z}
  {M : ModSh X.𝒪} {N : ModSh Y.𝒪} {P : ModSh Z.𝒪}

variable (u : Map f.map𝒪 N M) (v : Map g.map𝒪 P N)

/-- Compose over the composite of scheme morphisms. -/
def schemeComp : Map (f ≫ g).map𝒪 P M where
  stalk x := {
    toFun := fun s ↦ u x (v (f x) s)
    map_add' := (u.topComp v x).map_add
    map_smul' r s := by
      rw [show (f ≫ g).map𝒪 x r = (f.map𝒪.topComp g.map𝒪) x r from
        DFunLike.congr_fun (f.comp_mapOs g x) r]
      exact (u.topComp v x).map_smulₛₗ r s }
  good := (u.topComp v).good

@[simp] lemma schemeComp_stalk_apply (x : X) (s : P (g (f x))) :
    u.schemeComp v x s = u x (v (f x) s) := rfl

@[simp] lemma schemeComp_rawMap_apply (s : P.Raw) :
    (u.schemeComp v).rawMap s = u.rawMap (v.rawMap s) := rfl

def schemeId (M : ModSh X.𝒪) : Map (𝟙 X : X ⟶ X).map𝒪 M M where
  stalk x := {
    toFun := fun s ↦ s
    map_add' _ _ := rfl
    map_smul' r s := by
      rw [show (𝟙 X : X ⟶ X).map𝒪 x r = r from
        DFunLike.congr_fun (Scheme.Hom.id_mapOs x) r]
      rfl }
  good := (topId M).good

@[simp] lemma schemeId_stalk_apply (x : X) (s : M x) :
    schemeId M x s = s := rfl

@[simp] lemma schemeId_rawMap_apply (s : M.Raw) : (schemeId M).rawMap s = s := rfl

end OAI.NumberTheory.Transcendence.ModSh.Map
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Log_LogSch
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Log schemes

`LogSch` bundles a small scheme with a Zariski log structure, no further
hypotheses. We give the category, log pullback (`LogSch.pull`) and its
cartesian property, as well as trivial and divisorial examples.

`LogFam S` is the category of log schemes over S. `A.Map B u` are morphisms
over varying base, `DMap` for diagrams thereof.

Morphisms `f` have fields `f.hom`, `f.log`. Use `f.rawMap` on discontinuous
monoid sections and `f.hom.rawMap` on discontinuous ring sections.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry Filter Topology

namespace PrelogSh

section Top

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : RingSh (TopSite X)} {B : RingSh (TopSite Y)}
variable {P : PrelogSh A} {Q : PrelogSh B}
variable {f : C(Y, X)} {a : RingSh.Map (TopSite.map f) A B}

abbrev RegAt (P : PrelogSh A) := P.sheets.RegAt

lemma raw_regAt {x : X} {m : P.Raw} (h : P.RegAt x m) : A.RegAt x (P.raw m) :=
  P.good.regAt h

lemma Map.regAt (φ : P.Map Q a) {y : Y} {m : P.Raw} (h : P.RegAt (f y) m) :
    Q.RegAt y (φ.rawMap m) :=
  φ.good.regAt (h.pull f)

lemma exists_regAt (P : PrelogSh A) {x : X} (m : P.M x) :
    ∃ s, P.RegAt x s ∧ s x = m :=
  P.sheets.exists_regAt m

lemma isOpenSub_of_eventually {S : ∀ x, Submonoid (A x)}
    (h : ∀ x s, A.RegAt x s → s x ∈ S x → ∀ᶠ y in 𝓝 x, s y ∈ S y) :
    IsOpenSub S := by
  intro x a ha
  obtain ⟨s, hs, rfl⟩ := A.sheets.exists_regAt a
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp (hs.eventually.and (h x s hs ha))
  let V : TopologicalSpace.Opens X := ⟨U, ho⟩
  have hreg : A.RegOn V s := fun _ hy => (hu hy).1
  exact ⟨V, ⟨hx⟩, _, hreg.good, rfl, fun _ hy => (hu hy.down).2⟩

end Top

section Scheme

variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {g : Z ⟶ Y}
variable {P : PrelogSh X.𝒪} {Q : PrelogSh Y.𝒪} {R : PrelogSh Z.𝒪}

def Map.schemeComp (ψ : Q.Map R g.map𝒪) (φ : P.Map Q f.map𝒪) :
    P.Map R (g ≫ f).map𝒪 where
  stalk z := ((ψ.stalk z).comp (φ.stalk (g z))).ofEq (g.comp_mapOs f z).symm
  good := Sheets.map_pull_iff.mpr fun _ _ h => ψ.regAt (φ.regAt h)

def Map.schemeId (P : PrelogSh X.𝒪) : P.Map P (𝟙 X : X ⟶ X).map𝒪 where
  stalk x := (Prelog.Hom.id (P.stalk x)).ofEq (Scheme.Hom.id_mapOs x).symm
  good := Sheets.map_pull_iff.mpr fun _ _ h => h

@[simp] lemma Map.schemeComp_rawMap_apply (ψ : Q.Map R g.map𝒪) (φ : P.Map Q f.map𝒪)
    (m : P.Raw) :
    (ψ.schemeComp φ).rawMap m = ψ.rawMap (φ.rawMap m) := rfl

@[simp] lemma Map.schemeId_rawMap : (Map.schemeId P).rawMap = MonoidHom.id _ := rfl

end Scheme

end PrelogSh

/-- A scheme equipped with a Zariski log structure. -/
structure LogSch where
  X : Scheme.{0}
  log : PrelogSh.{0,0,0} X.𝒪
  isLog : log.IsLog

namespace LogSch

structure Hom (S T : LogSch) where
  hom : S.X ⟶ T.X
  log : T.log.Map S.log hom.map𝒪

instance instQuiver : Quiver LogSch := ⟨Hom⟩

variable {S T U : LogSch}

abbrev PL (S : LogSch) := S.log.bundle
abbrev α (S : LogSch) := S.log.α

abbrev site (S : LogSch) := TopSite S.X

abbrev Hom.geom (f : S ⟶ T) : Geom S.site T.site := TopSite.map f.hom.cts

abbrev Hom.pl (f : S ⟶ T) : T.PL.Map S.PL f.geom := f.log.bundle

def Hom.rawMap (f : S ⟶ T) : T.log.Raw →* S.log.Raw := f.log.rawMap

@[ext] lemma Hom.ext {f g : S ⟶ T} (h : f.hom = g.hom)
    (h' : ∀ m, f.rawMap m = g.rawMap m) : f = g := by
  rcases f with ⟨f, φ⟩; rcases g with ⟨g, ψ⟩
  cases h
  cases PrelogSh.Map.ext_raw (φ := φ) (φ' := ψ) h'
  rfl

instance instLargeCategory : LargeCategory LogSch where
  id _ := ⟨𝟙 _, .schemeId _⟩
  comp f g := ⟨f.hom ≫ g.hom, f.log.schemeComp g.log⟩
  id_comp _ := Hom.ext (Category.id_comp _) (fun _ => rfl)
  comp_id _ := Hom.ext (Category.comp_id _) (fun _ => rfl)
  assoc _ _ _ := Hom.ext (Category.assoc ..) (fun _ => rfl)

@[simp] lemma id_hom : (𝟙 S : S ⟶ S).hom = 𝟙 S.X := rfl
@[simp] lemma comp_hom (f : S ⟶ T) (g : T ⟶ U) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[simp] lemma id_rawMap : (𝟙 S : S ⟶ S).rawMap = MonoidHom.id _ := rfl
@[simp] lemma comp_rawMap (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).rawMap = f.rawMap.comp g.rawMap := rfl

@[simp] lemma comp_geom (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).geom = g.geom.comp f.geom := TopSite.map_comp g.hom.cts f.hom.cts

namespace Hom

@[simp] lemma comm_raw (f : S ⟶ T) (m : T.log.Raw) :
    S.log.raw (f.rawMap m) = f.hom.rawMap (T.log.raw m) := f.log.comm_raw m

def IsStrict (f : S ⟶ T) : Prop := f.log.IsStrict

namespace IsStrict

variable {f : S ⟶ T} {g : T ⟶ U}

/-- Unique lift along a strict morphism. -/
def lift (hg : g.IsStrict) (u : S ⟶ U) (i : S.X ⟶ T.X) (hi : i ≫ g.hom = u.hom) :
    S ⟶ T :=
  ⟨i, PrelogSh.Map.IsStrict.descOf hg S.isLog i.map𝒪 u.log
    (by rw [← hi]; exact TopSite.map_comp g.hom.cts i.cts)
    (by intro; rw [← hi, Scheme.Hom.map𝒪_comp]; rfl)⟩

@[simp] lemma lift_hom (hg : g.IsStrict) (u : S ⟶ U) (i : S.X ⟶ T.X) (hi) :
    (hg.lift u i hi).hom = i := rfl

@[reassoc (attr := simp)]
lemma lift_comp (hg : g.IsStrict) (u : S ⟶ U) (i : S.X ⟶ T.X) (hi) :
    hg.lift u i hi ≫ g = u := by
  refine Hom.ext hi ?_
  exact PrelogSh.Map.IsStrict.descOf_rawMap hg S.isLog i.map𝒪 u.log _ _

end IsStrict

end Hom

variable {X Y Z : Scheme.{0}}

/-- Pullback of a log structure. -/
@[implicit_reducible]
def pull (T : LogSch) (i : X ⟶ T.X) : LogSch where
  X := X
  log := T.log.pull i.map𝒪
  isLog := T.log.pull_isLog _

def pullMap (T : LogSch) (i : X ⟶ T.X) : T.pull i ⟶ T :=
  ⟨i, T.log.pullMap i.map𝒪⟩

@[simp] lemma pullMap_hom (T : LogSch) (i : X ⟶ T.X) : (T.pullMap i).hom = i := rfl

@[implicit_reducible]
def units (X : Scheme.{0}) : LogSch :=
  ⟨X, .units _, PrelogSh.units_isLog _⟩

lemma units_injective (X : Scheme.{0}) : (units X).log.Injective :=
  PrelogSh.units_injective _

def unitsMap (f : X ⟶ Y) : units X ⟶ units Y :=
  ⟨f, PrelogSh.unitsMap f.map𝒪⟩

@[simp] lemma unitsMap_hom (f : X ⟶ Y) : (unitsMap f).hom = f := rfl

def toUnits (S : LogSch) (f : S.X ⟶ X) : S ⟶ units X :=
  ⟨f, PrelogSh.fromUnits S.isLog _⟩

@[simp] lemma toUnits_hom (S : LogSch) (f : S.X ⟶ X) : (S.toUnits f).hom = f := rfl

lemma toUnits_ext {f g : S ⟶ units X} (h : f.hom = g.hom) : f = g := by
  rcases f with ⟨f, φ⟩; rcases g with ⟨g, ψ⟩
  cases h
  cases S.isLog.unique_units φ ψ
  rfl

@[simp] lemma unitsMap_id (X : Scheme.{0}) : unitsMap (𝟙 X) = 𝟙 _ :=
  toUnits_ext rfl

lemma unitsMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    unitsMap (f ≫ g) = unitsMap f ≫ unitsMap g :=
  toUnits_ext rfl

@[implicit_reducible]
def unitsFunctor : Scheme ⥤ LogSch where
  obj := units
  map := unitsMap
  map_id := unitsMap_id
  map_comp := unitsMap_comp

/-- Triviality at a point. -/
def TrivialAt (S : LogSch) (x : S.X) : Prop := ∀ m, IsUnit (S.α x m)

/-- Map landing in the trivial locus. -/
def fromUnits (T : LogSch) (f : X ⟶ T.X) (h : ∀ x, T.TrivialAt (f x)) : units X ⟶ T :=
  ⟨f, PrelogSh.Map.ofInj f.map𝒪 (fun x m => ((h x m).map (f.map𝒪 x)).unit)
    (fun x m => ((h x m).map (f.map𝒪 x)).unit_spec) (units_injective X)⟩

@[simp] lemma fromUnits_hom (T : LogSch) (f : X ⟶ T.X) (h) : (T.fromUnits f h).hom = f := rfl

section Divisorial

variable (X)

/-- The divisorial submonoid: germs invertible over a prescribed set. -/
def divisorialSub (U : Set X) (x : X) : Submonoid (X.Os x) where
  carrier := {a | ∃ s, X.RegAt x s ∧ s x = a ∧ ∀ᶠ y in 𝓝 x, y ∈ U → IsUnit (s y)}
  one_mem' := ⟨1, X.regAt_one x, rfl, Eventually.of_forall fun _ _ => isUnit_one⟩
  mul_mem' := by
    rintro _ _ ⟨s, hs, rfl, es⟩ ⟨t, ht, rfl, et⟩
    refine ⟨s * t, hs.mul ht, rfl, ?_⟩
    filter_upwards [es, et] with _ h h' hy using (h hy).mul (h' hy)

lemma mem_divisorialSub (U : Set X) {x : X} {s : X.Raw} (hs : X.RegAt x s) :
    s x ∈ divisorialSub X U x ↔ ∀ᶠ y in 𝓝 x, y ∈ U → IsUnit (s y) := by
  refine ⟨?_, fun h => ⟨s, hs, rfl, h⟩⟩
  rintro ⟨t, ht, e, h⟩
  filter_upwards [ht.eventuallyEq hs e, h] with y ey hy
  rwa [← ey]

lemma mem_divisorialSub_of_isUnit (U : Set X) {x : X} {a : X.Os x} (ha : IsUnit a) :
    a ∈ divisorialSub X U x := by
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact ⟨s, hs, rfl, (hs.eventually_isUnit ha).mono fun _ h _ => h⟩

lemma divisorialSub_open (U : Set X) :
    PrelogSh.IsOpenSub (A := X.𝒪) (divisorialSub X U) := by
  refine PrelogSh.isOpenSub_of_eventually fun x s hs h => ?_
  have hs' := X.regAt_𝒪.mp hs
  have hu := (mem_divisorialSub X U hs').mp h
  filter_upwards [hs'.eventually, hu.eventually_nhds] with y hy h
  exact ⟨s, hy, rfl, h⟩

/-- Log structure of functions invertible over `U`. -/
@[implicit_reducible]
def divisorial (U : Set X) : LogSch where
  X := X
  log := .submonoid _ (divisorialSub_open X U)
  isLog := PrelogSh.submonoid_isLog _ _
    (fun _ u => mem_divisorialSub_of_isUnit X U u.isUnit)

lemma divisorial_injective (U : Set X) : (divisorial X U).log.Injective :=
  PrelogSh.submonoid_injective _ (divisorialSub_open X U)

lemma trivialAt_divisorial {U : Set X} {x : X} (hx : x ∈ U) :
    (divisorial X U).TrivialAt x := by
  rintro ⟨a, s, hs, rfl, h⟩
  exact h.self_of_nhds hx

variable {X} {U : Set X} {V : Set Y} {W : Set Z}

/-- A scheme map sending `U` into the trivial locus lifts (uniquely) to a
morphism from the divisorial log structure. -/
def fromDivisorial (T : LogSch) (f : X ⟶ T.X)
    (h : ∀ x ∈ U, T.TrivialAt (f x)) : divisorial X U ⟶ T where
  hom := f
  log := PrelogSh.Map.ofInj _ (fun x m => ⟨f.mapOs x (T.α (f x) m), by
      obtain ⟨s, hs, rfl⟩ := T.log.exists_regAt m
      refine ⟨f.rawMap (T.log.raw s),
        (T.X.regAt_𝒪.mp (PrelogSh.raw_regAt hs)).map f x, rfl, ?_⟩
      exact Eventually.of_forall fun y hy => (h y hy (s (f y))).map (f.mapOs y)⟩)
    (fun _ _ => rfl) (divisorial_injective X U)

@[simp] lemma fromDivisorial_hom (T : LogSch) (f : X ⟶ T.X) (h : ∀ x ∈ U, T.TrivialAt (f x)) :
    (T.fromDivisorial f h).hom = f := rfl

def divisorialMap (f : X ⟶ Y) (h : Set.MapsTo f U V) :
    divisorial X U ⟶ divisorial Y V :=
  fromDivisorial _ f (fun _ hx => trivialAt_divisorial Y (h hx))

@[simp] lemma divisorialMap_hom (f : X ⟶ Y) (h : Set.MapsTo f U V) :
    (divisorialMap f h).hom = f := rfl

end Divisorial

end LogSch

/-- A log scheme over a fixed log base.

Lightweight version of `Over`, with cross-base morphisms `Map` over
a specified base morphism. The actual Hom type is the special case
`Map ... (𝟙 _)`. -/
structure LogFam (S : LogSch) where
  total : LogSch
  π : total ⟶ S

namespace LogFam

variable {S T U : LogSch}

abbrev X (A : LogFam S) := A.total.X

@[ext]
structure Map (A : LogFam S) (B : LogFam T) (u : S ⟶ T) where
  hom : A.total ⟶ B.total
  w : hom ≫ B.π = A.π ≫ u

variable {A A' : LogFam S} {B B' : LogFam T} {C : LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}

attribute [reassoc] Map.w

def Map.comp (g : B.Map C v) (f : A.Map B u) : A.Map C (u ≫ v) :=
  ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.w, f.w_assoc]⟩

@[simp] lemma Map.comp_hom (g : B.Map C v) (f : A.Map B u) :
    (g.comp f).hom = f.hom ≫ g.hom := rfl

def Map.castBase (f : A.Map B u) {u' : S ⟶ T} (e : u = u') : A.Map B u' :=
  ⟨f.hom, e ▸ f.w⟩

@[simp] lemma Map.castBase_hom (f : A.Map B u) {u' : S ⟶ T} (e : u = u') :
    (f.castBase e).hom = f.hom := rfl

instance instLargeCategory : LargeCategory (LogFam S) where
  Hom A B := A.Map B (𝟙 _)
  id _ := ⟨𝟙 _, by simp⟩
  comp f g := (g.comp f).castBase (Category.id_comp _)
  id_comp _ := Map.ext (Category.id_comp _)
  comp_id _ := Map.ext (Category.comp_id _)
  assoc _ _ _ := Map.ext (Category.assoc ..)

@[ext] lemma hom_ext {f g : A ⟶ A'} (e : f.hom = g.hom) : f = g := Map.ext e

@[simp] lemma id_hom : (𝟙 A : A ⟶ A).hom = 𝟙 _ := rfl
@[simp] lemma comp_hom {A'' : LogFam S} (f : A ⟶ A') (g : A' ⟶ A'') :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

def homMk (f : A.total ⟶ A'.total) (h : f ≫ A'.π = A.π) : A ⟶ A' :=
  ⟨f, h.trans (Category.comp_id _).symm⟩

@[simp] lemma homMk_hom (f : A.total ⟶ A'.total) (h) :
    (homMk f h).hom = f := rfl

@[reassoc (attr := simp)] lemma Map.over (f : A ⟶ A') :
    f.hom ≫ A'.π = A.π := f.w.trans (Category.comp_id _)

def Map.pre (f : A.Map B u) (g : A' ⟶ A) : A'.Map B u :=
  (f.comp g).castBase (Category.id_comp _)

def Map.post (f : A.Map B u) (g : B ⟶ B') : A.Map B' u :=
  (Map.comp g f).castBase (Category.comp_id _)

@[simp] lemma Map.pre_hom (f : A.Map B u) (g : A' ⟶ A) :
    (f.pre g).hom = g.hom ≫ f.hom := rfl

@[simp] lemma Map.post_hom (f : A.Map B u) (g : B ⟶ B') :
    (f.post g).hom = f.hom ≫ g.hom := rfl

@[implicit_reducible]
def forget (S : LogSch) : LogFam S ⥤ LogSch where
  obj := total
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible]
def toOver (S : LogSch) : LogFam S ⥤ Over S where
  obj A := Over.mk A.π
  map f := Over.homMk f.hom f.over
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible]
def fromOver (S : LogSch) : Over S ⥤ LogFam S where
  obj A := ⟨A.left, A.hom⟩
  map f := homMk f.left (Over.w f)
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible]
def post (u : S ⟶ T) : LogFam S ⥤ LogFam T where
  obj A := ⟨A.total, A.π ≫ u⟩
  map f := homMk f.hom (Map.over_assoc f u)
  map_id _ := rfl
  map_comp _ _ := rfl

def postMap (A : LogFam S) (u : S ⟶ T) : A.Map ((post u).obj A) u :=
  ⟨𝟙 _, Category.id_comp _⟩

@[simp] lemma postMap_hom (A : LogFam S) (u : S ⟶ T) :
    (A.postMap u).hom = 𝟙 A.total := rfl

@[implicit_reducible]
def self (S : LogSch) : LogFam S := ⟨S, 𝟙 S⟩

section Pull

variable (B : LogFam T) (hu : u.IsStrict) {Y : Scheme.{0}} (i : Y ⟶ B.X) (j : Y ⟶ S.X)
variable (w : i ≫ B.π.hom = j ≫ u.hom)

/-- Form the strict pullback family over a given scheme square. -/
@[implicit_reducible]
def pull : LogFam S where
  total := B.total.pull i
  π := hu.lift (B.total.pullMap i ≫ B.π) j w.symm

@[simp] lemma pull_π_hom : (B.pull hu i j w).π.hom = j := rfl

def pullMap : (B.pull hu i j w).Map B u :=
  ⟨B.total.pullMap i, (hu.lift_comp (B.total.pullMap i ≫ B.π) j w.symm).symm⟩

@[simp] lemma pullMap_hom : (B.pullMap hu i j w).hom = B.total.pullMap i := rfl

end Pull

section BaseChange

-- Clients import pullbacks of schemes.
open Limits

variable [HasPullbacks Scheme.{0}]

/-- Base change along a strict morphism. -/
@[implicit_reducible]
def baseChange (B : LogFam T) (hu : u.IsStrict) : LogFam S :=
  B.pull hu (pullback.fst _ _) (pullback.snd _ _) pullback.condition

end BaseChange

section Diagram

variable {J I : Type*} [Category* J] [Category* I]

/-- Natural family morphism over a map of bases. -/
@[ext]
structure DMap (F : J ⥤ LogFam S) (G : J ⥤ LogFam T) (u : S ⟶ T) where
  app (i : J) : (F.obj i).Map (G.obj i) u
  naturality {i j : J} (a : i ⟶ j) :
    (F.map a).hom ≫ (app j).hom = (app i).hom ≫ (G.map a).hom

attribute [reassoc] DMap.naturality

end Diagram

end LogFam

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Ideal_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw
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

@[simp] lemma comap_mul (I J : Y.IdealSheafData) (f : X ⟶ Y) :
    (I * J).comap f = I.comap f * J.comap f :=
  ext_stalk fun _ ↦ by simp [Ideal.map_mul]

end IdealSheafData

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Ideal_Sp
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ideal sheaves on the spectrum of a ring

`Sp.ideal` passes from ideals to ideal sheaves.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Sp

universe u
variable {A B : Type u} [CommRing A] [CommRing B]

open Scheme IdealSheafData

lemma ideal_le_ideal {I J : Ideal A} : Sp.ideal I ≤ Sp.ideal J ↔ I ≤ J :=
  Sp.ideal.map_le_map_iff'

lemma ideal_surjective : Function.Surjective (Sp.ideal (A := A)) := Sp.ideal.surjective

lemma ker_map (f : A →+* B) : (Sp.map f).ker = Sp.ideal (RingHom.ker f) := by
  rw [ideal_eq, ker_of_isAffine, RingHom.comap_ker]
  have e :
      f.comp (ΓSpecIso (.of A)).hom.hom =
      (ΓSpecIso (.of B)).hom.hom.comp (Sp.map f).appTop.hom :=
    congrArg CommRingCat.Hom.hom (ΓSpecIso_naturality (CommRingCat.ofHom f)).symm
  rw [e]
  exact congrArg ofIdealTop
    (RingHom.ker_equiv_comp _ (ΓSpecIso (.of B)).commRingCatIsoToRingEquiv).symm

lemma ker_mk (I : Ideal A) : (Sp.map (Ideal.Quotient.mk I)).ker = Sp.ideal I := by
  rw [ker_map, Ideal.mk_ker]

lemma map_ideal (f : A →+* B) (I : Ideal B) :
    (Sp.ideal I).map (Sp.map f) = Sp.ideal (I.comap f) := by
  rw [← ker_mk I, map_ker, ← Sp.map_comp, ker_map, ← RingHom.comap_ker, Ideal.mk_ker]

lemma comap_ideal (f : A →+* B) (I : Ideal A) :
    (Sp.ideal I).comap (Sp.map f) = Sp.ideal (I.map f) := by
  apply eq_of_forall_ge_iff
  intro K
  obtain ⟨J, rfl⟩ := ideal_surjective K
  rw [← le_map_iff_comap_le, map_ideal, ideal_le_ideal, ideal_le_ideal, Ideal.map_le_iff_le_comap]

end AlgebraicGeometry.Sp
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Log_Chart
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Charts on log schemes

We use "chart" in a permissive sense: a morphism from a pre-log ring B
to global sections. In particular we reserve "strict chart" for when
this actually generates the log structure with no extra relations
(after logification).

`c : LogSch.Chart B S` has a classifying scheme morphism
`c.geom : S.X ⟶ Sp B.A`. We prove the universal property of
`LogSch.affine B`, or more generally any strict chart with
`c.geom` an isomorphism.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

namespace PLRingSh

variable {X : Site} {Y : Site} {Z : Site}

/-- A (not necessarily strict) chart: a map on pre-log structures
from a constant base. -/
@[ext]
structure Chart (B : PLRing) (P : PLRingSh X) where
  stalk (p : X.pt) : B.Hom (P.stalk p)
  global_ring (a : B.A) : P.A.sheets.Global (fun p => (stalk p).ring a)
  global_map (m : B.M) : P.log.sheets.Global (fun p => (stalk p).map m)

namespace Chart

variable {A : PLRing} {B : PLRing} {C : PLRing}
variable {P : PLRingSh X} {Q : PLRingSh Y} {R : PLRingSh Z}
variable {f : Geom Y X} {g : Geom Z Y}

def IsStrict (c : Chart B P) : Prop := ∀ p, (c.stalk p).log.IsStrict

def pre (c : Chart B P) (u : A.Hom B) : Chart A P where
  stalk p := (c.stalk p).comp u
  global_ring a := c.global_ring (u.ring a)
  global_map m := c.global_map (u.map m)

def post (c : Chart B P) (φ : P.Map Q f) : Chart B Q where
  stalk p := (φ.stalk p).comp (c.stalk (f p))
  global_ring a := φ.ring.good.global (f.pull_global (c.global_ring a))
  global_map m := φ.log.good.global (f.pull_global (c.global_map m))

variable (c : Chart B P)

@[simp] lemma pre_stalk (u : A.Hom B) (p : X.pt) :
    (c.pre u).stalk p = (c.stalk p).comp u := rfl

@[simp] lemma post_stalk (φ : P.Map Q f) (p : Y.pt) :
    (c.post φ).stalk p = (φ.stalk p).comp (c.stalk (f p)) := rfl

@[simp] lemma pre_id : c.pre (.id B) = c := rfl
@[simp] lemma post_id : c.post (.id P) = c := rfl

def ring : B.A →+* P.A.Raw where
  toFun a p := (c.stalk p).ring a
  map_one' := funext fun p => map_one (c.stalk p).ring
  map_mul' _ _ := funext fun p => map_mul (c.stalk p).ring _ _
  map_zero' := funext fun p => map_zero (c.stalk p).ring
  map_add' _ _ := funext fun p => map_add (c.stalk p).ring _ _

def map : B.M →* P.log.Raw where
  toFun m p := (c.stalk p).map m
  map_one' := funext fun p => map_one (c.stalk p).map
  map_mul' _ _ := funext fun p => map_mul (c.stalk p).map _ _

@[simp] lemma comm (m : B.M) : P.log.raw (c.map m) = c.ring (B.α m) :=
  funext fun p => (c.stalk p).comm m

@[simp] lemma pre_ring (u : A.Hom B) (a : A.A) :
    (c.pre u).ring a = c.ring (u.ring a) := rfl

@[simp] lemma pre_map (u : A.Hom B) (m : A.M) :
    (c.pre u).map m = c.map (u.map m) := rfl

@[simp] lemma post_ring (φ : P.Map Q f) (a : B.A) :
    (c.post φ).ring a = φ.ring.rawMap (c.ring a) := rfl

@[simp] lemma post_map (φ : P.Map Q f) (m : B.M) :
    (c.post φ).map m = φ.log.rawMap (c.map m) := rfl

lemma ext_raw {c d : Chart B P} (h : ∀ a, c.ring a = d.ring a)
    (h' : ∀ m, c.map m = d.map m) : c = d :=
  Chart.ext (funext fun p => PLRing.Hom.ext (RingHom.ext fun a => congrFun (h a) p)
    (MonoidHom.ext fun m => congrFun (h' m) p))

/-- A chart as a morphism from the constant sheaf, over any geometry. -/
def toMapOver (g : Geom X Y) : (const Y B).Map P g where
  ring := {
    stalk p := (c.stalk p).ring
    good := by
      change (g.pullSheets (Sheets.const Y B.A)).Map _ _
      rw [Geom.pull_const]
      exact Sheets.map_from_const c.global_ring }
  log := {
    stalk p := (c.stalk p).log
    good := by
      change (g.pullSheets (Sheets.const Y B.M)).Map _ _
      rw [Geom.pull_const]
      exact Sheets.map_from_const c.global_map }

abbrev toMap := c.toMapOver (.id X)

section

variable {c : Chart B P} (hc : c.IsStrict)
variable {a : RingSh.Map f P.A Q.A}


def IsStrict.lift (hq : Q.log.IsLog) (d : Chart B Q)
    (a : RingSh.Map f P.A Q.A) (e : ∀ x, a.rawMap (c.ring x) = d.ring x) :
    P.log.Map Q.log a := by
  refine PrelogSh.Map.IsStrict.descOf (φ := c.toMap.log) hc hq a
    (d.toMapOver f).log (Geom.id_comp f).symm ?_
  intro s
  exact funext fun p => congrFun (e (s (f p))) p

@[simp] lemma IsStrict.lift_rawMap (hq : Q.log.IsLog) (d : Chart B Q)
    (a : RingSh.Map f P.A Q.A) (e : ∀ x, a.rawMap (c.ring x) = d.ring x)
    (m : B.M) :
    (hc.lift hq d a e).rawMap (c.map m) = d.map m := by
  change (hc.lift hq d a e).rawMap (c.toMap.log.rawMap (fun _ => m)) = _
  erw [IsStrict.lift, PrelogSh.Map.IsStrict.descOf_rawMap]
  rfl

end

end Chart

end PLRingSh

namespace LogSch

abbrev Chart (B : PLRing) (S : LogSch) := PLRingSh.Chart B S.PL

end LogSch

variable {S T U : LogSch}

namespace PLRingSh.Chart

section
variable {A : PLRing} {B : PLRing}

def pull (c : LogSch.Chart B T) (f : S ⟶ T) : LogSch.Chart B S :=
  c.post f.pl

@[simp] lemma pull_ring (c : LogSch.Chart B T) (f : S ⟶ T) (a : B.A) :
    (c.pull f).ring a = f.hom.rawMap (c.ring a) := rfl

@[simp] lemma pull_map (c : LogSch.Chart B T) (f : S ⟶ T) (m : B.M) :
    (c.pull f).map m = f.rawMap (c.map m) := rfl

@[simp] lemma pull_id (c : LogSch.Chart B S) : c.pull (𝟙 S) = c :=
  ext_raw (by simp) (fun _ => rfl)


end

universe u v
variable {A : PLRing.{0,u}} {B : PLRing.{0,v}}

/-- Underlying geometric morphism of a chart. -/
def geom (c : LogSch.Chart B S) : S.X ⟶ Sp B.A :=
  Scheme.Hom.ofSpCoord c.ring (fun a =>
    S.X.regOn_𝒪.mp ((c.global_ring a).regOn Set.univ))

@[simp] lemma spCoord_geom (c : LogSch.Chart B S) :
    c.geom.spCoord = c.ring :=
  Scheme.Hom.spCoord_ofSpCoord ..

end PLRingSh.Chart

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local coordinate systems and smoothness

AG foundation; predicates at a point. Based on fp + formal smoothness
and fp + formal étaleness; globally prefer `AlgebraicGeometry.Smooth`
and `AlgebraicGeometry.Etale`.
-/

section
noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {ι : Type*}

/-- Relative dimension (used at smooth points). -/
def rdim (f : X ⟶ S) (x : X) : ℕ :=
  (f.mapOs x).rdim

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_RingBasic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smooth coordinates, formal algebra

Using infinitesimal lifting to reason about relative coordinate systems
at the level of rings. We also use `UnramCoord` for the uniqueness property.
A `FormalChart` asserts both `FormalCoord` and `UnramCoord`.

`FormalCoord.lift` works for any nilpotent thickening; `UnramCoord.ext`
gives uniqueness. Conversely `FormalCoord.of_lift`, `UnramCoord.of_ext`
require only square-zero extensions of the given ring itself.

`FormalCoord.comp` etc.: argument order follows `FormallySmooth.comp`
(first hypothesis for the first hom, then the second). Also
`FormalCoord.postcomp` (second factor just formally smooth),
`FormalCoord.precomp` (first factor just formally smooth),
`FormalCoord.of_comp` (first factor has uniqueness for some coordinates).
-/

section
noncomputable section

namespace RingHom

universe u v w

open Function

variable {R : Type u} {A : Type v} {B C : Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {f : R →+* A} {g : A →+* B}

variable {ι : Type w} {κ : Type*} {z : ι → A} {t : κ → B}
open MvPolynomial

lemma FormalChart.formallySmooth (h : f.FormalChart z) : f.FormallySmooth :=
  h.formalCoord.formallySmooth

lemma FormalChart.reindex (h : f.FormalChart z) (e : κ ≃ ι) :
    f.FormalChart (z ∘ e) :=
  formalChart_iff.mpr ⟨h.formalCoord.restrict e.injective, h.unramCoord.mono
    (by rw [e.surjective.range_comp])⟩

lemma unramCoord_empty [IsEmpty ι] : f.UnramCoord z ↔ f.FormallyUnramified :=
  ⟨fun h ↦ .of_ext fun _ _ _ sq _ _ ha hb hab ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab isEmptyElim,
   fun h ↦ h.unramCoord _⟩

lemma formalChart_empty [IsEmpty ι] : f.FormalChart z ↔ f.FormallyEtale := by
  rw [formalChart_iff, formallyEtale_iff, formalCoord_empty, unramCoord_empty]

lemma FormalChart.comp (hf : f.FormalChart z) (hg : g.FormalChart t) :
    (g.comp f).FormalChart (Sum.elim (g ∘ z) t) :=
  formalChart_iff.mpr ⟨hf.formalCoord.comp hg.formalCoord, hf.unramCoord.comp hg.unramCoord⟩

lemma UnramCoord.postcomp (hf : f.UnramCoord z) (hg : g.FormallyUnramified) :
    (g.comp f).UnramCoord (g ∘ z) := by
  unfold UnramCoord
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallyUnramified
  rw [← comp_eval₂Hom]
  exact .comp hf hg

lemma UnramCoord.of_comp (h : (g.comp f).UnramCoord (Sum.elim (g ∘ z) t)) :
    g.UnramCoord t :=
  of_ext fun _ _ _ sq _ _ ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm)
    (by rw [← RingHom.comp_assoc, hab, RingHom.comp_assoc])
    (Sum.rec (fun i ↦ RingHom.congr_fun hab (z i)) he)

section Quotient

variable {w : κ → A}

/-- Killing some coordinates. -/
lemma FormalCoord.quotient (h : f.FormalCoord (Sum.elim z w))
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormalCoord (g ∘ w) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  have hz (i) : g (z i) = 0 :=
    show z i ∈ ker g from hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨a, hp, hr', he⟩ := h.lift surj ⟨2, sq⟩ hr (Sum.elim 0 v)
    (Sum.rec (fun i ↦ (map_zero p).trans (hz i).symm) hv)
  have ha : ker g ≤ ker a := by
    rw [hk, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact he (.inl i)
  let b := g.liftOfSurjective hg ⟨a, ha⟩
  have hb : b.comp g = a := g.liftOfSurjective_comp ..
  exact ⟨b, (RingHom.cancel_right hg).mp (by rw [RingHom.comp_assoc, hb, hp]; rfl),
    by rw [← RingHom.comp_assoc, hb, hr'], fun j ↦
      (RingHom.congr_fun hb (w j)).trans (he (.inr j))⟩

lemma UnramCoord.quotient (h : f.UnramCoord (Sum.elim z w))
    (hg : g.FormallyUnramified) (hz : ∀ i, g (z i) = 0) :
    (g.comp f).UnramCoord (g ∘ w) := by
  refine of_ext fun D _ p sq a b ha hb hab hw ↦ ?_
  refine (h.postcomp hg).ext ⟨2, sq⟩ (ha.trans hb.symm) hab (Sum.rec (fun i ↦ ?_) hw)
  simp [hz]

lemma FormalChart.quotient (h : f.FormalChart (Sum.elim z w))
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormalChart (g ∘ w) :=
  formalChart_iff.mpr ⟨h.formalCoord.quotient hg hk, h.unramCoord.quotient (.of_surjective hg)
    fun i ↦ show z i ∈ ker g from hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩⟩

lemma FormalCoord.formallySmooth_quotient (h : f.FormalCoord z)
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormallySmooth := by
  have hh : f.FormalCoord (Sum.elim z Empty.elim) := by
    convert h.restrict (Equiv.sumEmpty ι Empty).injective using 1
    all_goals try with_reducible_and_instances rfl
    exact funext (Sum.rec (fun _ ↦ rfl) isEmptyElim)
  exact formalCoord_empty.mp (hh.quotient hg hk)

end Quotient

end RingHom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Basic
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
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

lemma FPAt.eventually (h : f.FPAt x) : ∀ᶠ y in 𝓝 x, f.FPAt y := by
  obtain ⟨U, hx, hU⟩ := h
  exact mem_of_superset (U.isOpen.mem_nhds hx) fun y hy ↦ ⟨U, hy, hU⟩

variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} {x' : X'}

lemma EtaleAt.smoothAt (h : f.EtaleAt x) : f.SmoothAt x :=
  ⟨h.fpAt, h.formal.formallySmooth⟩

variable {ι κ : Type*} {z : ι → X.Os x} {t : κ → Y.Os (f x)}

lemma Chart.reindex (h : f.Chart x z) (e : κ ≃ ι) : f.Chart x (z ∘ e) :=
  ⟨h.fpAt, h.formal.reindex e⟩

lemma chart_empty [IsEmpty ι] : f.Chart x z ↔ f.EtaleAt x :=
  ⟨fun h ↦ ⟨h.fpAt, RingHom.formalChart_empty.mp h.formal⟩,
   fun h ↦ ⟨h.fpAt, RingHom.formalChart_empty.mpr h.formal⟩⟩

lemma EtaleAt.comp (hf : f.EtaleAt x) (hg : g.EtaleAt (f x)) :
    (f ≫ g).EtaleAt x :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩

section

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  {a : R →+* A} {b : A →+* B} {w : ι → A}

lemma _root_.RingHom.FormalChart.of_postcomp_bijective
    (h : (b.comp a).FormalChart (b ∘ w)) (hb : Function.Bijective b) : a.FormalChart w := by
  let e := RingEquiv.ofBijective b hb
  simpa only [Function.comp_def, show ∀ x, e.symm.toRingHom (b x) = x from e.symm_apply_apply,
    show e.symm.toRingHom.comp (b.comp a) = a from RingHom.ext fun _ ↦ e.symm_apply_apply _]
    using h.postcomp (g := e.symm.toRingHom) (.of_bijective e.symm.bijective)

end

lemma Chart.of_open (h : (f ≫ g).Chart x (f.mapOs x ∘ t)) [IsOpenImmersion f] :
    g.Chart (f x) t := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_open, hr.of_postcomp_bijective (bijective_stalk_open ..)⟩

lemma EtaleAt.of_open (h : (f ≫ g).EtaleAt x) [IsOpenImmersion f] :
    g.EtaleAt (f x) :=
  (chart_empty (z := Empty.elim)).mp (Chart.of_open (chart_empty.mpr h))

lemma SmoothAt.nhds (h : f.SmoothAt x) : ∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ f) := by
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U, op⟩, hx, smooth_iff_forall_smoothAt.mpr fun y ↦
    (smoothAt _ y).comp (hU y.property)⟩

lemma SmoothAt.baseChange (sq : IsPullback i f' f j) (hf : f.SmoothAt (i x')) :
    f'.SmoothAt x' := by
  obtain ⟨U, hx, hU⟩ := hf.nhds
  have : Smooth ((i ⁻¹ᵁ U).ι ≫ f') := MorphismProperty.of_isPullback (P := @Smooth)
    ((isPullback_morphismRestrict i U).paste_vert sq) hU
  exact (smoothAt ((i ⁻¹ᵁ U).ι ≫ f') ⟨x', hx⟩).of_open

section affine

variable {U : Y.Opens} {V : X.Opens}

lemma comp_germOs_appLE (f : X ⟶ Y) (e : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    (f.mapOs x).comp (Y.germOs U (f x) (e hx)) =
      (X.germOs V x hx).comp (f.appLE U V e).hom :=
  RingHom.ext fun a ↦ (f.mapOs_germOs _ _ _ _).trans
    (X.germOs_res (CategoryTheory.homOfLE e) x hx (f.app U a)).symm

lemma formallyUnramified_mapOs_iff (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    letI := (f.appLE U V e).hom.toAlgebra
    (f.mapOs x).FormallyUnramified ↔
      hV.primeIdealOf ⟨x, hx⟩ ∈ Algebra.unramifiedLocus Γ(Y, U) Γ(X, V) := by
  let := (f.appLE U V e).hom.toAlgebra
  let := (X.germOs V x hx).toAlgebra
  let := ((X.germOs V x hx).comp (f.appLE U V e).hom).toAlgebra
  let p := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsLocalization.AtPrime (X.Os x) p := hV.isLocalization_stalk ⟨x, hx⟩
  have : IsScalarTower Γ(Y, U) Γ(X, V) (X.Os x) := .of_algebraMap_eq' rfl
  refine Iff.trans (b := ((f.mapOs x).comp (Y.germOs U (f x) (e hx))).FormallyUnramified)
    ⟨(hU.formallyEtale_germOs _).formallyUnramified.comp, .of_comp⟩ ?_
  rw [comp_germOs_appLE f e hx]
  exact Algebra.FormallyUnramified.iff_of_equiv ((IsLocalization.algEquiv
    p.primeCompl (X.Os x) (Localization.AtPrime p)).restrictScalars Γ(Y, U))

lemma formallyUnramified_iff_forall_mapOs :
    FormallyUnramified f ↔ ∀ x, (f.mapOs x).FormallyUnramified := by
  refine ⟨fun _ x ↦ FormallyUnramified.stalkMap _ _, fun h ↦
    ⟨fun {U} hU {V} hV e ↦ ?_⟩⟩
  let := (f.appLE U V e).hom.toAlgebra
  refine Algebra.formallyUnramified_iff_forall.mpr fun q ↦ ?_
  have hs : Function.Surjective hV.primeIdealOf := fun q ↦
    ⟨hV.isoSpec.inv q, congrArg (fun (g : Spec Γ(X,V) ⟶ Spec Γ(X,V)) ↦ g q) hV.isoSpec.inv_hom_id⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := hs q
  exact (formallyUnramified_mapOs_iff hU hV e hx).mp (h x)

lemma eventually_formallyUnramified_mapOs [LocallyOfFiniteType f]
    (h : (f.mapOs x).FormallyUnramified) :
    ∀ᶠ y in 𝓝 x, (f.mapOs y).FormallyUnramified := by
  obtain ⟨U, V, hU, hV, e, hx⟩ := f.exists_affine_pair_nhds x
  let := (f.appLE U V e).hom.toAlgebra
  have : Algebra.FiniteType Γ(Y, U) Γ(X, V) := f.finiteType_appLE hU hV e
  have op : IsOpen (hV.primeIdealOf ⁻¹' Algebra.unramifiedLocus Γ(Y, U) Γ(X, V)) :=
    Algebra.isOpen_unramifiedLocus.preimage hV.isoSpec.hom.continuous
  apply mem_of_superset ((V.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds
    ⟨⟨x, hx⟩, (formallyUnramified_mapOs_iff hU hV e hx).mp h, rfl⟩)
  rintro _ ⟨⟨y, hy⟩, h', rfl⟩
  exact (formallyUnramified_mapOs_iff hU hV e hy).mpr h'

end affine

lemma etaleAt_iff :
    f.EtaleAt x ↔ f.SmoothAt x ∧ (f.mapOs x).FormallyUnramified :=
  ⟨fun h ↦ ⟨h.smoothAt, h.formal.formallyUnramified⟩,
    fun ⟨s, u⟩ ↦ ⟨s.fpAt, RingHom.formallyEtale_iff.mpr ⟨s.formal, u⟩⟩⟩

lemma etale_iff_forall_etaleAt : AlgebraicGeometry.Etale f ↔ ∀ x, f.EtaleAt x := by
  refine ⟨fun _ ↦ f.etaleAt, fun h ↦ ?_⟩
  have := smooth_iff_forall_smoothAt.mpr (fun x ↦ (h x).smoothAt)
  have := formallyUnramified_iff_forall_mapOs.mpr (fun x ↦ (h x).formal.formallyUnramified)
  exact AlgebraicGeometry.Etale.of_formallyUnramified_of_flat _

set_option backward.isDefEq.respectTransparency.types false in
lemma EtaleAt.eventually (h : f.EtaleAt x) : ∀ᶠ y in 𝓝 x, f.EtaleAt y := by
  obtain ⟨U, hx, hU⟩ := h.smoothAt.nhds
  have atU := ((U.ι.etaleAt ⟨x, hx⟩).comp h).formal.formallyUnramified
  obtain ⟨V, hV, op, hxV⟩ := mem_nhds_iff.mp (eventually_formallyUnramified_mapOs atU)
  apply mem_of_superset ((U.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds ⟨⟨x, hx⟩, hxV, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact EtaleAt.of_open (etaleAt_iff.mpr ⟨Hom.smoothAt _ y, hV hy⟩)

lemma EtaleAt.nhds (h : f.EtaleAt x) :
    ∃ U : X.Opens, x ∈ U ∧ AlgebraicGeometry.Etale (U.ι ≫ f) := by
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U, op⟩, hx, etale_iff_forall_etaleAt.mpr fun y ↦
    (etaleAt _ y).comp (hU y.property)⟩

lemma EtaleAt.baseChange (sq : IsPullback i f' f j) (hf : f.EtaleAt (i x')) :
    f'.EtaleAt x' := by
  obtain ⟨U, hx, hU⟩ := hf.nhds
  have : AlgebraicGeometry.Etale ((i ⁻¹ᵁ U).ι ≫ f') :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
      ((isPullback_morphismRestrict i U).paste_vert sq) hU
  exact (etaleAt ((i ⁻¹ᵁ U).ι ≫ f') ⟨x', hx⟩).of_open

set_option backward.isDefEq.respectTransparency.types false in
lemma FPAt.essFiniteType (h : f.FPAt x) : (f.mapOs x).EssFiniteType := by
  obtain ⟨U, hx, hU⟩ := h
  refine (RingHom.EssFiniteType.respectsIso.cancel_right_isIso
    (f.stalkMap (U.ι ⟨x, hx⟩)) (U.ι.stalkMap ⟨x, hx⟩)).mp ?_
  have : ((U.ι ≫ f).mapOs ⟨x, hx⟩).EssFiniteType := LocallyOfFiniteType.stalkMap _ _
  rw [comp_mapOs] at this
  exact this

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Affine
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Affine-space coordinates

* `AffineSpace.raw`, `homOfRaw`: universal property in terms of
  globally regular raw functions; `AffineSpace.pt` for points.
* `AffineSpace.chart`: the raw functions on (finite-dimensional)
  affine space are coordinates.
* `coord_iff`, `chart_iff` in `AffineSpace`: relative coordinates
  correspond to a smooth (resp. étale) map to affine space near
  the point.
* `Scheme.Hom.Coord.eventually`, `Chart.eventually`: the condition
  that given regular functions form coordinates is open.
* Affine compatibility: `Sp.forall_coord_map_iff`,
  `Scheme.Hom.forall_coord_iff_affine`, `Coord.exists_affine`.
-/

section
noncomputable section
open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u v

variable {n : Type u} {S T X Y : Scheme.{u}}

namespace Scheme.Hom

variable {f : X ⟶ S} {x : X} {ι κ : Type*}

lemma chart_reindex_iff {z : ι → X.Os x} (e : κ ≃ ι) :
    f.Chart x (z ∘ e) ↔ f.Chart x z :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.reindex e.symm,
    fun h ↦ h.reindex e⟩

lemma chart_iff_open (j : Y ⟶ X) [IsOpenImmersion j] (y : Y) (z : ι → X.Os (j y)) :
    f.Chart (j y) z ↔ (j ≫ f).Chart y (j.mapOs y ∘ z) :=
  ⟨fun h ↦ h.precomp (j.etaleAt y), fun h ↦ h.of_open⟩

lemma chart_iff_affineSpace [Finite n] (j : Y ⟶ X) [IsOpenImmersion j]
    (a : Y ⟶ 𝔸(n; S)) (he : a ≫ 𝔸(n; S) ↘ S = j ≫ f)
    {z : n → X.Raw} (hz : ∀ i, a.rawMap (AffineSpace.raw S i) = j.rawMap (z i))
    (y : Y) :
    f.Chart (j y) (fun i ↦ z i (j y)) ↔ a.EtaleAt y :=
  (chart_iff_open j y _).trans (AffineSpace.chart_iff_of_eq a he fun i ↦ congrFun (hz i) y)

lemma Chart.eventually_aux [Finite n] {z : n → X.Raw} (hz : ∀ i, X.RegAt x (z i))
    (h : f.Chart x (fun i ↦ z i x)) :
    ∀ᶠ y in 𝓝 x, f.Chart y (fun i ↦ z i y) := by
  obtain ⟨U, hx, -, hzU⟩ := exists_open_reg (eventually_true _) hz
  obtain ⟨a, he, ha⟩ := f.exists_affineSpace_on U hzU
  have hyp := chart_iff_affineSpace U.ι a he ha
  exact Eventually.filter_mono (U.ι.isOpenEmbedding.isOpenMap.nhds_le ⟨x, hx⟩)
    (eventually_map.mpr (((hyp ⟨x, hx⟩).mp h).eventually.mono fun y ↦ (hyp y).mpr))

lemma Chart.eventually [Finite ι] (z : ι → X.Raw)
    (h : f.Chart x (fun i ↦ z i x)) (hz : ∀ i, X.RegAt x (z i)) :
    ∀ᶠ y in 𝓝 x, f.Chart y (fun i ↦ z i y) := by
  let e := (equivShrink.{u} ι).symm
  have := Finite.of_injective _ e.injective
  exact (eventually_aux (z := z ∘ e) (fun i ↦ hz _) (h.reindex e)).mono
    fun _ hy ↦ (chart_reindex_iff e).mp hy

lemma exists_affineSpace_on_of_coord [Finite n] (U : X.Opens) (z : n → X.Raw)
    (hz : ∀ i, X.RegOn U (z i)) (h : ∀ y ∈ U, f.Coord y (fun i ↦ z i y)) :
    ∃ a : U.toScheme ⟶ 𝔸(n; S), Smooth a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      ∀ i, a.rawMap (AffineSpace.raw S i) = U.ι.rawMap (z i) := by
  obtain ⟨a, he, ha⟩ := f.exists_affineSpace_on U hz
  exact ⟨a, smooth_iff_forall_smoothAt.mpr (fun y ↦
    (coord_iff_affineSpace U.ι a he ha y).mp (h _ y.property)), he, ha⟩

lemma exists_affineSpace_on_of_chart [Finite n] (U : X.Opens) (z : n → X.Raw)
    (hz : ∀ i, X.RegOn U (z i)) (h : ∀ y ∈ U, f.Chart y (fun i ↦ z i y)) :
    ∃ a : U.toScheme ⟶ 𝔸(n; S), Etale a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      ∀ i, a.rawMap (AffineSpace.raw S i) = U.ι.rawMap (z i) := by
  obtain ⟨a, he, ha⟩ := f.exists_affineSpace_on U hz
  exact ⟨a, etale_iff_forall_etaleAt.mpr (fun y ↦
    (chart_iff_affineSpace U.ι a he ha y).mp (h _ y.property)), he, ha⟩

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_RingTangent
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

namespace RingHom

variable {f : R →+* A} {x : A →+* k}

variable {ι : Type*} {z : ι → A}

lemma FormalCoord.surjective_evalPi (hf : f.FormalCoord z) (x : A →+* k) :
    Surjective (Tangent.evalPi f x z) := by
  intro w
  obtain ⟨b, hb, hr, hz⟩ := hf.lift (p := DualNumber.red k)
    DualNumber.red_surjective DualNumber.red_nilpotent
    (r := (algebraMap k _).comp (x.comp f)) (a := x)
    (RingHom.ext fun _ ↦ DualNumber.red_algebraMap _)
    (fun i ↦ ⟨x (z i), w i⟩) (fun _ ↦ rfl)
  obtain ⟨v, rfl⟩ := Tangent.exists_dualHom b hb hr
  exact ⟨v, funext fun i ↦ congrArg TrivSqZeroExt.snd (hz i)⟩

lemma UnramCoord.ext_tangent (hf : f.UnramCoord z) {v w : f.Tangent x}
    (h : ∀ i, v (z i) = w (z i)) : v = w := by
  refine Tangent.dualHom_injective (hf.ext (p := DualNumber.red k)
    DualNumber.red_nilpotent
    (v.red_comp_dualHom.trans w.red_comp_dualHom.symm)
    (v.dualHom_comp.trans w.dualHom_comp.symm) (fun i ↦ ?_))
  ext <;> simp [h]

lemma FormalChart.bijective_evalPi (hf : f.FormalChart z) (x : A →+* k) :
    Bijective (Tangent.evalPi f x z) :=
  ⟨fun _ _ h ↦ hf.unramCoord.ext_tangent (congrFun h), hf.formalCoord.surjective_evalPi _⟩

end RingHom

end dualNumbers

open scoped KaehlerDifferential TensorProduct
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_TangentDefs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.RingHom.Tangent.snd_dualHom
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

/-- Relative tangent vectors to `f` at `x`. -/
abbrev Tangent (f : X ⟶ S) (x : X.pt k) :=
  (f.mapOs x.support).Tangent x.evalOs

variable {f : X ⟶ S} {g : Y ⟶ T} {x : X.pt k} {y : Y.pt k}

namespace Tangent

def raw (v : f.Tangent x) (s : X.Raw) : k :=
  v (s x.support)

variable (v w : f.Tangent x)

@[simp] lemma zero_raw (s : X.Raw) : (0 : f.Tangent x).raw s = 0 := rfl
@[simp] lemma add_raw (s : X.Raw) : (v + w).raw s = v.raw s + w.raw s := rfl
@[simp] lemma sub_raw (s : X.Raw) : (v - w).raw s = v.raw s - w.raw s := rfl
@[simp] lemma neg_raw (s : X.Raw) : (-v).raw s = -v.raw s := rfl
@[simp] lemma smul_raw (c : k) (s : X.Raw) : (c • v).raw s = c * v.raw s := rfl

@[simp]
lemma raw_base (s : S.Raw) : v.raw (f.rawMap s) = 0 :=
  RingHom.Tangent.base v _

@[simp] lemma raw_zero : v.raw 0 = 0 := map_zero v
@[simp] lemma raw_one : v.raw 1 = 0 := RingHom.Tangent.one v
@[simp] lemma raw_add (s t : X.Raw) : v.raw (s + t) = v.raw s + v.raw t :=
  map_add v (s _) (t _)
@[simp] lemma raw_sub (s t : X.Raw) : v.raw (s - t) = v.raw s - v.raw t :=
  map_sub v (s _) (t _)

end Tangent

/-- Differential of `a`, relative to a base map `b`. -/
def dPt (a : X ⟶ Y) (b : S ⟶ T) {f : X ⟶ S} {g : Y ⟶ T}
    (h : a ≫ g = f ≫ b) (e : a.pt x = y) :
    f.Tangent x →ₗ[k] g.Tangent y := by
  subst y
  have eq : b (f x.support) = g (a x.support) :=
    congrArg (fun c : X ⟶ T ↦ c x.support) h.symm
  have sq : (a.mapOs x.support).comp (g.mapOs (a x.support)) =
      (f.mapOs x.support).comp (b.mapOs' _ _ eq) := by
    refine (a.comp_mapOs' g x.support _ _ rfl rfl).symm.trans
      (Eq.trans ?_ (f.comp_mapOs' b x.support _ _ rfl eq))
    simp only [h]
  exact RingHom.Tangent.push (b.mapOs' _ _ eq) (a.mapOs x.support) sq
    (Scheme.pt.evalOs_pt a x).symm

@[simp]
lemma dPt_raw (a : X ⟶ Y) (b : S ⟶ T) (h : a ≫ g = f ≫ b)
    (e : a.pt x = y) (v : f.Tangent x) (s : Y.Raw) :
    (a.dPt b h e v).raw s = v.raw (a.rawMap s) := by
  subst y
  rfl

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Tangent
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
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

namespace DualNumber

variable {k : Type*} [CommRing k] [IsLocalRing k]

instance (priority := low) localRing : IsLocalRing k[ε] :=
  RingHom.isLocalRing_of_thickening (red k) red_surjective red_nilpotent

instance instIsLocalHomRingHomRed : IsLocalHom (red k) := .of_surjective _ red_surjective

end DualNumber

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Scheme.pt DualNumber

universe u

variable {X S : Scheme.{u}} {k ℓ : Type u} [CommRing k] [CommRing ℓ]
    [IsLocalRing k] [IsLocalRing ℓ]
    {f : X ⟶ S} {x : X.pt k} {y : X.pt ℓ}

namespace Tangent

def dualPt (v : f.Tangent x) : X.pt k[ε] :=
  (X.ptOs x.support).map v.dualHom

variable (v : f.Tangent x)

@[simp]
lemma map_red_dualPt : v.dualPt.map (red k) = x := by
  rw [dualPt, map_map, RingHom.Tangent.red_comp_dualHom, ptOs_map_evalOs]

@[simp]
lemma support_dualPt : v.dualPt.support = x.support := by
  rw [← support_map _ (red k), map_red_dualPt]

end Tangent

open scoped TensorProduct

section square

variable {Y T : Scheme.{u}} {g : Y ⟶ T} {w : Y.pt k}

/-- Differential with the identity as base map. -/
def relD (a : X ⟶ Y) {f : X ⟶ S} {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) : f.Tangent x →ₗ[k] g.Tangent w :=
  a.dPt (𝟙 S) (h.trans (Category.comp_id _).symm) hx

@[simp]
lemma relD_raw (a : X ⟶ Y) {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (v : f.Tangent x) (s : Y.Raw) :
    (a.relD h hx v).raw s = v.raw (a.rawMap s) :=
  dPt_raw ..

/-- Include vertical tangent vectors. -/
def vertIncl (a : X ⟶ Y) {f : X ⟶ S} (g : Y ⟶ S) (h : a ≫ g = f)
    (x : X.pt k) : a.Tangent x →ₗ[k] f.Tangent x :=
  dPt (𝟙 X) g (by rw [Category.id_comp, h]) (pt_id x)

@[simp] lemma vertIncl_raw (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (v : a.Tangent x) (s : X.Raw) : (a.vertIncl g h x v).raw s = v.raw s := by
  rw [vertIncl, dPt_raw, id_rawMap, RingHom.id_apply]

end square

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Rdim
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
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

namespace RingHom

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
variable [IsLocalRing A] {f : R →+* A}

lemma FormallySmooth.basis_tangent (h : f.FormallySmooth) (he : f.EssFiniteType) (x : A →+* B) :
    Nonempty (Basis (Fin f.rdim) B (f.Tangent x)) := by
  algebraize [f, x]
  have : Free A Ω[A⁄R] := Module.free_of_flat_of_isLocalRing
  exact ⟨((finBasis A Ω[A⁄R]).baseChange B).dualBasis.map (Tangent.dualEquiv R A B)⟩

lemma FormallySmooth.finrank_tangent (h : f.FormallySmooth) (he : f.EssFiniteType)
    [Nontrivial B] (x : A →+* B) : finrank B (f.Tangent x) = f.rdim := by
  obtain ⟨b⟩ := h.basis_tangent he x
  rw [finrank_eq_card_basis b, Fintype.card_fin]

lemma FormalChart.rdim {ι : Type*} [_root_.Finite ι] {z : ι → A}
    (h : f.FormalChart z) (he : f.EssFiniteType) :
    f.rdim = Nat.card ι := by
  rw [← h.formallySmooth.finrank_tangent he (RingHom.id A),
    (LinearEquiv.ofBijective _ (h.bijective_evalPi _)).finrank_eq]
  let := Fintype.ofFinite ι
  rw [finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory

universe u

variable {X S T : Scheme.{u}} {f : X ⟶ S} {g : S ⟶ T} {x : X}
variable {A : Type u} [CommRing A] [IsLocalRing A] {a : X.pt A}

lemma Chart.rdim {ι : Type*} [_root_.Finite ι] {z : ι → X.Os x} (h : f.Chart x z) :
    f.rdim x = Nat.card ι :=
  h.formal.rdim h.fpAt.essFiniteType

end AlgebraicGeometry.Scheme.Hom
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_RingCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

section Algebra

variable [Algebra R A]

lemma criteria :
    ((algebraMap R A).FormalCoord z ↔ Algebra.FormallySmooth R A ∧
      ∃ l : Ω[A⁄R] →ₗ[A] (ι →₀ A), ∀ i, l (D R A (z i)) = Finsupp.single i 1) ∧
    ((algebraMap R A).UnramCoord z ↔
      Submodule.span A (Set.range (D R A ∘ z)) = ⊤) := by
  let P := MvPolynomial ι R
  let g : P →ₐ[R] A := MvPolynomial.aeval z
  let := g.toAlgebra
  have : IsScalarTower R P A := .of_algebraMap_eq' g.comp_algebraMap.symm
  let b := (mvPolynomialBasis R ι).baseChange A
  have hb (i : ι) : mapBaseChange R P A (b i) = D R A (z i) := by
    rw [Basis.baseChange_apply, mapBaseChange_tmul, one_smul, mvPolynomialBasis_apply, map_D]
    congr 1
    exact MvPolynomial.aeval_X _ _
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · have : Algebra.FormallySmooth R A := formallySmooth_algebraMap.mp h.formallySmooth
    obtain ⟨l, hl⟩ := (Algebra.formallySmooth_iff_split_mapBaseChange R P A).mp h
    refine ⟨this, b.repr.toLinearMap ∘ₗ l, fun i => ?_⟩
    rw [← hb, LinearMap.comp_apply, ← LinearMap.comp_apply l, hl]
    exact b.repr_self i
  · rintro ⟨_, l, hl⟩
    apply (Algebra.formallySmooth_iff_split_mapBaseChange R P A).mpr
    refine ⟨b.repr.symm.toLinearMap ∘ₗ l, b.ext fun i => ?_⟩
    simp [hb, hl]
  · refine (Algebra.formallyUnramified_iff_surjective_mapBaseChange R P A).trans ?_
    rw [← show mapBaseChange R P A ∘ b = D R A ∘ z from funext hb,
      Set.range_comp, ← Submodule.map_span, b.span_eq, ← LinearMap.range_eq_map,
      LinearMap.range_eq_top]

lemma formalCoord_iff :
    (algebraMap R A).FormalCoord z ↔ Algebra.FormallySmooth R A ∧
      ∃ l : Ω[A⁄R] →ₗ[A] (ι →₀ A), ∀ i, l (D R A (z i)) = Finsupp.single i 1 :=
  criteria.1

lemma unramCoord_iff :
    (algebraMap R A).UnramCoord z ↔
      Submodule.span A (Set.range (D R A ∘ z)) = ⊤ :=
  criteria.2

lemma FormalCoord.exists_linearMap (h : (algebraMap R A).FormalCoord z)
    {M : Type*} [AddCommMonoid M] [Module A M] (v : ι → M) :
    ∃ l : Ω[A⁄R] →ₗ[A] M, ∀ i, l (D R A (z i)) = v i := by
  obtain ⟨_, l, hl⟩ := formalCoord_iff.mp h
  exact ⟨Finsupp.linearCombination A v ∘ₗ l, by simp [hl]⟩

lemma FormalCoord.linearIndependent (h : (algebraMap R A).FormalCoord z) :
    LinearIndependent A (D R A ∘ z) := by
  obtain ⟨l, hl⟩ := h.exists_linearMap (Finsupp.basisSingleOne (R := A))
  exact .of_comp l (by
    rw [show l ∘ D R A ∘ z = _ from funext hl]
    exact Basis.linearIndependent _)

def FormalChart.basis (h : (algebraMap R A).FormalChart z) :
    Basis ι A Ω[A⁄R] :=
  .mk h.formalCoord.linearIndependent (unramCoord_iff.mp h.unramCoord).ge

lemma FormalChart.of_basis (hf : Algebra.FormallySmooth R A)
    (b : Basis ι A Ω[A⁄R]) (hb : ∀ i, b i = D R A (z i)) :
    (algebraMap R A).FormalChart z := by
  rw [formalChart_iff, formalCoord_iff, unramCoord_iff,
    ← show ⇑b = D R A ∘ z from funext hb]
  exact ⟨⟨hf, b.repr.toLinearMap, by simp [← hb]⟩, b.span_eq⟩

end Algebra

section

variable [Nontrivial A]

lemma FormalChart.rdim_eq (h : f.FormalChart z) : f.rdim = Nat.card ι := by
  let := f.toAlgebra
  exact finrank_eq_nat_card_basis (FormalChart.basis (R := R) h)

lemma FormalCoord.injective (h : f.FormalCoord z) : Injective z := by
  let := f.toAlgebra
  exact (FormalCoord.linearIndependent (R := R) h).injective.of_comp

lemma FormalCoord.finite (h : f.FormalCoord z) (ft : f.EssFiniteType) :
    _root_.Finite ι := by
  let := f.toAlgebra
  have : Algebra.EssFiniteType R A := ft
  exact (FormalCoord.linearIndependent (R := R) h).finite

lemma FormalCoord.card_le (h : f.FormalCoord z) (ft : f.EssFiniteType) :
    Nat.card ι ≤ f.rdim := by
  let := f.toAlgebra
  have : Algebra.EssFiniteType R A := ft
  have := h.finite ft
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  exact (FormalCoord.linearIndependent (R := R) h).fintype_card_le_finrank

end

lemma unramCoord_id (f : R →+* A) : f.UnramCoord (@_root_.id A) :=
  UnramCoord.of_ext fun _ _ _ _ _ _ _ _ _ he => RingHom.ext he

section Local

variable [IsLocalRing A]

lemma UnramCoord.exists_chart (h : f.UnramCoord z) (hf : f.FormallySmooth)
    (ft : f.EssFiniteType) :
    ∃ a : Fin f.rdim → ι, f.FormalChart (z ∘ a) := by
  let := f.toAlgebra
  have : Algebra.FormallySmooth R A := hf
  have : Algebra.EssFiniteType R A := ft
  obtain ⟨κ, a, b, hb⟩ := exists_basis_of_span_of_flat (D R A ∘ z) (unramCoord_iff.mp h)
  have hc : f.FormalChart (z ∘ a) := FormalChart.of_basis ‹_› b hb
  have := hc.formalCoord.finite ft
  rw [hc.rdim_eq]
  exact ⟨a ∘ (Finite.equivFin κ).symm, hc.reindex (Finite.equivFin κ).symm⟩

lemma FormallySmooth.exists_chart (h : f.FormallySmooth) (ft : f.EssFiniteType) :
    ∃ z : Fin f.rdim → A, f.FormalChart z :=
  (unramCoord_id f).exists_chart h ft

lemma UnramCoord.chart (h : f.UnramCoord z) (hf : f.FormallySmooth)
    (ft : f.EssFiniteType) [_root_.Finite ι] (le : Nat.card ι ≤ f.rdim) :
    f.FormalChart z := by
  obtain ⟨a, ha⟩ := h.exists_chart hf ft
  have inj := ha.formalCoord.injective.of_comp
  have eq := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fin] at eq
  let e := Equiv.ofBijective a ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨inj, (Nat.card_fin _).trans (le_antisymm eq le)⟩)
  convert (show f.FormalChart (z ∘ e) from ha).reindex e.symm using 1
  all_goals try with_reducible_and_instances rfl
  ext
  simp

lemma FormalCoord.exists_chart_of_unramCoord (h : f.FormalCoord z) (ft : f.EssFiniteType)
    {t : κ → A} (ht : f.UnramCoord (Sum.elim z t)) :
    ∃ a : Fin (f.rdim - Nat.card ι) → κ, f.FormalChart (Sum.elim z (t ∘ a)) := by
  let p := algebraMap R (MvPolynomial ι R)
  let g := MvPolynomial.eval₂Hom f z
  have ge : g.comp p = f := RingHom.ext (MvPolynomial.eval₂Hom_C _ _)
  have gz : g ∘ MvPolynomial.X = z := funext (MvPolynomial.eval₂Hom_X' _ _)
  have gt : g.UnramCoord t :=
    .of_comp (f := p) (z := MvPolynomial.X) (by rw [ge, gz]; exact ht)
  obtain ⟨a, ha⟩ := gt.exists_chart h (.of_comp p (by rwa [ge]))
  have hp : p.FormalChart MvPolynomial.X := formalChart_X _ _
  have hc := hp.comp ha
  rw [ge, gz] at hc
  have := h.finite ft
  rw [hc.rdim_eq, Nat.card_sum, Nat.card_fin, Nat.add_sub_cancel_left]
  exact ⟨a, hc⟩

lemma FormalCoord.exists_chart (h : f.FormalCoord z) (ft : f.EssFiniteType) :
    ∃ t : Fin (f.rdim - Nat.card ι) → A, f.FormalChart (Sum.elim z t) :=
  h.exists_chart_of_unramCoord ft (t := _root_.id)
    ((unramCoord_id f).mono fun a _ => ⟨.inr a, rfl⟩)

open IsLocalRing
local notation "k" => ResidueField A

lemma FormalCoord.of_linearIndependent [Algebra R A] [Algebra.EssFiniteType R A]
    (hf : Algebra.FormallySmooth R A)
    (li : LinearIndependent k (TensorProduct.mk A k Ω[A⁄R] 1 ∘ D R A ∘ z)) :
    (algebraMap R A).FormalCoord z := by
  have := li.finite
  have : Free A Ω[A⁄R] := free_of_flat_of_isLocalRing
  let p := Finsupp.linearCombination A (D R A ∘ z)
  let b := (Finsupp.basisSingleOne (R := A) (ι := ι)).baseChange k
  have he : (p.baseChange k).comp b.repr.symm.toLinearMap =
      Finsupp.linearCombination k (TensorProduct.mk A k Ω[A⁄R] 1 ∘ D R A ∘ z) := by
    ext i
    simp [b, p]
  have hi : Injective (p.baseChange k) := by
    rw [linearIndependent_iff_injective_finsuppLinearCombination, ← he] at li
    intro x y h
    obtain ⟨x,rfl⟩ := b.repr.symm.surjective x
    obtain ⟨y,rfl⟩ := b.repr.symm.surjective y
    exact congrArg _ (li h)
  obtain ⟨l, hl⟩ := (split_injective_iff_lTensor_residueField_injective p).mpr hi
  rw [formalCoord_iff]
  refine ⟨hf, l, fun i => ?_⟩
  simpa [p] using LinearMap.congr_fun hl (Finsupp.single i 1)

variable [Algebra R A] [Algebra.EssFiniteType R A]
    {K : Type*} [Field K] [Algebra A K] [IsLocalHom (algebraMap A K)]

/-- Test independence by individual dual vectors over any residue extension. -/
lemma FormalCoord.of_dual [DecidableEq ι] (hf : Algebra.FormallySmooth R A)
    (h : ∀ i, ∃ l : Ω[A⁄R] →ₗ[A] K, ∀ j, l (D R A (z j)) = if j = i then 1 else 0) :
    (algebraMap R A).FormalCoord z := by
  let := (ResidueField.lift (algebraMap A K)).toAlgebra
  have : IsScalarTower A k K := .of_algebraMap_eq fun _ => rfl
  apply of_linearIndependent hf
  rw [linearIndependent_iff']
  intro t w e i hi
  obtain ⟨l, hl⟩ := h i
  apply (algebraMap k K).injective
  simpa [hl, ite_smul, smul_ite, Algebra.smul_def, hi] using congrArg (l.liftBaseChange k) e

lemma FormalCoord.of_linearMap [IsLocalRing S] [Algebra A S] [IsLocalHom (algebraMap A S)]
    (hf : Algebra.FormallySmooth R A)
    (h : ∀ v : ι → S, ∃ l : Ω[A⁄R] →ₗ[A] S, ∀ i, l (D R A (z i)) = v i) :
    (algebraMap R A).FormalCoord z := by
  classical
  have : IsLocalHom (algebraMap A (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq A S]
    change IsLocalHom ((residue S).comp _)
    infer_instance
  refine of_dual (K := ResidueField S) hf fun i => ?_
  obtain ⟨l, hl⟩ := h (fun j => if j = i then 1 else 0)
  exact ⟨(IsScalarTower.toAlgHom A S (ResidueField S)).toLinearMap.comp l,
    fun j => by simp [hl, apply_ite]⟩

lemma UnramCoord.of_linearMap
    (h : ∀ l : Ω[A⁄R] →ₗ[A] K, (∀ i, l (D R A (z i)) = 0) → l = 0) :
    (algebraMap R A).UnramCoord z :=
  unramCoord_iff.mpr (span_eq_top_of_dual_field (v := D R A ∘ z) h)

end Local

end RingHom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Criterion
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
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

namespace RingHom
open Function

variable {R A B K : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [Field K]
    {f : R →+* A} {ι : Type*} {z : ι → A}

lemma formalCoord_iff_surjective_evalPi (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (x : A →+* B) [IsLocalHom x] :
    f.FormalCoord z ↔ Surjective (Tangent.evalPi f x z) := by
  refine ⟨fun h => h.surjective_evalPi x, fun h => ?_⟩
  algebraize [f, x]
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom x›
  refine FormalCoord.of_linearMap (R := R) (S := B) hf fun v => ?_
  obtain ⟨d, hd⟩ := h v
  obtain ⟨l, rfl⟩ := (Tangent.cotangentEquiv R A B).surjective d
  exact ⟨l, fun i => (Tangent.cotangentEquiv_apply ..).symm.trans (congrFun hd i)⟩

lemma unramCoord_iff_injective_evalPi (ft : f.EssFiniteType)
    (x : A →+* K) [IsLocalHom x] :
    f.UnramCoord z ↔ Injective (Tangent.evalPi f x z) := by
  refine ⟨fun h _ _ e => h.ext_tangent (congrFun e), fun h => ?_⟩
  algebraize [f, x]
  have : IsLocalHom (algebraMap A K) := ‹IsLocalHom x›
  refine UnramCoord.of_linearMap (R := R) (K := K) fun l hl =>
    (Tangent.cotangentEquiv R A K).injective (h ?_)
  rw [map_zero, map_zero]
  exact funext fun i => (Tangent.cotangentEquiv_apply l (z i)).trans (hl i)

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S Y : Scheme.{u}} {f : X ⟶ S} {x : X}
  {ι : Type*} {z : ι → X.Os x}

lemma Coord.exists_chart (h : f.Coord x z) :
    ∃ t : Fin (f.rdim x - Nat.card ι) → X.Os x, f.Chart x (Sum.elim z t) := by
  obtain ⟨t, ht⟩ := h.formal.exists_chart h.fpAt.essFiniteType
  exact ⟨t, h.fpAt, ht⟩

lemma SmoothAt.exists_chart (h : f.SmoothAt x) :
    ∃ z : Fin (f.rdim x) → X.Os x, f.Chart x z := by
  obtain ⟨z, hz⟩ := h.formal.exists_chart h.fpAt.essFiniteType
  exact ⟨z, h.fpAt, hz⟩

lemma SmoothAt.exists_chart_raw (h : f.SmoothAt x) :
    ∃ z : Fin (f.rdim x) → X.Raw,
      (∀ i, X.RegAt x (z i)) ∧ f.Chart x (fun i => z i x) := by
  obtain ⟨z, hz⟩ := h.exists_chart
  choose t ht et using fun i => X.exists_regAt (z i)
  exact ⟨t, ht, by simpa only [et]⟩

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_NilLift
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

section uniqueness

variable {a b : A →+* B}

lemma UnramCoord.ext_idempotent (hu : f.UnramCoord z) (ft : f.EssFiniteType)
    (hp : ∀ e ∈ ker p, IsIdempotentElem e → e = 0)
    (he : p.comp a = p.comp b) (hab : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b := by
  let I := Ideal.span ((fun x ↦ a x - b x) '' ft.finset)
  have fg : I.FG := Submodule.fg_span (ft.finset.finite_toSet.image _)
  have hle : I ≤ ker p := by
    rw [Ideal.span_le]
    rintro _ ⟨x, _, rfl⟩
    exact mem_ker.mpr (by rw [map_sub, sub_eq_zero]; exact RingHom.congr_fun he x)
  have hI : (Ideal.Quotient.mk I).comp a = (Ideal.Quotient.mk I).comp b :=
    ft.ext (by rw [RingHom.comp_assoc, RingHom.comp_assoc, hab])
      fun x hx ↦ Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨x, hx, rfl⟩)
  have sq : I ^ 2 ≤ I := Ideal.pow_le_self (by decide)
  have nilp : IsNilpotent (ker (Ideal.Quotient.factor sq)) := by
    use 2
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  let q := Ideal.Quotient.mk (I ^ 2)
  have hq : q.comp a = q.comp b :=
    hu.ext nilp (by simpa [← RingHom.comp_assoc, q] using hI)
      (by rw [RingHom.comp_assoc, RingHom.comp_assoc, hab])
      (fun i ↦ congrArg _ (hz i))
  have hidem : I ^ 2 = I :=
    sq.antisymm (Ideal.span_le.mpr (by
      rintro _ ⟨x, _, rfl⟩
      exact Ideal.Quotient.eq.mp (RingHom.congr_fun hq x)))
  obtain ⟨e, he, eI⟩ := (Ideal.isIdempotentElem_iff_of_fg _ fg).mp (by
    rw [IsIdempotentElem, ← pow_two, hidem])
  have eq : I = ⊥ := by
    rw [eI] at hle ⊢
    rw [hp _ (hle (Submodule.mem_span_singleton_self _)) he, Submodule.span_zero_singleton]
  exact RingHom.ext fun x ↦ sub_eq_zero.mp (show a x - b x ∈ (⊥ : Ideal B) by
    rw [← eq]
    exact Ideal.Quotient.eq.mp (RingHom.congr_fun hI x))

lemma UnramCoord.ext_jacobson (hu : f.UnramCoord z) (ft : f.EssFiniteType)
    (hp : ker p ≤ (⊥ : Ideal B).jacobson)
    (he : p.comp a = p.comp b) (hab : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b := by
  refine hu.ext_idempotent ft (fun e he hid ↦ ?_) he hab hz
  exact (Ideal.mem_jacobson_bot.mp (hp he) (-1)).mul_left_eq_zero.mp
    (by rw [mul_neg_one, mul_add, mul_neg, hid.eq, mul_one, neg_add_cancel])

lemma UnramCoord.ext_nil (hu : f.UnramCoord z) (ft : f.EssFiniteType)
    (hp : ker p ≤ nilradical B)
    (he : p.comp a = p.comp b) (hab : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b :=
  hu.ext_jacobson ft (hp.trans Ideal.radical_le_jacobson) he hab hz

end uniqueness

open MvPolynomial

lemma FormallySmooth.lift_nil (hf : f.FormallySmooth) (fp : f.FinitePresentation)
    (surj : Function.Surjective p) (hp : ker p ≤ nilradical B)
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r := by
  obtain ⟨I, fg, g, hg, c, gc, cf⟩ := fp.exists_lift_fg surj h
  have hi : I ≤ ker p := by
    intro x hx
    rw [← hg, mem_ker, comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have nilp : IsNilpotent (ker (Ideal.Quotient.mk I)) := by
    rw [Ideal.mk_ker]
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (hi.trans hp) fg
    exact ⟨n, le_bot_iff.mp hn⟩
  obtain ⟨b, hb, bf⟩ := hf.lift Ideal.Quotient.mk_surjective nilp cf.symm
  exact ⟨b, by rw [← hg, RingHom.comp_assoc, hb, gc], bf⟩

lemma FormalCoord.lift_nil [_root_.Finite ι] (hf : f.FormalCoord z) (fp : f.FinitePresentation)
    (surj : Function.Surjective p) (hp : ker p ≤ nilradical B)
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f)
    (v : ι → B) (hv : ∀ i, p (v i) = a (z i)) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r ∧ ∀ i, b (z i) = v i := by
  have : (eval₂Hom f z).FinitePresentation :=
    .of_comp_finiteType MvPolynomial.C (by rwa [eval₂Hom_comp_C])
      (finiteType_algebraMap.mpr inferInstance)
  obtain ⟨b, pb, hb⟩ := FormallySmooth.lift_nil hf this surj hp
    (r := eval₂Hom r v) (a := a) (by rw [comp_eval₂Hom, comp_eval₂Hom, h, funext hv])
  exact ⟨b, pb, RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hb (MvPolynomial.C x),
    fun i ↦ by simpa using RingHom.congr_fun hb (X i)⟩

end RingHom

namespace AlgebraicGeometry

open CategoryTheory

universe u

variable {X S : Scheme.{u}} {x : X} {ι : Type*}

namespace Scheme.Hom

variable {f : X ⟶ S}

section

variable {B C : Type*} [CommRing B] [CommRing C] {p : B →+* C}
  {z : ι → X.Os x}

lemma Coord.lift_mapOs_nil [Finite ι] (hf : f.Coord x z)
    (surj : Function.Surjective p) (hp : RingHom.ker p ≤ _root_.nilradical B)
    {r : S.Os (f x) →+* B} {a : X.Os x →+* C} (h : p.comp r = a.comp (f.mapOs x))
    (v : ι → B) (hv : ∀ i, p (v i) = a (z i)) :
    ∃ b : X.Os x →+* B, p.comp b = a ∧ b.comp (f.mapOs x) = r ∧ ∀ i, b (z i) = v i := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨V, hxV, e, t, -, hV, ht, fp, hc⟩ :=
    hf.exists_affine hU hx (W := ⊤) trivial
  obtain ⟨b, pb, hb, hz⟩ := hc.lift_nil fp surj hp
    (r := r.comp (S.germOs U _ hx)) (a := a.comp (X.germOs V _ hxV))
    (by rw [← RingHom.comp_assoc, h, RingHom.comp_assoc, comp_germOs_appLE _ e hxV,
      RingHom.comp_assoc]) v (by simpa only [RingHom.comp_apply, ht])
  let := (X.germOs V x hxV).toAlgebra
  have : IsLocalization.AtPrime (X.Os x) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    hV.isLocalization_stalk _
  obtain ⟨c, pc, cb⟩ := RingHom.localization_lift (a := a)
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl surj hp pb
  change c.comp (X.germOs ..) = b at cb
  refine ⟨c, pc, ?_, fun i ↦ by rw [← ht, ← RingHom.comp_apply, cb, hz]⟩
  let := (S.germOs U (f x) hx).toAlgebra
  have : IsLocalization.AtPrime (S.Os (f x)) (hU.primeIdealOf ⟨_, hx⟩).asIdeal :=
    hU.isLocalization_stalk _
  apply IsLocalization.ringHom_ext (hU.primeIdealOf ⟨_, hx⟩).asIdeal.primeCompl
  change (c.comp _).comp (S.germOs U _ hx) = _
  rw [RingHom.comp_assoc, comp_germOs_appLE _ e hxV, ← RingHom.comp_assoc, cb]
  exact hb

lemma Chart.ext_mapOs_nil (hf : f.Chart x z)
    (hp : RingHom.ker p ≤ _root_.nilradical B)
    {a b : X.Os x →+* B} (he : p.comp a = p.comp b)
    (h : a.comp (f.mapOs x) = b.comp (f.mapOs x))
    (hz : ∀ i, a (z i) = b (z i)) :
    a = b :=
  hf.formal.unramCoord.ext_nil hf.fpAt.essFiniteType hp he h hz

end

open Scheme.pt

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Point_SFT
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Separated schemes of finite type over S

A category wrapper over `S : Scheme`, with lightweight projections.
-/
section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u
variable {X S T Y Z : Scheme.{u}}
variable {R : Type u} [CommRing R]

namespace SFT

variable {A B C : SFT S}

variable {s : S.pt R}

instance instFaithfulSchemeForget : (forget S).Faithful := ⟨fun e => Hom.ext e⟩

end SFT

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Deep_Frob_Scheme
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

lemma AlgebraicGeometry.Scheme.Hom.Chart.nilCoord
    {X Y : Scheme.{u}} {f : X ⟶ Y} {x : X} {ι : Type*}
    [Finite ι] {z : ι → X.Os x} (h : f.Chart x z) :
    RingHom.NilCoord.{w} (f.mapOs x) z where
  lift hs hn := h.coord.lift_mapOs_nil hs (fun x hx => mem_nilradical.mpr (hn x hx))
  ext _ hn := h.ext_mapOs_nil (fun x hx => mem_nilradical.mpr (hn x hx))

open Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Point_Cart
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Product and base change for SFT schemes

Main objects and elementary API:

* `base S`: terminal; `prod A B`: product with `fst`, `snd`
* `Cart u A B`: cartesian arrow with respect to a morphism of bases `u`
* `baseChange` with chosen cartesian arrow `cart`
* `post`: change of base by postcomposing

We provide projected-product and cartesian-square calculations separately
from their pointwise counterparts (in further modules). In particular,
calculations without points may be done mainly with `simp` and the various
`ext` lemmas here.
-/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SFT

universe u
variable {S T U V : Scheme.{u}} {A B C D E : SFT S}

/-! ## Terminal -/

/-! ## Product -/

instance instIsIsoProdMap (f : A ⟶ B) (g : C ⟶ D) [IsIso f] [IsIso g] : IsIso (prodMap f g) :=
  (prodIso (asIso f) (asIso g)).isIso_hom

/-! ## Cartesian arrows -/

variable {A' B' C' : SFT T} {u : S ⟶ T}

namespace Cart

variable {a : Cart u A A'} {b : Cart u B B'} {c : Cart u C C'}
  {f : A ⟶ B} {g : A' ⟶ B'}

variable {v : T ⟶ U} {A'' B'' : SFT U}

instance instIsIsoSchemeHom (a : Cart u A A') [IsIso u] : IsIso a.hom :=
  a.pb.isIso_fst_of_isIso

end Cart

/-! ## Base change -/

/-! ## Postcomposition -/

instance instIsIsoPost (f : A ⟶ B) (u : S ⟶ T) [IsSFT u] [IsIso f] : IsIso (f.post u) :=
  inferInstanceAs (IsIso ((postFunctor u).map f))

/-! ## Products and base change -/

/-! ## Coherence isomorphisms -/

end AlgebraicGeometry.SFT
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Deep_ProjectiveLine_Gm
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Affine line and Gm

`A1 R` and `Gm R` are `SchFT R`, built as spectra of polynomials and
Laurent polynomials respectively. We provide their universal properties
and base change in terms of the coordinate global section `coord`,
a unit in the case of `Gm`.

Main APIs:
* `lift`, `hom_ext` for morphisms of schemes into A¹ or Gm
* `ofCoord`, `sft_ext` for SchFT morphisms
* `cart` for the base-change cartesian arrow
* `ptEquiv` for points over a base point
* `sectionOf` for sections

In some simp lemmas we annotate `no_index X.X` so key matching is robust
with respect to projection reduction by simp.
-/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable {A B : Type u} [CommRing A] [CommRing B]
variable {Y : Scheme.{u}} {X : SchFT R}

open LaurentPolynomial

/-! ### Global units on affine schemes -/

/-! ### Points -/

variable {s t : (Sp R).pt A}

/-- Sections of separated schemes are closed immersions. -/
instance SFT.Hom.isClosedImmersion_from_base {Z : Scheme.{u}} {W : SFT Z}
    (f : SFT.base Z ⟶ W) : IsClosedImmersion f.hom := by
  have : IsClosedImmersion (f.hom ≫ W.π) := by
    rw [f.over]
    exact inferInstanceAs (IsClosedImmersion (𝟙 Z))
  exact IsClosedImmersion.of_comp f.hom W.π

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.instIsOpenImmersionOfAffine _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

instance instIsProperFromSchemePSpace : IsProper (terminal.from (PSpace ι)) := by
  rw [PSpace.eq_proj]
  suffices ∀ (f : Proj (MvPolynomial.homogeneousSubmodule ι ℤ) ⟶ Spec (.of ℤ)),
      IsProper f → IsProper (terminal.from _) from this _ (proper_aux ι ℤ)
  intro f hf
  rw [Subsingleton.elim (terminal.from _) (f ≫
    (specZIsTerminal.uniqueUpToIso terminalIsTerminal).hom)]
  infer_instance

instance instIsProperFstScheme_solutions : IsProper (prod.fst : S ⨯ PSpace ι ⟶ S) :=
  MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasBinaryProduct' _ _).flip (by infer_instance)
end

/-- Projectivity in the strong sense, with a global projective embedding
in a *trivial* projective space of finite dimension (over the target).
This is the usual notion for affine target. -/
class IsProjective (f : X ⟶ S) : Prop where
  embedding :
    ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ PSpace ι), IsClosedImmersion (prod.lift f g)

/-- Quasi-projectivity in the strong sense, using a trivial projective space
as in `IsProjective`. Includes a quasi-compactness condition. -/
class IsQuasiProjective (f : X ⟶ S) : Prop where
  embedding :
    ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ PSpace ι), IsImmersion (prod.lift f g)
  quasiCompact : QuasiCompact f

variable (f : X ⟶ S)

theorem IsProjective.isProper [IsProjective f] : IsProper f := by
  obtain ⟨ι, _, g, hg⟩ := IsProjective.embedding (f := f)
  rw [← prod.lift_fst f g]
  infer_instance

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Chart
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Canonical affine charts on projective space

* `PSpace.chart`: standard affine open
* `PSpace.ratio i j`: the section `xⱼ/xᵢ` on the i-th standard open
* the sections generate freely as a ℤ-algebra (omitting j = i)
* cocycle identities
* `PSpace.exists_hom_chart`, `PSpace.hom_ext_chart`: universal property of the chart
* `PSpace.relChart`, `PSpace.relRatio`: charts and ratios on the relative
  projective space `S × PSpace ι`.
* `PSpace.relChartIso`: identification with affine space
-/

section

open CategoryTheory
noncomputable section

namespace AlgebraicGeometry.PSpace

attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial HomogeneousLocalization

variable {ι : Type}
local notation "𝒜" => homogeneousSubmodule ι ℤ

attribute [local instance] AlgebraicGeometry.PSpace.instIsPrimeMvPolynomialIntToIdealNatSubmoduleAsHomogeneousIdeal
variable (i j : ι)

theorem iSup_chart : ⨆ i : ι, chart i = ⊤ := atlas.cover

theorem exists_mem_chart (x : PSpace ι) : ∃ i, x ∈ chart i :=
  TopologicalSpace.Opens.mem_iSup.mp (by rw [iSup_chart]; exact trivial)

theorem isUnit_germ_ratio (x : PSpace ι) (hi : x ∈ chart i) :
    IsUnit ((PSpace ι).presheaf.germ _ x hi (ratio i j)) ↔ x ∈ chart j :=
  atlas.unit i j x hi

theorem germ_ratio_mul (k : ι) (x : PSpace ι) (hi : x ∈ chart i) (hj : x ∈ chart j) :
    (PSpace ι).presheaf.germ _ x hi (ratio i j) *
      (PSpace ι).presheaf.germ _ x hj (ratio j k)
    = (PSpace ι).presheaf.germ _ x hi (ratio i k) :=
  atlas.cocycle i j k x hi hj

end AlgebraicGeometry.PSpace

namespace AlgebraicGeometry.PSpace

open MvPolynomial Limits

variable {T S : Scheme.{0}} {ι : Type} (i : ι)

section Relative
variable (S)

variable {S}

variable (S)

local notation "U" => relChart S i

theorem preimage_ofAffine : ofAffine S i ⁻¹ᵁ U = ⊤ :=
  top_le_iff.mp fun x _ ↦ ((relChartIso S i).inv x).2

end Relative

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Deep_ProjectiveLine_Line
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Projective line and coordinates

`ProjectiveLine S` is the relative projective line, an abbreviation for
`S ⨯ PSpace (Fin 2)`. This file provides an API including
* `π`, projection, and `map`, base change
* `chart S i`, the open of nonvanishing i-th coordinate (i = 0, 1)
* `ofAffine S i`, open immersion of affine line onto the i-th chart
* `ofPoly R i`, similarly with Spec polynomial ring as source
* `mk`, `Lands.coord`: morphisms landing in a chart ↔ global sections
* `zero`, `infty`, closed immersions complementary to chart one, zero resp.

Signs/order: chart 0 contains zero, coordinate x₁/x₀.
-/

section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace ProjectiveLine

variable {S T X Y : Scheme.{0}}

instance instIsProperπ : IsProper (π S) := by unfold π; infer_instance

instance instIsProjectiveπ : IsProjective (π S) := by
  refine ⟨Fin 2, inferInstance, prod.snd, ?_⟩
  rw [π, prod.lift_fst_snd]
  infer_instance

/-! ## Charts -/

/-- The open of nonvanishing i-th coordinate. -/
def chart (S : Scheme.{0}) (i : Fin 2) : (ProjectiveLine S).Opens :=
  PSpace.relChart S i

/-- That a morphism lands in the i-th chart. -/
def Lands (f : X ⟶ ProjectiveLine S) (i : Fin 2) : Prop :=
  ⊤ ≤ f ⁻¹ᵁ chart S i

variable {i j : Fin 2}

lemma Lands.mem {f : X ⟶ ProjectiveLine S} (h : Lands f i) (x : X) :
    f x ∈ chart S i :=
  h (show x ∈ (⊤ : X.Opens) from trivial)

lemma Lands.comp {f : X ⟶ ProjectiveLine S} (h : Lands f i) (g : Y ⟶ X) :
    Lands (g ≫ f) i :=
  fun x _ => h.mem (g x)

/-! ## Coordinates -/

/-- Coordinate section (ratio) on a chart. -/
def ratio (S : Scheme.{0}) (i : Fin 2) : Γ(ProjectiveLine S, chart S i) :=
  PSpace.relRatio S i i.rev

/-- The coordinate of a morphism landing in a chart. -/
def Lands.coord {f : X ⟶ ProjectiveLine S} (h : Lands f i) : Γ(X, ⊤) :=
  f.appLE _ _ h (ratio S i)

/-! ## The affine line as a chart -/

lemma lands_PSpace (S : Scheme.{0}) (i : Fin 2) :
    Lands (S := S) (PSpace.ofAffine S i) i :=
  (PSpace.preimage_ofAffine S i).ge

lemma lands_ofAffine (S : Scheme.{0}) (i : Fin 2) :
    Lands (ofAffine S i) i :=
  (lands_PSpace S i).comp _

/-! ## Constructor -/

lemma lands_mk (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    Lands (mk i f x) i :=
  (lands_ofAffine ..).comp _

instance instIsClosedImmersionMk (i : Fin 2) (f : X ⟶ S) [IsClosedImmersion f] (x : Γ(X, ⊤)) :
    IsClosedImmersion (mk i f x) := by
  have : IsClosedImmersion (mk i f x ≫ π S) := by rw [mk_π]; infer_instance
  exact IsClosedImmersion.of_comp _ (π S)

/-! ## Points -/

/-! ## Zero and infinity -/

end ProjectiveLine

/-! ## Spec of a polynomial ring -/

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_An_Basic
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.pt_lift _root_.AlgebraicGeometry.Scheme.pt.support_pt _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The topology on complex points

We put on `X.pt ℂ` (for every scheme `X`, considered absolutely) the final topology from
all affine test schemes mapping to X. For an affine test `Sp R` we use the usual topology
of pointwise convergence. Thus functoriality doesn't require any finiteness hypotheses.

In particular we have the relative complex point space `π.An s`, the fiber over
`s : S.pt ℂ` in case of a scheme `π : X ⟶ S`, with its subspace topology.
-/

section

noncomputable section

open CategoryTheory Topology

namespace AlgebraicGeometry

variable {X Y Z S S' : Scheme.{0}}

namespace Scheme.pt

/-- Auxiliary: pointwise convergence for affine scheme points. -/
abbrev affineComplexTopology (R : Type) [CommRing R] : TopologicalSpace ((Sp R).pt ℂ) :=
  .induced (fun x => (x.toRingHom : R → ℂ)) inferInstance

/-- The analytic topology on complex points. -/
instance complexTopology : TopologicalSpace (X.pt ℂ) :=
  ⨆ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X),
    .coinduced g.pt (affineComplexTopology R)

theorem isOpen_aux_iff {t : Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      IsOpen[affineComplexTopology R] (g.pt ⁻¹' t) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem complexTopology_affine (R : Type) [CommRing R] :
    (complexTopology (X := Sp R)) = affineComplexTopology R := by
  ext t
  rw [isOpen_aux_iff]
  constructor
  · intro h
    have hid : (Scheme.Hom.pt (𝟙 (Sp R)) : (Sp R).pt ℂ → _) = id := funext pt_id
    simpa only [hid, Set.preimage_id] using h R (𝟙 _)
  · intro ht A inst g
    let := affineComplexTopology A
    let := affineComplexTopology R
    suffices Continuous[affineComplexTopology A, affineComplexTopology R] g.pt from
      ht.preimage this
    rw [affineComplexTopology, affineComplexTopology, continuous_induced_rng]
    rw [← Sp.map_pre g]
    simp only [Function.comp_def, Sp.map_pt, Sp.toRingHom_pt, continuous_pi_iff]
    intro r
    exact (continuous_apply (Sp.pre g r)).comp continuous_induced_dom

theorem isOpen_complex_iff {t : Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X), IsOpen (g.pt ⁻¹' t) := by
  rw [isOpen_aux_iff]
  apply forall_congr' fun R => forall_congr' fun _ => forall_congr' fun g => ?_
  rw [← complexTopology_affine]

end Scheme.pt

@[fun_prop]
theorem Scheme.Hom.continuous_pt (f : X ⟶ Y) : Continuous (f.pt : X.pt ℂ → _) := by
  refine continuous_def.2 fun t ht => Scheme.pt.isOpen_complex_iff.mpr fun R _ g => ?_
  have h : f.pt ∘ g.pt = ((g ≫ f).pt : (Sp R).pt ℂ → _) :=
    funext fun x => (pt.pt_comp g f x).symm
  rw [← Set.preimage_comp, h]
  exact Scheme.pt.isOpen_complex_iff.mp ht R (g ≫ f)

namespace Sp

variable (R : Type) [CommRing R]

theorem isEmbedding_toRingHom : IsEmbedding
    (fun x : (Sp R).pt ℂ => (x.toRingHom : R → ℂ)) := by
  refine ⟨⟨Scheme.pt.complexTopology_affine R⟩, fun x y h => ?_⟩
  exact Sp.ptEquiv.injective (DFunLike.coe_injective h)

theorem continuous_toRingHom_apply (r : R) :
    Continuous (fun x : (Sp R).pt ℂ => x.toRingHom r) :=
  (continuous_apply _).comp (isEmbedding_toRingHom R).continuous

variable {R}

theorem continuous_point_iff {T : Type*} [TopologicalSpace T] {x : T → (Sp R).pt ℂ} :
    Continuous x ↔ ∀ r : R, Continuous (fun t => (x t).toRingHom r) :=
  (isEmbedding_toRingHom R).continuous_iff.trans continuous_pi_iff

theorem continuous_pt_iff {T : Type*} [TopologicalSpace T] {x : T → R →+* ℂ} :
    Continuous (fun t => pt (x t)) ↔ ∀ r : R, Continuous (fun t => x t r) := by
  rw [continuous_point_iff]
  simp only [toRingHom_pt]

@[fun_prop]
theorem continuous_pt {T : Type*} [TopologicalSpace T] {x : T → R →+* ℂ}
    (h : ∀ r : R, Continuous (fun t => x t r)) : Continuous (fun t => pt (x t)) :=
  continuous_pt_iff.mpr h

end Sp

namespace Scheme.Hom

/-- The analytic space of complex points above `s`. -/
abbrev An (π : X ⟶ S) (s : S.pt ℂ) : Type := {x : X.pt ℂ // π.pt x = s}

variable (f : X ⟶ Y) {π : X ⟶ S} {s : S.pt ℂ}

/-- Induced map on analytifications; `an` and `anSq` are common specializations. -/
def anOf {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') : π.An s → π'.An s' :=
  fun x => ⟨f.pt x.1, h x⟩

section Square

variable {π' : Y ⟶ S'} {s' : S'.pt ℂ}
  (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s')

@[simp]
theorem anOf_val (x : π.An s) : (f.anOf h x).1 = f.pt x.1 := rfl

@[fun_prop]
theorem continuous_anOf : Continuous (f.anOf h) :=
  (f.continuous_pt.comp continuous_subtype_val).subtype_mk _

variable (k : S ⟶ S') (w : f ≫ π' = π ≫ k) (hs : k.pt s = s')

/-- Map on analytifications induced by a commutative square. -/
def anSq (w : f ≫ π' = π ≫ k) (hs : k.pt s = s') : π.An s → π'.An s' :=
  f.anOf (fun x => by rw [← pt.pt_comp, w, pt.pt_comp, x.2, hs])

@[simp]
theorem anSq_val (x : π.An s) : (f.anSq k w hs x).1 = f.pt x.1 := rfl

@[fun_prop]
theorem continuous_anSq : Continuous (f.anSq k w hs) :=
  f.continuous_anOf _

end Square

section Triangle

variable {π' : Y ⟶ S} (w : f ≫ π' = π)

/-- Map on analytifications for an S-morphism. -/
def an (w : f ≫ π' = π) : π.An s → π'.An s :=
  f.anOf (fun x => by rw [← pt.pt_comp, w, x.2])

@[simp]
theorem an_val (x : π.An s) : (f.an w x).1 = f.pt x.1 := rfl

@[fun_prop]
theorem continuous_an : Continuous (f.an (s := s) w) :=
  f.continuous_anOf _

end Triangle

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Analytic_SCV
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

omit [NormedSpace ℂ E] in
lemma extBdy_eq (g : C(Bdy r, E)) {z : ℂ} (hz : z ∈ sphere 0 r) :
    extBdy g z = g ⟨z, hz⟩ := dite_eq_left hz

omit [NormedSpace ℂ E] in
lemma circleInt_extBdy (hr : 0 ≤ r) (g : C(Bdy r, E)) :
    CircleIntegrable (extBdy g) 0 r := by
  apply ContinuousOn.circleIntegrable hr
  rw [continuousOn_iff_continuous_domRestrict]
  exact g.continuous.congr fun z ↦ (extBdy_eq g z.property).symm

open circleIntegral in
def bdyCLM (hr : 0 ≤ r) : C(Bdy r, E) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ circleIntegral (extBdy g) 0 r
      map_add' := by
        intro g h
        rw [← integral_add (circleInt_extBdy hr g) (circleInt_extBdy hr h)]
        exact integral_congr hr fun z hz ↦ by simp only [extBdy_eq _ hz]; rfl
      map_smul' := by
        intro c g
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr hr fun z hz ↦ by simp only [extBdy_eq _ hz]; rfl }
    (2 * Real.pi * r)
    (fun g ↦ norm_integral_le_of_norm_le_const hr (fun z hz ↦ by
      rw [extBdy_eq _ hz]
      apply g.norm_coe_le_norm))

def reconstruct (hr : 0 ≤ r) (w : ℂ) (g : C(Bdy r, E)) : E :=
  (2 * Real.pi * Complex.I)⁻¹ • bdyCLM hr (Ring.inverse (denom r w) • g)

lemma analytic_reconstruct (hr : 0 ≤ r) {y : Y}
    {w : Y → ℂ} {g : Y → C(Bdy r, E)}
    (hw : w y ∈ ball 0 r) (hwa : AnalyticAt ℂ w y) (hg : AnalyticAt ℂ g y) :
    AnalyticAt ℂ (fun t ↦ reconstruct hr (w t) (g t)) y := by
  have : IsScalarTower ℂ C(Bdy r, ℂ) C(Bdy r, E) :=
    ⟨fun c a b ↦ ContinuousMap.ext fun z ↦ smul_assoc c (a z) (b z)⟩
  have : IsBoundedSMul C(Bdy r, ℂ) C(Bdy r, E) :=
    IsBoundedSMul.of_norm_smul_le fun a b ↦
      ((a • b).norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun z ↦
        (norm_smul_le (a z) (b z)).trans (mul_le_mul
          (a.norm_coe_le_norm z) (b.norm_coe_le_norm z) (norm_nonneg _) (norm_nonneg _))
  have hd : AnalyticAt ℂ (fun t ↦ denom r (w t)) y :=
    analyticAt_const.sub (hwa.smul analyticAt_const)
  have hi : AnalyticAt ℂ Ring.inverse (denom r (w y)) :=
    analyticAt_inverse (denom_isUnit hw).unit
  unfold reconstruct
  exact analyticAt_const.smul <|
    ((bdyCLM (E := E) hr).analyticAt _).comp ((hi.comp_of_eq hd rfl).smul hg)

variable [CompleteSpace E] [CompleteSpace F]

lemma map_reconstruct (hr : 0 ≤ r) {w : ℂ} (hw : w ∈ ball 0 r)
    (L : E →L[ℂ] F) {g : C(Bdy r, E)} {f : ℂ → F}
    (he : ∀ z : Bdy r, L (g z) = f z.val)
    (hd : DifferentiableOn ℂ f (closedBall 0 r)) :
    L (reconstruct hr w g) = f w := by
  have h : L (bdyCLM hr (Ring.inverse (denom r w) • g)) =
      circleIntegral (fun z ↦ (z - w)⁻¹ • f z) 0 r := by
    refine (map_circleIntegral_aux L (circleInt_extBdy hr _)).trans ?_
    refine circleIntegral.integral_congr hr fun z hz ↦ ?_
    rw [extBdy_eq _ hz]
    change L (Ring.inverse (denom r w) ⟨z, hz⟩ • g ⟨z, hz⟩) = _
    rw [map_smul, inverse_denom_apply hw, he]
  rw [reconstruct, map_smul, h, hd.circleIntegral_sub_inv_smul hw,
    inv_smul_smul₀ Complex.two_pi_I_ne_zero]

end Boundary

variable [CompleteSpace E] [CompleteSpace F]

/-- With continuity and separate holomorphy (tested by a separating family `P`) in
finitely many directions, restriction to their span is analytic. -/
lemma analytic_shift {ι κ : Type*}
    {v : ι → X} {s : Finset ι} {x : X} {y : Y} {w : ι → Y → ℂ}
    (hw : ∀ i, AnalyticAt ℂ (w i) y) (hwy : ∀ i, w i y = 0)
    {f : X → E} {U : Set X} (hU : U ∈ 𝓝 x) (hf : ContinuousOn f U)
    (P : κ → E →L[ℂ] F) (sep : ∀ a b, (∀ k, P k a = P k b) → a = b)
    (hd : ∀ q ∈ U, ∀ i ∈ s, ∀ k, LineDifferentiableAt ℂ (P k ∘ f) q (v i)) :
    AnalyticAt ℂ (fun t ↦ f (x + ∑ i ∈ s, w i t • v i)) y := by
  classical
  induction s using Finset.induction_on generalizing E U κ with
  | empty =>
    simp only [Finset.sum_empty]
    exact analyticAt_const
  | @insert i s his ih =>
    -- Isolate the coordinate i.
    obtain ⟨V, hV, hx, r, hr, hbox⟩ := exists_box hU (v i)
    obtain ⟨g, hg, he⟩ := exists_boundary hf hbox
    let Q (p : κ × Bdy r) := (P p.1).comp (ContinuousMap.evalCLM ℂ p.2)
    let u (t : Y) := x + ∑ j ∈ s, w j t • v j
    have hgu : AnalyticAt ℂ (fun t ↦ g (u t)) y := by
      -- Induction with boundary probes.
      refine ih (hV.mem_nhds hx) hg Q ?_ ?_
      · exact fun a b h ↦ ContinuousMap.ext fun z ↦ sep _ _ fun k ↦ h (k,z)
      · rintro q hq j hj ⟨k,z⟩
        have h := hd _ (hbox q hq _ (sphere_subset_closedBall z.property)) j
          (Finset.mem_insert_of_mem hj) k
        refine (line_translate h).congr_of_eventuallyEq ?_
        filter_upwards [hV.mem_nhds hq] with t ht
        exact congrArg (P k) (he _ ht z)
    -- Evaluate via Cauchy.
    have hiy : w i y ∈ ball 0 r := hwy i ▸ mem_ball_self hr
    have hu : ContinuousAt u y := by
      have hwc := fun i ↦ (hw i).continuousAt
      unfold u
      fun_prop
    have huy : u y ∈ V := by simpa [u, hwy] using hx
    refine (analytic_reconstruct hr.le hiy (hw i) hgu).congr ?_
    filter_upwards [hu (hV.mem_nhds huy), (hw i).continuousAt (isOpen_ball.mem_nhds hiy)]
      with t hut ht
    rw [Finset.sum_insert his, add_comm (w i t • v i), ← add_assoc]
    refine sep _ _ fun k ↦ map_reconstruct hr.le ht (P k)
      (f := fun z ↦ P k (f (u t + z • v i))) (fun z ↦ congrArg (P k) (he _ hut z)) ?_
    intro z hz
    exact ((line_shift _ _ _).mpr
      (hd _ (hbox _ hut z hz) _ (Finset.mem_insert_self ..) k)).differentiableWithinAt

section

variable [FiniteDimensional ℂ X] {f : X → E} {x : X} {ι κ : Type*}

/-- A continuous function on a neighborhood, which is separately holomorphic along
each coordinate there after testing by a separating family, is analytic at the point. -/
theorem analyticAt_of_probe_basis [Finite ι] (b : Module.Basis ι ℂ X)
    (P : κ → E →L[ℂ] F) (sep : ∀ a c, (∀ k, P k a = P k c) → a = c)
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
      ∀ i k, LineDifferentiableAt ℂ (P k ∘ f) y (b i)) :
    AnalyticAt ℂ f x := by
  let := Fintype.ofFinite ι
  obtain ⟨U, hU, h⟩ := eventually_iff_exists_mem.mp h
  let w (i : ι) (t : X) := b.coord i (t - x)
  have hw (i : ι) : AnalyticAt ℂ (w i) x :=
    ((b.coord i).toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  refine (analytic_shift (s := Finset.univ) (v := b) hw (by simp [w]) hU
    (fun y hy ↦ (h y hy).1.continuousWithinAt) P sep (fun y hy i _ ↦ (h y hy).2 i)).congr ?_
  exact Eventually.of_forall fun t ↦ by
    simp only [w, Module.Basis.coord_apply, b.sum_repr, add_sub_cancel]

theorem analyticAt_of_basis [Finite ι] (b : Module.Basis ι ℂ X)
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ i, LineDifferentiableAt ℂ f y (b i)) :
    AnalyticAt ℂ f x :=
  analyticAt_of_probe_basis b (fun _ : Unit ↦ .id ℂ E)
    (fun _ _ he ↦ he ()) (h.mono fun _ hy ↦ ⟨hy.1, fun i _ ↦ hy.2 i⟩)

theorem analyticAt_of_lines
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ∀ v, LineDifferentiableAt ℂ f y v) :
    AnalyticAt ℂ f x :=
  analyticAt_of_basis (Module.finBasis ℂ X) (h.mono fun _ hy ↦ ⟨hy.1, fun _ ↦ hy.2 _⟩)

theorem analyticAt_iff :
    AnalyticAt ℂ f x ↔ ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y :=
  ⟨fun h ↦ h.eventually_analyticAt.mono (fun _ ↦ AnalyticAt.differentiableAt),
   fun h ↦ analyticAt_of_lines (h.mono fun _ hy ↦
     ⟨hy.continuousAt, fun _ ↦ hy.lineDifferentiableAt⟩)⟩

end

end OAI.NumberTheory.Transcendence.Analytic
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Analytic_Conjugate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

namespace ModelAntiAt

variable {f : E → F} {g : F → G} {x : E}

theorem comp [FiniteDimensional ℂ E] [CompleteSpace G]
    (hg : ModelAntiAt g (f x)) (hf : ModelAntiAt f x) :
    AnalyticAt ℂ (g ∘ f) x := by
  rw [analyticAt_iff]
  filter_upwards [hf, hf.continuousAt.tendsto.eventually hg] with y hf hg
  rw [Wirtinger.differentiableAt_iff (hg.1.comp y hf.1), minus_eq_zero, fderiv_comp y hg.1 hf.1]
  exact hg.2.comp_minus hf.2

end ModelAntiAt

end

variable {k : Reg} {m n : ℕ}

theorem ModelRegAt.conjugating {f : Cn m → Cn n} {x} (h : ModelRegAt k f x) :
    ModelRegAt k (star ∘ f ∘ star) (star x) := by
  replace h : ModelRegAt k f (star (star x)) := by simpa
  cases k with
  | smooth =>
    have hs {p : ℕ} {y : Cn p} : SmoothNear star y :=
      .of_contDiff (starL' ℝ).contDiff
    exact hs.comp (SmoothNear.comp h hs)
  | hol =>
    exact modelAntiAt_star.comp (modelAntiAt_star.analytic_comp h)

/-! ## Conjugate plots -/

namespace Conjugate

variable {X : Type*}

variable [TopologicalSpace X]

variable [Plots X]

@[no_expose] instance instPlots : Plots (Conjugate X) where
  PlotAt k _ f t := PlotAt k (down ∘ f ∘ star) (star t)
  congr := by
    intro k n f g t h he
    have he' : f =ᶠ[𝓝 (star (star t))] g := by simpa
    exact h.congr ((he'.comp_tendsto (continuous_star.tendsto _)).fun_comp _)
  eventually h := (continuous_star.tendsto _).eventually h.eventually
  continuousAt h := by
    simpa [Function.comp_def] using continuous_up.continuousAt.comp
      (h.continuousAt.comp continuous_star.continuousAt)
  const := Plots.const
  mono h le := h.mono le
  precomp := by
    intro k m n f g t h hg
    have ht : (star ∘ g ∘ star) (star t) = star (g t) := by simp
    rw [← ht] at h
    simpa [Function.comp_def] using h.precomp hg.conjugating

theorem plotAt_iff {f : Cn n → Conjugate X} {t} :
    PlotAt k f t ↔ PlotAt k (down ∘ f ∘ star) (star t) := Iff.rfl

theorem plotAt_up_star {f : Cn n → X} {t} :
    PlotAt k (up ∘ f ∘ star) (star t) ↔ PlotAt k f t := by
  rw [plotAt_iff]; simp [Function.comp_def]

end Conjugate

variable {X : Type*} [TopologicalSpace X] [Plots X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y]
  {Z : Type*} [TopologicalSpace Z] [Plots Z]

variable {f f' : X → Y} {g : Y → Z} {x : X}

open Conjugate

theorem antiAt_up : AntiAt up x :=
  .of_forall fun _ => ⟨continuous_up.continuousAt, fun _ _ _ _ _ hp => plotAt_up_star.mpr hp⟩

theorem antiAt_down {z : Conjugate X} : AntiAt down z :=
  .of_forall fun _ => ⟨continuous_down.continuousAt, fun _ _ _ _ _ hp => plotAt_iff.mp hp⟩

theorem antiAt_iff_up : AntiAt f x ↔ HolAt (up ∘ f) x :=
  ⟨antiAt_up.comp, fun h => antiAt_down.comp_hol h⟩

theorem antiAt_iff_down : AntiAt f x ↔ HolAt (f ∘ down) (up x) :=
  ⟨fun h => h.comp antiAt_down, fun h => h.comp_anti antiAt_up⟩

theorem holAt_iff_down : HolAt f x ↔ AntiAt (f ∘ down) (up x) :=
  ⟨fun h => h.comp_anti antiAt_down, fun h => h.comp antiAt_up⟩

theorem AntiAt.congr (h : AntiAt f x) (he : f =ᶠ[𝓝 x] f') : AntiAt f' x :=
  antiAt_iff_up.mpr ((antiAt_iff_up.mp h).congr (he.fun_comp up))

theorem regAt_conjugate_iff : RegAt k (up ∘ f ∘ down) (up x) ↔ RegAt k f x := by
  cases k with
  | hol => rw [← antiAt_iff_up, ← holAt_iff_down]
  | smooth =>
    exact ⟨fun h => antiAt_down.smoothAt.comp (h.comp antiAt_up.smoothAt),
      fun h => antiAt_up.smoothAt.comp (h.comp antiAt_down.smoothAt)⟩

variable {s t : Set X} {u : Set Y}

theorem antiAt_cn {p : Cn n → X} {t} :
    AntiAt p t ↔ HolAt (p ∘ star) (star t) := by
  rw [antiAt_iff_up, regAt_cn, regAt_cn, Conjugate.plotAt_iff]
  rfl

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]

variable [Plots F] [IsHolModel F] [CompleteSpace F]

theorem anti_cn_iff {p : Cn n → F} {t} : AntiAt p t ↔ ModelAntiAt p t := by
  rw [antiAt_cn, regAt_cn, plotAt_hol]
  constructor
  · intro h
    exact (modelAntiAt_star.analytic_comp h).congr (.of_forall fun _ => by simp)
  · intro h
    exact (show ModelAntiAt p (star (star t)) by simpa).comp modelAntiAt_star

variable [Plots E] [IsHolModel E] [FiniteDimensional ℂ E]

theorem antiAt_iff_model {f : E → F} {x} : AntiAt f x ↔ ModelAntiAt f x := by
  let := FiniteDimensional.complete ℂ E
  let e : E ≃L[ℂ] Cn (Module.finrank ℂ E) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  constructor
  · intro h
    replace h : AntiAt f (e.symm (e x)) := by simpa
    exact ((anti_cn_iff.mp (h.comp_hol (regAt_cle e.symm))).comp_analytic (e.analyticAt x)).congr
      (.of_forall fun _ => by simp)
  · intro h
    replace h : ModelAntiAt f (e.symm (e x)) := by simpa
    exact ((anti_cn_iff.mpr (h.comp_analytic (e.symm.analyticAt _))).comp_hol (regAt_cle e)).congr
      (.of_forall fun _ => by simp)

theorem antiAt_star [StarAddMonoid E] [StarModule ℝ E] [StarModule ℂ E] [ContinuousStar E]
    {x : E} : AntiAt star x :=
  letI := FiniteDimensional.complete ℂ E
  antiAt_iff_model.mpr modelAntiAt_star

end

open scoped ComplexConjugate

theorem antiAt_conj {z : ℂ} : AntiAt conj z := antiAt_star

theorem AntiAt.conj {f : X → ℂ} (h : AntiAt f x) :
    HolAt (fun x => conj (f x)) x := antiAt_conj.comp h

namespace RegChart
variable (e : RegChart k X Y)

@[expose] def conjugate : RegChart k (Conjugate X) (Conjugate Y) where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph
  regOn := fun z h => (regAt_conjugate_iff (f := e) (x := down z)).mpr (e.regOn h)
  regOn_symm := fun z h => (regAt_conjugate_iff (f := e.symm) (x := down z)).mpr (e.regOn_symm h)

@[simp] theorem coe_conjugate : ⇑e.conjugate = up ∘ e ∘ down := rfl
@[simp] theorem conjugate_symm : e.conjugate.symm = e.symm.conjugate := rfl
@[simp] theorem conjugate_source : e.conjugate.source = down ⁻¹' e.source := rfl
@[simp] theorem conjugate_target : e.conjugate.target = down ⁻¹' e.target := rfl

end RegChart

namespace Conjugate

@[expose] def double (X : Type*) [TopologicalSpace X] [Plots X] :
    Chart X (Conjugate (Conjugate X)) :=
  RegChart.ofHomeomorph (homeomorph.trans homeomorph)
    (fun x => (antiAt_up.comp (antiAt_up (x := x)) :))
    (fun z => (antiAt_down.comp (antiAt_down (z := z)) :))

@[expose] def cnChart (n : ℕ) : Chart (Conjugate (Cn n)) (Cn n) :=
  RegChart.ofHomeomorph (homeomorph.symm.trans (starL' ℝ).toHomeomorph)
    (fun _ => antiAt_star.comp antiAt_down)
    (fun x => (antiAt_up.comp (antiAt_star (x := x)) :))

end Conjugate

namespace PlotCat

open CategoryTheory

universe u

@[expose, implicit_reducible] def conjugation (k : Reg) : PlotCat.{u} k ⥤ PlotCat k where
  obj A := of k (Conjugate A)
  map f := ofHom (up ∘ f ∘ down)
    (fun z => regAt_conjugate_iff.mpr (f.regAt (down z)))
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem conjugation_map {A B : PlotCat.{u} k} (f : A ⟶ B) :
    ⇑((conjugation k).map f) = up ∘ f ∘ down := rfl

end PlotCat

end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_An_Plots
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Analytic.Conjugate.instPlots _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCategory _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCoeSortType _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instFunLikeHomCarrier_1 _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Analytic.instRegAdd _root_.OAI.NumberTheory.Transcendence.Analytic.instRegInv₀Complex _root_.OAI.NumberTheory.Transcendence.Analytic.instRegMul _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Smooth and holomorphic plots on complex points

The absolute topology on complex points has an enhancement with smooth and
holomorphic plots. Like the topology this is functorial and final for maps
from affine tests `Sp R`. On an affine test one considers all the coordinates
from the ring. It induces plots on each relative complex point space
`π.An s` by the usual subtype instance.

On singular and nonreduced varieties this captures maps **from** manifolds.
Do not expect functions regular on plots to be the correct structure sheaf.
-/

section

noncomputable section

open CategoryTheory Filter Topology OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry

variable {X Y S S' : Scheme.{0}} {k : Reg}

namespace Scheme.pt

instance complexPlots : Plots (X.pt ℂ) where
  PlotAt k _ p t :=
    ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X) (q : _ → (Sp R).pt ℂ),
      p =ᶠ[𝓝 t] g.pt ∘ q ∧
      _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun z => ((q z).toRingHom : R → ℂ)) t
  congr := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ e
    exact ⟨R, i, g, q, e.symm.trans h, hq⟩
  eventually := by
    rintro _ _ _ _ ⟨R, i, g, q, h, hq⟩
    filter_upwards [eventually_eventually_nhds.mpr h, hq.eventually] with _ e a
    exact ⟨R, i, g, q, e, a⟩
  continuousAt := by
    rintro _ _ _ t ⟨R, i, g, q, h, hq⟩
    have hc : ContinuousAt q t :=
      (Sp.isEmbedding_toRingHom R).continuousAt_iff.mpr hq.continuousAt
    exact (g.continuous_pt.continuousAt.comp hc).congr h.symm
  const := by
    intro _ _ _ c
    refine ⟨ℂ, inferInstance, c.hom, fun _ => ⟨𝟙 _⟩, .of_forall fun _ => ?_, regAt_const⟩
    exact Scheme.pt.ext (Category.id_comp _).symm
  mono := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ he
    exact ⟨R, i, g, q, h, hq.mono he⟩
  precomp := by
    rintro _ _ _ _ v _ ⟨R, i, g, q, h, hq⟩ hv
    exact ⟨R, i, g, q ∘ v, hv.continuousAt.tendsto.eventually h,
      hq.comp hv.regAt⟩

end Scheme.pt

namespace Scheme.Hom

@[fun_prop]
theorem regAt_pt (f : X ⟶ Y) (x : X.pt ℂ) : _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt k f.pt x := by
  refine Eventually.of_forall fun _ => ⟨f.continuous_pt.continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨R, i, g, q, h, hq⟩
  refine ⟨R, i, g ≫ f, q, ?_, hq⟩
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply, Function.comp_apply, pt.pt_comp]

variable (f : X ⟶ Y) {π : X ⟶ S} {s : S.pt ℂ}

@[fun_prop]
theorem regAt_anOf {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') (x : π.An s) :
    _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.anOf h) x :=
  regAt_subtype.mpr ((f.regAt_pt _).comp regAt_subtype_val)

@[fun_prop]
theorem regAt_anSq {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (g : S ⟶ S') (w : f ≫ π' = π ≫ g) (hs : g.pt s = s') (x : π.An s) :
    _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.anSq g w hs) x := f.regAt_anOf _ x

@[fun_prop]
theorem regAt_an {π' : Y ⟶ S} (w : f ≫ π' = π) (x : π.An s) :
    _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.an w) x := f.regAt_anOf _ x

end Scheme.Hom

namespace Sp

variable {R : Type} [CommRing R]

theorem regAt_toRingHom_apply (x : (Sp R).pt ℂ) (r : R) :
    RegAt k (fun y => y.toRingHom r) x := by
  refine Eventually.of_forall fun _ => ⟨(continuous_toRingHom_apply R r).continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨A, i, g, q, h, hq⟩
  refine (hq.apply (Sp.pre g r)).plotAt.congr ?_
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply]
  conv_rhs => rw [← Sp.map_pre g, Sp.map_pt, Sp.toRingHom_pt]
  rfl

theorem regAt_toRingHom (x : (Sp R).pt ℂ) :
    RegAt k (fun y => (y.toRingHom : R → ℂ)) x :=
  regAt_pi'.mpr (Eventually.of_forall fun _ _ => regAt_toRingHom_apply _ _)

variable {T : Type*} [TopologicalSpace T] [Plots T] {t : T}

theorem regAt_point_iff {x : T → (Sp R).pt ℂ} :
    RegAt k x t ↔ RegAt k (fun t => ((x t).toRingHom : R → ℂ)) t := by
  refine ⟨fun hx => (regAt_toRingHom _).comp hx, fun h => ?_⟩
  filter_upwards [h.eventually] with a ha
  refine ⟨(isEmbedding_toRingHom R).continuousAt_iff.mpr ha.continuousAt, ?_⟩
  rintro _ hk _ p _ rfl hp
  exact ⟨R, inferInstance, 𝟙 _, x ∘ p,
    .of_forall fun _ => (Scheme.pt.pt_id _).symm,
    (ha.mono hk).comp hp.regAt⟩

theorem regAt_pt_iff {x : T → R →+* ℂ} :
    RegAt k (fun t => Sp.pt (x t)) t ↔ RegAt k (fun t => (x t : R → ℂ)) t := by
  rw [regAt_point_iff]
  simp only [Sp.toRingHom_pt]

end Sp

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_An_Eval
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Analytic.Conjugate.instPlots _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCategory _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCoeSortType _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instFunLikeHomCarrier_1 _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.Hom.coe_toContinuousMap _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.coe_comp _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.coe_id _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.coe_ofHom _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.conjugation_map _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.forgetTop_map _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.ofLE_map _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_conjugate _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.conjugate_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.conjugate_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.conjugate_target
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Characterizing the analytic topology via regular functions

* Support to the underlying scheme is continuous.
* Locally-defined regular functions give holomorphic functions on complex points.
* Convergence iff convergence of supports and convergence on regularly defined raws.
* Criteria for continuity and regularity.
* Maps for open immersions are local charts.
* Compatibility with binary products and fiber products.

All of this is absolute and without finiteness hypotheses.
-/

section
noncomputable section

open CategoryTheory Topology Filter OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}} {R : Type} [CommRing R] {k : Reg}
    {T : Type*} [TopologicalSpace T] [Plots T] {t : T}

namespace Sp

theorem complex_support_mem (x : (Sp R).pt ℂ) (r : R) :
    x.support ∈ PrimeSpectrum.basicOpen r ↔ x.toRingHom r ≠ 0 := by
  rw [← pt_toRingHom x, toRingHom_pt]
  change (¬¬IsUnit (x.toRingHom r)) ↔ _
  simp

theorem continuous_support :
    Continuous (fun x : (Sp R).pt ℂ => x.support) := by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨r,rfl⟩
  have e : ((fun x : (Sp R).pt ℂ => x.support) ⁻¹' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum _)))
      = {x | x.toRingHom r ≠ 0} := Set.ext fun x => complex_support_mem x r
  erw [e]
  exact isOpen_ne_fun (continuous_toRingHom_apply R r) continuous_const

end Sp

@[fun_prop] theorem Scheme.pt.continuous_support :
    Continuous (fun x : X.pt ℂ => x.support) := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_complex_iff.mpr
  intro R _ g
  exact hU.preimage (g.continuous.comp Sp.continuous_support)

namespace Sp

lemma exists_fraction (x : Sp R) (a : (Sp R).Os x) :
    ∃ r s : R, IsUnit (raw s x) ∧ a * raw s x = raw r x := by
  let p : PrimeSpectrum R := x
  let B := (Spec.structureSheaf R).presheaf.stalk p
  have h (r) : raw r x = algebraMap R B r := raw_eq_germ r x
  obtain ⟨⟨r,s⟩,e⟩ := IsLocalization.surj p.asIdeal.primeCompl (show B from a)
  refine ⟨r,s,?_,?_⟩
  · rw [h]
    exact IsLocalization.map_units B s
  · rw [h,h]
    exact e

theorem regAt_eval {x : (Sp R).pt ℂ} {f : (Sp R).Raw}
    (h : (Sp R).RegAt x.support f) :
    RegAt k (fun y => y.eval f) x := by
  obtain ⟨r,s,u,e⟩ := exists_fraction _ (f x.support)
  have hs : x.toRingHom s ≠ 0 := by
    rw [← eval_raw]
    exact (u.map x.evalOs).ne_zero
  have he := (h.mul (regAt_raw s _)).eventuallyEq (regAt_raw r _) e
  apply ((regAt_toRingHom_apply x r).div (regAt_toRingHom_apply x s) hs).congr
  filter_upwards [continuous_support.continuousAt.tendsto.eventually he,
      (continuous_toRingHom_apply R s).continuousAt.eventually_ne hs] with y ey hy
  apply (div_eq_iff hy).mpr
  rw [← eval_raw, ← eval_raw, ← map_mul]
  exact y.eval_congr ey.symm

end Sp

section Final

variable {Z : Type*} [TopologicalSpace Z] {f : X.pt ℂ → Z} {U : Set (X.pt ℂ)}

theorem Scheme.pt.continuousOn_iff (hU : IsOpen U) :
    ContinuousOn f U ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      ContinuousOn (f ∘ g.pt) (g.pt ⁻¹' U) := by
  refine ⟨fun h R _ g => h.comp g.continuous_pt.continuousOn (fun _ => id), fun h => ?_⟩
  rw [continuousOn_open_iff hU]
  intro V hV
  apply isOpen_complex_iff.mpr
  intro R _ g
  exact (h R g).isOpen_inter_preimage (hU.preimage g.continuous_pt) hV

variable [Plots Z]

theorem regOn_pt_iff (hU : IsOpen U) :
    RegOn k f U ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      RegOn k (f ∘ g.pt) (g.pt ⁻¹' U) := by
  refine ⟨fun h _ _ g _ hx => (h hx).comp (g.regAt_pt _), fun h => ?_⟩
  have hc := (Scheme.pt.continuousOn_iff hU).mpr
    (fun R _ g => (h R g).continuousOn)
  intro x hx
  filter_upwards [hU.eventually_mem hx] with y hy
  refine ⟨hc.continuousAt (hU.mem_nhds hy), ?_⟩
  rintro l le _ p s rfl ⟨R, _, g, q, e, hq⟩
  rw [e.eq_of_nhds] at hy
  exact (((h R g hy).mono le).comp (Sp.regAt_point_iff.mpr hq)).plotAt.congr (e.symm.fun_comp f)

end Final

local notation "PA" => OAI.NumberTheory.Transcendence.Analytic.RegAt

@[fun_prop] theorem Scheme.pt.regAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    PA k (fun y => y.eval f) x := by
  obtain ⟨U,hx,hU⟩ := h.exists_regOn
  have ho := U.isOpen.preimage continuous_support
  refine (regOn_pt_iff ho).mpr ?_ hx
  intro R _ g
  simp only [Function.comp_def, eval_pt]
  intro y hy
  exact Sp.regAt_eval ((hU _ hy).map g _)

theorem Scheme.RegAt.holAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    HolAt (fun y => y.eval f) x := pt.regAt_eval h

@[fun_prop] theorem Scheme.pt.continuousAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    ContinuousAt (fun y => y.eval f) x :=
  h.holAt_eval.continuousAt

namespace Scheme.pt

variable {I : Type*} {l : Filter I}

theorem exists_affine (x : X.pt ℂ) :
    ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X) (_ : IsOpenImmersion g)
      (y : (Sp R).pt ℂ), g.pt y = x := by
  let f := X.affineCover.f (X.affineCover.idx x.support)
  have h : x.support ∈ Set.range f := X.affineCover.covers _
  have : IsOpenImmersion f := by unfold f; infer_instance
  have e := x.pt_lift f h
  exact ⟨_, _, f, this, _, e⟩

theorem eventually_range_pt (g : X ⟶ Y) [IsOpenImmersion g] (x : X.pt ℂ)
    {v : I → Y.pt ℂ}
    (h : Tendsto (fun i => (v i).support) l (𝓝 (g.pt x).support)) :
    ∀ᶠ i in l, v i ∈ Set.range g.pt := by
  have := g.isOpenEmbedding.isOpen_range.eventually_mem
    (show (g.pt x).support ∈ Set.range g from ⟨_,rfl⟩)
  exact (h.eventually this).mono fun _ => (mem_range_pt_iff _ _).mpr

theorem pull_eval (g : X ⟶ Y) [SurjectiveOnStalks g]
    {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    ∃ s : Y.Raw, Y.RegAt (g.pt x).support s ∧
      ∀ᶠ z in 𝓝 x.support, g.rawMap s z = f z := by
  obtain ⟨a,e⟩ := g.stalkMap_surjective x.support (f x.support)
  obtain ⟨s,hs,rfl⟩ := Y.exists_regAt a
  exact ⟨s,hs,(hs.map g _).eventuallyEq h e⟩

section Limit

def EvalLimit (u : I → X.pt ℂ) (l : Filter I) (x : X.pt ℂ) : Prop :=
  Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
  ∀ f : X.Raw, X.RegAt x.support f →
    Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f))

variable {u : I → X.pt ℂ} {x : X.pt ℂ}

theorem EvalLimit.of_preimmersion
    (g : X ⟶ Y) [IsPreimmersion g] {v : I → Y.pt ℂ}
    (h : EvalLimit v l (g.pt x)) (e : v =ᶠ[l] g.pt ∘ u) :
    EvalLimit u l x := by
  have hc : Tendsto (fun i => (u i).support) l (𝓝 x.support) :=
    g.isEmbedding.tendsto_nhds_iff.mpr (h.1.congr' (e.fun_comp support))
  refine ⟨hc, fun f hf => ?_⟩
  obtain ⟨s,hs,es⟩ := pull_eval g hf
  have ht := h.2 s hs
  rw [eval_pt, x.eval_congr es.self_of_nhds] at ht
  apply ht.congr'
  filter_upwards [e,hc.eventually es] with i ei hi
  rw [ei, Function.comp_apply, eval_pt]
  exact (u i).eval_congr hi

theorem EvalLimit.tendsto_affine {u : I → (Sp R).pt ℂ} {x : (Sp R).pt ℂ}
    (h : EvalLimit u l x) : Tendsto u l (𝓝 x) := by
  rw [(Sp.isEmbedding_toRingHom R).tendsto_nhds_iff,tendsto_pi_nhds]
  intro r
  simpa only [Sp.eval_raw] using! h.2 _ (Sp.regAt_raw r _)

theorem EvalLimit.tendsto (h : EvalLimit u l x) : Tendsto u l (𝓝 x) := by
  classical
  obtain ⟨R,_,g,_,z,rfl⟩ := exists_affine x
  let v : I → (Sp R).pt ℂ := fun i =>
    if h : u i ∈ Set.range g.pt then h.choose else z
  have e : g.pt ∘ v =ᶠ[l] u := by
    filter_upwards [eventually_range_pt g z h.1] with i hi
    simp only [Function.comp_apply,v,OAI.dite_eq_left hi]
    exact hi.choose_spec
  have hv := (EvalLimit.of_preimmersion g h e.symm).tendsto_affine
  exact (g.continuous_pt.continuousAt.tendsto.comp hv).congr' e

theorem tendsto_iff : Tendsto u l (𝓝 x) ↔
    Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
    ∀ f : X.Raw, X.RegAt x.support f →
      Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f)) :=
  ⟨fun h => ⟨continuous_support.continuousAt.tendsto.comp h,
    fun _ hf => (continuousAt_eval hf).tendsto.comp h⟩,
   EvalLimit.tendsto⟩

end Limit

section Regular

def EvalReg (k : Reg) (u : T → X.pt ℂ) (t : T) : Prop :=
  ∀ᶠ z in 𝓝 t, ContinuousAt (fun w => (u w).support) z ∧
    ∀ f : X.Raw, X.RegAt (u z).support f → PA k (fun w => (u w).eval f) z

variable {u : T → X.pt ℂ}

theorem EvalReg.of_preimmersion (g : X ⟶ Y) [IsPreimmersion g]
    {v : T → Y.pt ℂ} (h : EvalReg k v t) (e : v =ᶠ[𝓝 t] g.pt ∘ u) :
    EvalReg k u t := by
  unfold EvalReg
  filter_upwards [h,e.eventuallyEq_nhds] with z hz ez
  have hc : ContinuousAt (fun w => (u w).support) z :=
    g.isEmbedding.continuousAt_iff.mpr (hz.1.congr (ez.fun_comp support))
  refine ⟨hc, fun f hf => ?_⟩
  obtain ⟨s,hs,es⟩ := pull_eval g hf
  apply (hz.2 s (by rw [ez.eq_of_nhds]; exact hs)).congr
  filter_upwards [ez,hc.tendsto.eventually es] with w ew hw
  rw [ew, Function.comp_apply, eval_pt]
  exact (u w).eval_congr hw

theorem EvalReg.affine {u : T → (Sp R).pt ℂ} (h : EvalReg k u t) : PA k u t := by
  rw [Sp.regAt_point_iff, regAt_pi']
  filter_upwards [h] with z hz
  intro r
  simpa only [Sp.eval_raw] using! hz.2 _ (Sp.regAt_raw r _)

theorem EvalReg.regAt (h : EvalReg k u t) : PA k u t := by
  classical
  obtain ⟨R,_,g,_,x,hx⟩ := exists_affine (u t)
  let v : T → (Sp R).pt ℂ := fun z =>
    if h : u z ∈ Set.range g.pt then h.choose else x
  have he : ∀ᶠ z in 𝓝 t, u z ∈ Set.range g.pt :=
    eventually_range_pt g x (by rw [hx]; exact h.self_of_nhds.1)
  have e : g.pt ∘ v =ᶠ[𝓝 t] u := by
    filter_upwards [he] with z hz
    simp only [Function.comp_apply,v,OAI.dite_eq_left hz]
    exact hz.choose_spec
  have hv := (EvalReg.of_preimmersion g h e.symm).affine
  exact ((g.regAt_pt _).comp hv).congr e

theorem regAt_iff : PA k u t ↔
    ∀ᶠ z in 𝓝 t, ContinuousAt (fun w => (u w).support) z ∧
      ∀ f : X.Raw, X.RegAt (u z).support f → PA k (fun w => (u w).eval f) z :=
  ⟨fun h => h.eventually.mono (fun _ hz =>
      ⟨continuous_support.continuousAt.comp hz.continuousAt,
       fun _ hf => (regAt_eval hf).comp hz⟩),
    EvalReg.regAt⟩

end Regular
end Scheme.pt

namespace Scheme.Hom

variable (f : X ⟶ Y)

theorem range_pt_support [SurjectiveOnStalks f] {K : Type} [Field K] :
    Set.range (f.pt : X.pt K → _) = pt.support ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨z,hz⟩
    let g := y.evalOs' _ hz.symm
    have hk : RingHom.ker (f.mapOs z) ≤ RingHom.ker g := by
      intro a ha
      apply RingHom.mem_ker.mpr
      by_contra h
      have hu := (isUnit_map_iff g a).mp (isUnit_iff_ne_zero.mpr h)
      exact (hu.map (f.mapOs z)).ne_zero ha
    let h := (f.mapOs z).liftOfSurjective (f.stalkMap_surjective z) ⟨g,hk⟩
    have e : h.comp (f.mapOs z) = g := RingHom.liftOfSurjective_comp ..
    refine ⟨(X.ptOs z).map h, ?_⟩
    rw [pt.pt_map, pt_ptOs, pt.map_map,e]
    exact y.ptOs_map_evalOs' _ _

theorem isEmbedding_pt [IsPreimmersion f] :
    IsEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨isInducing_iff_nhds.mpr (fun x =>
    le_antisymm (map_le_iff_le_comap.mp f.continuous_pt.continuousAt) ?_), f.pt_injective⟩
  have ht : Tendsto (f.pt ∘ id) (comap f.pt (𝓝 (f.pt x))) (𝓝 (f.pt x)) :=
    map_le_iff_le_comap.mpr le_rfl
  exact tendsto_id'.mp (pt.EvalLimit.of_preimmersion f (u := id)
    (pt.tendsto_iff.mp ht) .rfl).tendsto

theorem isOpenEmbedding_pt [IsOpenImmersion f] :
    IsOpenEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨f.isEmbedding_pt, ?_⟩
  rw [range_pt_support]
  exact f.isOpenEmbedding.isOpen_range.preimage pt.continuous_support

theorem isClosedEmbedding_pt [IsClosedImmersion f] :
    IsClosedEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨f.isEmbedding_pt, ?_⟩
  rw [range_pt_support]
  exact f.isClosedEmbedding.isClosed_range.preimage pt.continuous_support

theorem regAt_pt_comp_iff [IsPreimmersion f] {u : T → X.pt ℂ} :
    PA k (fun z => f.pt (u z)) t ↔ PA k u t :=
  ⟨fun h => (pt.EvalReg.of_preimmersion f (pt.regAt_iff.mp h) .rfl).regAt,
    fun h => (f.regAt_pt _).comp h⟩

variable {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}

def anSupport (π : X ⟶ S) (s : S.pt ℂ) : C(π.An s, X) :=
  ⟨fun x => x.1.support, pt.continuous_support.comp continuous_subtype_val⟩

theorem isEmbedding_an [IsPreimmersion f] (w : f ≫ π' = π) :
    IsEmbedding (f.an (s := s) w) :=
  IsEmbedding.of_comp (f.continuous_an w) continuous_subtype_val
    (f.isEmbedding_pt.comp IsEmbedding.subtypeVal)

theorem regAt_an_comp_iff [IsPreimmersion f] (w : f ≫ π' = π) {u : T → π.An s} :
    PA k (fun z => f.an w (u z)) t ↔ PA k u t := by
  rw [regAt_subtype, regAt_subtype]
  exact f.regAt_pt_comp_iff

theorem range_an_support [SurjectiveOnStalks f] (w : f ≫ π' = π) :
    Set.range (f.an (s := s) w) = (π'.anSupport s) ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · intro hy
    obtain ⟨x,hx⟩ : y.1 ∈ Set.range f.pt := by rw [f.range_pt_support]; exact hy
    exact ⟨⟨x, by rw [← w,pt.pt_comp,hx,y.2]⟩,Subtype.ext hx⟩

theorem isOpenEmbedding_an [IsOpenImmersion f] (w : f ≫ π' = π) :
    IsOpenEmbedding (f.an (s := s) w) :=
  ⟨f.isEmbedding_an w, by
    rw [range_an_support]
    exact f.isOpenEmbedding.isOpen_range.preimage (π'.anSupport s).continuous⟩

def chartOpenAux {U V : Type} [TopologicalSpace U] [Plots U]
    [TopologicalSpace V] [Plots V] [Nonempty U]
    (g : U → V) (h : IsOpenEmbedding g) (hg : ∀ u, HolAt g u)
    (hi : ∀ (v : V → U) (x : V), HolAt (fun z => g (v z)) x → HolAt v x) :
    _root_.OAI.NumberTheory.Transcendence.Analytic.Chart U V where
  toOpenPartialHomeomorph := h.toOpenPartialHomeomorph g
  regOn _ _ := hg _
  regOn_symm := by
    let e := h.toOpenPartialHomeomorph g
    intro x hx
    exact hi _ x (regAt_id.congr
      ((e.open_target.eventually_mem hx).mono fun _ hy => (e.right_inv hy).symm))

def ptOpenChart [IsOpenImmersion f] [Nonempty (X.pt ℂ)] :
    _root_.OAI.NumberTheory.Transcendence.Analytic.Chart (X.pt ℂ) (Y.pt ℂ) :=
  chartOpenAux f.pt f.isOpenEmbedding_pt f.regAt_pt (fun _ _ => f.regAt_pt_comp_iff.mp)

def anOpenChart [IsOpenImmersion f] [Nonempty (π.An s)] (w : f ≫ π' = π) :
    _root_.OAI.NumberTheory.Transcendence.Analytic.Chart (π.An s) (π'.An s) :=
  chartOpenAux (f.an w) (f.isOpenEmbedding_an w) (f.regAt_an w)
    (fun _ _ => (f.regAt_an_comp_iff w).mp)

variable [IsOpenImmersion f]

section

variable [Nonempty (X.pt ℂ)]

@[simp] theorem ptOpenChart_source : f.ptOpenChart.source = Set.univ := rfl

@[simp] theorem ptOpenChart_target : f.ptOpenChart.target = Set.range f.pt :=
  f.isOpenEmbedding_pt.toOpenPartialHomeomorph_target _

@[simp] theorem coe_ptOpenChart : (f.ptOpenChart : X.pt ℂ → Y.pt ℂ) = f.pt := rfl

end

section

variable [Nonempty (π.An s)] (w : f ≫ π' = π)

@[simp] theorem anOpenChart_source :
    (f.anOpenChart (s := s) w).source = Set.univ := rfl

@[simp] theorem anOpenChart_target :
    (f.anOpenChart (s := s) w).target = Set.range (f.an w) :=
  (f.isOpenEmbedding_an w).toOpenPartialHomeomorph_target _

@[simp] theorem coe_anOpenChart :
    (f.anOpenChart w : π.An s → π'.An s) = f.an w := rfl

end

end Scheme.Hom

namespace Scheme.pt
open CategoryTheory.Limits

def prodPair (x : X.pt ℂ) (y : Y.pt ℂ) : (X ⨯ Y).pt ℂ :=
  ⟨prod.lift x.hom y.hom⟩

lemma fst_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.fst (prodPair x y) = x := pt.ext (prod.lift_fst ..)
lemma snd_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.snd (prodPair x y) = y := pt.ext (prod.lift_snd ..)

lemma prodPair_eq (z : (X ⨯ Y).pt ℂ) :
    prodPair (Hom.pt prod.fst z) (Hom.pt prod.snd z) = z :=
  pt.ext (prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..))

lemma holPair_affine {A : Type} [CommRing A]
    (f : Sp R ⟶ X) (g : Sp A ⟶ Y)
    (w : (Sp R).pt ℂ × (Sp A).pt ℂ) :
    HolAt (fun z => prodPair (f.pt z.1) (g.pt z.2)) w := by
  let V := (Sp R).pt ℂ × (Sp A).pt ℂ
  let H : Subalgebra ℂ (V → ℂ) :=
    { carrier := {p | ∀ z, HolAt p z}
      algebraMap_mem' := fun _ _ => regAt_const
      add_mem' := fun a b z => (a z).add (b z)
      mul_mem' := fun a b z => (a z).mul (b z) }
  let a := (RingHom.pi fun z : V => z.1.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_fst)
  let b := (RingHom.pi fun z : V => z.2.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_snd)
  let p := prod.lift (Sp.map a ≫ f) (Sp.map b ≫ g)
  let φ (z : V) := (Pi.evalRingHom _ z).comp H.val.toRingHom
  have hφ : HolAt (fun z => Sp.pt (φ z)) w :=
    Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (Eventually.of_forall fun z q => q.2 z))
  apply ((p.regAt_pt _).comp hφ).congr (Eventually.of_forall fun z => ?_)
  rw [Function.comp_apply, ← prodPair_eq (p.pt _)]
  unfold p
  rw [← pt_comp, ← pt_comp, prod.lift_fst, prod.lift_snd,
    pt_comp, pt_comp, Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt]
  have ha : (φ z).comp a = z.1.toRingHom := RingHom.ext fun _ => rfl
  have hb : (φ z).comp b = z.2.toRingHom := RingHom.ext fun _ => rfl
  rw [ha,hb,Sp.pt_toRingHom,Sp.pt_toRingHom]

lemma holPair (w : X.pt ℂ × Y.pt ℂ) : HolAt (fun z => prodPair z.1 z.2) w := by
  obtain ⟨x,y⟩ := w
  obtain ⟨R,_,f,_,x,rfl⟩ := exists_affine x
  obtain ⟨A,_,g,_,y,rfl⟩ := exists_affine y
  have : Nonempty ((Sp R).pt ℂ) := ⟨x⟩
  have : Nonempty ((Sp A).pt ℂ) := ⟨y⟩
  exact ((f.ptOpenChart.prod g.ptOpenChart).regAt_comp_iff
    (x := (x,y)) le_rfl ⟨trivial,trivial⟩).mp (holPair_affine f g _)

/-- Absolute product on complex points. -/
def prodHomeomorph (X Y : Scheme.{0}) : (X ⨯ Y).pt ℂ ≃ₜ X.pt ℂ × Y.pt ℂ where
  toFun z := (Hom.pt prod.fst z, Hom.pt prod.snd z)
  invFun w := ⟨prod.lift w.1.hom w.2.hom⟩
  left_inv := prodPair_eq
  right_inv _ := Prod.ext (fst_prodPair _ _) (snd_prodPair _ _)
  continuous_toFun := (Hom.continuous_pt _).prodMk (Hom.continuous_pt _)
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ => (holPair _).continuousAt

end Scheme.pt

open CategoryTheory.Limits

section Pullback

variable {P : Scheme.{0}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)

include h

theorem isImmersion_prod_of_isPullback : IsImmersion (prod.lift a b) := by
  have hd : IsPullback (a ≫ f) (prod.lift a b) (prod.lift (𝟙 S) (𝟙 S)) (prod.map f g) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · simp [h.w]
    · intro _ _ _ _ e
      exact h.hom_ext
        (by simpa [prod.lift_fst] using congrArg (· ≫ prod.fst) e)
        (by simpa [prod.lift_snd] using congrArg (· ≫ prod.snd) e)
    · intro _ u v e
      have e₁ : (v ≫ prod.fst) ≫ f = u := by simpa [prod.lift_fst] using congrArg (· ≫ prod.fst) e.symm
      have e₂ : (v ≫ prod.snd) ≫ g = u := by simpa [prod.lift_snd] using congrArg (· ≫ prod.snd) e.symm
      refine ⟨h.lift _ _ (e₁.trans e₂.symm), ?_, ?_⟩
      · rw [← Category.assoc, h.lift_fst, e₁]
      · apply prod.hom_ext <;> simp <;> first | exact prod.lift_fst _ _ | exact prod.lift_snd _ _
  exact MorphismProperty.of_isPullback (P := @IsImmersion) hd inferInstance

open Scheme

theorem _root_.CategoryTheory.IsPullback.isEmbedding_pt :
    IsEmbedding (fun z : P.pt ℂ => (a.pt z, b.pt z)) := by
  have := isImmersion_prod_of_isPullback h
  have e : (pt.prodHomeomorph X Y) ∘ (prod.lift a b).pt =
      (fun z => (a.pt z, b.pt z)) := by
    funext z
    change (Hom.pt prod.fst _, Hom.pt prod.snd _) = _
    rw [← pt.pt_comp, ← pt.pt_comp, prod.lift_fst, prod.lift_snd]
  rw [← e]
  exact (pt.prodHomeomorph X Y).isEmbedding.comp (prod.lift a b).isEmbedding_pt

theorem _root_.CategoryTheory.IsPullback.range_pt :
    Set.range (fun z : P.pt ℂ => (a.pt z, b.pt z)) =
      {p | f.pt p.1 = g.pt p.2} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact (pt.pt_comp _ _ _).symm.trans (by rw [h.w]; exact pt.pt_comp _ _ _)
  · intro hp
    exact ⟨⟨h.lift p.1.hom p.2.hom (congrArg pt.hom hp)⟩,
      Prod.ext (pt.ext (h.lift_fst ..)) (pt.ext (h.lift_snd ..))⟩

end Pullback
end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_An_Conj
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.Hom.isClosedImmersion_from_base _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complex conjugation on points of schemes

Antiholomorphic functoriality with respect to the base-field embedding.
-/

section

noncomputable section

open Filter Topology CategoryTheory OAI.NumberTheory.Transcendence Analytic

namespace AlgebraicGeometry

variable {X Y S T : Scheme.{0}} {s s' : S.pt ℂ} {t t' : T.pt ℂ}

namespace Scheme.pt

/-- Complex conjugation of a point. -/
def conj (x : X.pt ℂ) : X.pt ℂ := x.map (starRingEnd ℂ)

@[simp] theorem conj_conj (x : X.pt ℂ) : x.conj.conj = x := by
  simp [conj, map_map]

theorem conj_symm {x y : X.pt ℂ} (h : x.conj = y) : y.conj = x := h ▸ conj_conj x

@[simp] theorem pt_conj (f : X ⟶ Y) (x : X.pt ℂ) : f.pt x.conj = (f.pt x).conj := pt_map ..

@[simp] theorem support_conj (x : X.pt ℂ) : x.conj.support = x.support := support_map ..

@[simp] theorem eval_conj (x : X.pt ℂ) (r : X.Raw) :
    x.conj.eval r = starRingEnd ℂ (x.eval r) := eval_map ..

theorem antiAt_pt_conj (x : X.pt ℂ) : AntiAt conj x := by
  rw [antiAt_iff_down, regAt_iff]
  refine .of_forall fun z => ⟨?_, fun r hr => ?_⟩
  · simpa [Function.comp_def] using
      (continuous_support.comp Conjugate.continuous_down).continuousAt (x := z)
  simp only [Function.comp_apply, support_conj] at hr
  simp only [Function.comp_apply, eval_conj]
  exact (hr.holAt_eval.comp_anti antiAt_down).conj

@[fun_prop] theorem continuous_conj : Continuous (conj (X := X)) :=
  continuous_iff_continuousAt.mpr fun x => (antiAt_pt_conj x).continuousAt

end Scheme.pt

@[simp] theorem Sp.pt_conj {R : Type} [CommRing R] (σ : R →+* ℂ) :
    (Sp.pt σ).conj = Sp.pt ((starRingEnd ℂ).comp σ) := Sp.pt_map ..

namespace Scheme.Hom

/-- Conjugation on analytification. -/
def anConj (π : X ⟶ S) (h : s.conj = s') : π.An s ≃ₜ π.An s' where
  toFun x := ⟨x.1.conj, by rw [pt.pt_conj, x.2, h]⟩
  invFun x := ⟨x.1.conj, by rw [pt.pt_conj, x.2, pt.conj_symm h]⟩
  left_inv x := Subtype.ext (pt.conj_conj _)
  right_inv x := Subtype.ext (pt.conj_conj _)

variable (π : X ⟶ S) (h : s.conj = s')

@[simp] theorem anConj_val (x : π.An s) : (π.anConj h x).1 = x.1.conj := rfl

@[simp] theorem anConj_symm_val (x : π.An s') : ((π.anConj h).symm x).1 = x.1.conj := rfl

end Scheme.Hom

namespace SFT

variable (X : SFT S) (h : s.conj = s')

def anConj : X.pt s ≃ₜ X.pt s' := X.π.anConj h

@[simp] theorem anConj_val (x : X.pt s) : (X.anConj h x).1 = x.1.conj := rfl
@[simp] theorem anConj_symm_val (x : X.pt s') : ((X.anConj h).symm x).1 = x.1.conj := rfl

end SFT
end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_An_Polynomial
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Analytic.Conjugate.instPlots _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCategory _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCoeSortType _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instFunLikeHomCarrier_1 _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Plot regularity of polynomial evaluation -/

section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence.Analytic

variable {k : Reg} {T : Type*} [TopologicalSpace T] [Plots T] {t : T}
  {R σ : Type*} [CommRing R]

namespace RegAt

@[fun_prop]
theorem mvEval (P : MvPolynomial σ ℂ) {v : T → σ → ℂ} (hv : RegAt k v t) :
    RegAt k (fun x => P.eval (v x)) t := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval_C]; exact regAt_const
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP => simp only [map_mul, MvPolynomial.eval_X]; exact hP.mul (hv.apply i)

theorem mvEval₂Hom (P : MvPolynomial σ R)
    {f : T → R →+* ℂ} (hf : ∀ r, RegAt k (fun x => f x r) t)
    {v : T → σ → ℂ} (hv : ∀ i, RegAt k (fun x => v x i) t) :
    RegAt k (fun x => MvPolynomial.eval₂Hom (f x) (v x) P) t := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval₂Hom_C]; exact hf _
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact hP.mul (hv i)

end RegAt

open AlgebraicGeometry

theorem regAt_pt_mvEval₂Hom {R σ : Type} [CommRing R]
    {f : T → R →+* ℂ} {v : T → σ → ℂ}
    (hf : RegAt k (fun x => (f x : R → ℂ)) t) (hv : RegAt k v t) :
    RegAt k (fun x => Sp.pt (MvPolynomial.eval₂Hom (f x) (v x))) t := by
  rw [Sp.regAt_pt_iff, regAt_pi']
  filter_upwards [hf.eventually, hv.eventually] with _ hf hv P
  exact RegAt.mvEval₂Hom P (fun r => hf.apply r) (fun i => hv.apply i)

@[fun_prop]
theorem RegAt.pt_mvEval {σ : Type} {v : T → σ → ℂ} (hv : RegAt k v t) :
    RegAt k (fun x => Sp.pt (MvPolynomial.eval (v x))) t :=
  regAt_pt_mvEval₂Hom regAt_const hv

end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_An_Proper
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCategory _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCoeSortType _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instFunLikeHomCarrier_1 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.Hom.coe_toContinuousMap _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.coe_comp _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.coe_id _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.coe_ofHom _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.conjugation_map _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.forgetTop_map _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.ofLE_map _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_conjugate _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.conjugate_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.conjugate_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.conjugate_target _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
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

theorem limit_eval {u : I → X.pt ℂ} {a : X}
    (ha : Tendsto (fun i => (u i).support) l (𝓝 a))
    (test : ∀ {v : I → ℂ} {b}, Tendsto v l (𝓝 b) →
      ∃ t, X.RegAt a t ∧ (∀ i, (u i).eval t = v i) ∧ (IsUnit (t a) → b ≠ 0))
    (s : X.Raw) (hs : X.RegAt a s) :
    ∃ c, Tendsto (fun i => (u i).eval s) l (𝓝 c) ∧ (c ≠ 0 → IsUnit (s a)) := by
  let v := fun i => (u i).eval s
  have main {b} (hb : Tendsto (fun i => (v i)⁻¹) l (𝓝 b)) (hn : ∀ᶠ i in l, v i ≠ 0) :
      IsUnit (s a) ∧ b ≠ 0 := by
    obtain ⟨t,ht,he,hu⟩ := test hb
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (s a * t a) with h|h
    · exact ⟨isUnit_of_mul_isUnit_left h, hu (isUnit_of_mul_isUnit_right h)⟩
    · have hr : X.RegAt a (1 - s*t) := (X.regAt_one _).sub (hs.mul ht)
      obtain ⟨i,hi,hv⟩ := ((ha.eventually (hr.eventually_isUnit h)).and hn).exists
      have hu : IsUnit ((u i).eval (1 - s*t)) := hi.map (u i).evalOs
      exact (hu.ne_zero (by
        rw [map_sub,map_one,map_mul,he]
        exact sub_eq_zero.mpr (mul_inv_cancel₀ hv).symm)).elim
  obtain ⟨c,hc⟩ : ∃ c, Tendsto v l (𝓝 c) := by
    by_contra h
    have hv := cocompact_of_not_convergent h
    have hn : ∀ᶠ i in l, v i ≠ 0 := hv (hasBasis_cocompact.mem_of_mem (isCompact_singleton (x := 0)))
    rw [← Metric.cobounded_eq_cocompact] at hv
    exact (main (tendsto_inv₀_cobounded.comp hv) hn).2 rfl
  exact ⟨c,hc,fun h => (main (hc.inv₀ h) (hc.eventually (eventually_ne_nhds h))).1⟩

theorem exists_of_support {u : I → X.pt ℂ} {a : X}
    (ha : Tendsto (fun i => (u i).support) l (𝓝 a))
    (test : ∀ {v : I → ℂ} {b}, Tendsto v l (𝓝 b) →
      ∃ t, X.RegAt a t ∧ (∀ i, (u i).eval t = v i) ∧ (IsUnit (t a) → b ≠ 0)) :
    ∃ x, Tendsto u l (𝓝 x) ∧ x.support = a := by
  have aux (r : X.Os a) : ∃ b : ℂ, (b ≠ 0 → IsUnit r) ∧
      ∀ {s : X.Raw}, X.RegAt a s → s a = r →
        Tendsto (fun i => (u i).eval s) l (𝓝 b) := by
    obtain ⟨t,ht,rfl⟩ := X.exists_regAt r
    obtain ⟨b,hb,hn⟩ := limit_eval ha test t ht
    exact ⟨b,hn,fun {s} hs e => hb.congr'
      ((ha.eventually (ht.eventuallyEq hs e.symm)).mono fun _ h => eval_congr _ h)⟩
  choose v hn hv using aux
  let g : X.Os a →+* ℂ := {
    toFun := v
    map_zero' := tendsto_nhds_unique (hv _ (X.regAt_zero a) rfl)
      (by simp only [map_zero]; exact tendsto_const_nhds)
    map_one' := tendsto_nhds_unique (hv _ (X.regAt_one a) rfl)
      (by simp only [map_one]; exact tendsto_const_nhds)
    map_add' := by
      intro x y
      obtain ⟨s,hs,rfl⟩ := X.exists_regAt x
      obtain ⟨t,ht,rfl⟩ := X.exists_regAt y
      exact tendsto_nhds_unique (hv _ (hs.add ht) rfl)
        (by simp only [map_add]; exact (hv _ hs rfl).add (hv _ ht rfl))
    map_mul' := by
      intro x y
      obtain ⟨s,hs,rfl⟩ := X.exists_regAt x
      obtain ⟨t,ht,rfl⟩ := X.exists_regAt y
      exact tendsto_nhds_unique (hv _ (hs.mul ht) rfl)
        (by simp only [map_mul]; exact (hv _ hs rfl).mul (hv _ ht rfl))
  }
  have : IsLocalHom g := ⟨fun _ h => hn _ h.ne_zero⟩
  refine ⟨(X.ptOs a).map g, ?_, by rw [support_map, support_ptOs]⟩
  rw [tendsto_iff, support_map, support_ptOs]
  exact ⟨ha, fun s hs => by rw [eval_map, eval_ptOs]; exact hv _ hs rfl⟩

end pt

namespace Hom

theorem proper_aux (f : X ⟶ Y) [UniversallyClosed f] {u : I → X.pt ℂ} {y : Y.pt ℂ}
    (h : Tendsto (fun i => f.pt (u i)) l (𝓝 y))
    (test : ∀ {v : I → ℂ} {b}, Tendsto v l (𝓝 b) →
      ∃ t, Y.RegAt y.support t ∧ (∀ i, (f.pt (u i)).eval t = v i)) :
    ∃ x, f.pt x = y ∧ Tendsto u l (𝓝 x) := by
  have hy := (pt.tendsto_iff.mp h).1
  obtain ⟨a,e,ha⟩ := (isProperMap_iff_ultrafilter.mp f.isProperMap).2
    (𝒰 := l.map (fun i => (u i).support)) (y := y.support) (by
      rw [Ultrafilter.coe_map, tendsto_map'_iff]; exact hy)
  obtain ⟨x,hx,he⟩ := pt.exists_of_support (u := u) ha (by
    intro v b hb
    obtain ⟨t,ht,het⟩ := test hb
    refine ⟨f.rawMap t, RegAt.map f a (by rwa [e]), fun i => by rw [← pt.eval_pt,het], fun hu => ?_⟩
    have htlim := (pt.tendsto_iff.mp h).2 t ht
    simp only [het] at htlim
    rw [tendsto_nhds_unique hb htlim]
    refine IsUnit.ne_zero (IsUnit.map y.evalOs ?_)
    rw [← e]
    rwa [rawMap_apply, isUnit_map_iff] at hu)
  have es : (f.pt x).support = y.support := by rw [pt.support_pt, he, e]
  refine ⟨x, pt.eq_of_eval_reg _ _ es (fun t ht => ?_),hx⟩
  exact tendsto_nhds_unique ((pt.tendsto_iff.mp ((f.continuous_pt.tendsto x).comp hx)).2 t ht)
    ((pt.tendsto_iff.mp h).2 t (es ▸ ht))

open OAI.NumberTheory.Transcendence.Analytic in
theorem hasTest (I : Type) (l : Ultrafilter I) :
    ∃ (Z : Scheme.{0}) (v : I → Z.pt ℂ) (z : Z.pt ℂ),
      Tendsto v l (𝓝 z) ∧ ∀ {w : I → ℂ} {b}, Tendsto w l (𝓝 b) →
        ∃ t, Z.RegAt z.support t ∧ ∀ i, (v i).eval t = w i := by
  let J := {p : (I → ℂ) × ℂ // Tendsto p.1 l (𝓝 p.2)}
  let e := fun x : J → ℂ => Sp.pt (MvPolynomial.eval x)
  have he : Continuous e := continuous_iff_continuousAt.mpr fun _ =>
    (regAt_id (k := .hol)).pt_mvEval.continuousAt
  refine ⟨_, fun i => e (fun j => j.1.1 i), e (fun j => j.1.2),
    (he.tendsto _).comp (tendsto_pi_nhds.mpr fun j => j.2), ?_⟩
  intro w b h
  exact ⟨Sp.raw (MvPolynomial.X ⟨(w,b),h⟩), Sp.regAt_raw .., fun _ => by simp [e]⟩

theorem proper_lift (f : X ⟶ Y) [UniversallyClosed f]
    {u : I → X.pt ℂ} {y : Y.pt ℂ} (h : Tendsto (f.pt ∘ u) l (𝓝 y)) :
    ∃ x, f.pt x = y ∧ Tendsto u l (𝓝 x) := by
  obtain ⟨Z,v,z,hz,test⟩ := hasTest I l
  let g : Y ⨯ Z ⟶ Y := prod.fst
  let w := fun i => pt.prodPair (f.pt (u i)) (v i)
  have hw : Tendsto w l (𝓝 (pt.prodPair y z)) :=
    ((pt.prodHomeomorph Y Z).symm.continuous.tendsto _).comp (h.prodMk_nhds hz)
  choose p hp using fun i => show (u i, w i) ∈ Set.range (fun t : (pullback f g).pt ℂ =>
    ((pullback.fst f g).pt t,(pullback.snd f g).pt t)) from by
      rw [(IsPullback.of_hasPullback f g).range_pt]
      exact (pt.fst_prodPair ..).symm
  have e (i) : (pullback.snd f g).pt (p i) = w i := congrArg Prod.snd (hp i)
  obtain ⟨x,hx,ht⟩ := proper_aux (pullback.snd f g)
    (u := p) (hw.congr (fun i => (e i).symm)) (by
      intro a b hb
      obtain ⟨t,ht,r⟩ := test hb
      refine ⟨(prod.snd : Y ⨯ Z ⟶ Z).rawMap t, RegAt.map _ _ ?_, fun i => ?_⟩
      · rwa [← pt.support_pt, pt.snd_prodPair]
      · rw [e, ← pt.eval_pt, pt.snd_prodPair,r])
  refine ⟨(pullback.fst f g).pt x, ?_,
    (((pullback.fst f g).continuous_pt.tendsto x).comp ht).congr fun i =>
      congrArg Prod.fst (hp i)⟩
  rw [← pt.pt_comp, pullback.condition, pt.pt_comp,hx]
  exact pt.fst_prodPair ..

variable (f : X ⟶ Y) [UniversallyClosed f]

theorem isProperMap_pt : IsProperMap (f.pt : X.pt ℂ → _) :=
  isProperMap_iff_ultrafilter.mpr ⟨f.continuous_pt, fun _ _ h => by
    simpa only [tendsto_id'] using proper_lift f (u := id) h⟩

instance compactSpace_an (y : Y.pt ℂ) : CompactSpace (f.An y) :=
  isCompact_iff_compactSpace.mp (f.isProperMap_pt.isCompact_preimage isCompact_singleton)

end Hom
end AlgebraicGeometry.Scheme
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_An_Separated
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separated implies separated

And dually, open diagonal implies local injectivity. Also pullbacks as topological pullbacks.
-/

section
noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence.Analytic CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {P X Y S : Scheme.{0}}

section Pullback
variable {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)

/-- Points of a scheme pullback as the topological pullback. -/
def _root_.CategoryTheory.IsPullback.ptHomeomorph :
    P.pt ℂ ≃ₜ Function.Pullback (f.pt : X.pt ℂ → _) g.pt :=
  h.isEmbedding_pt.toHomeomorph.trans (.setCongr h.range_pt)

theorem _root_.CategoryTheory.IsPullback.ptHomeomorph_val (z : P.pt ℂ) :
    (h.ptHomeomorph z).1 = (a.pt z, b.pt z) := rfl

end Pullback

namespace Scheme.Hom

variable (f : X ⟶ Y) {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}

theorem toPullbackDiag_pt :
    toPullbackDiag (f.pt : X.pt ℂ → _) =
      (IsPullback.of_hasPullback f f).ptHomeomorph ∘ (pullback.diagonal f).pt := by
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply, IsPullback.ptHomeomorph_val, ← pt.pt_comp,
    pullback.diagonal_fst, pullback.diagonal_snd, pt.pt_id]
  rfl

section
variable [AlgebraicGeometry.IsSeparated f]

theorem isSeparatedMap_pt : IsSeparatedMap (f.pt : X.pt ℂ → _) := by
  rw [isSeparatedMap_iff_isClosedEmbedding, toPullbackDiag_pt]
  exact (Homeomorph.isClosedEmbedding _).comp (isClosedEmbedding_pt _)

end

end Scheme.Hom
end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Ideal_FG
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ideals of finite type and effective Cartier divisors
* `IdealSheafData.fg_iff`: finite generation over affines is local.
* `IdealSheafData.FGAt`: local predicate on families of ideals,
  with methods such as `FGAt.eventually_eq` for spreading out equality.
* `IdealSheafData.isCartier_iff`: criterion by local equations.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X Y : Scheme.{u}} {x : X} {U : X.Opens}

section FGAt

variable {I J : IdealFamily X}

lemma FGAt.eventually_eq (h : FGAt x I) (h' : FGAt x J) (he : I x = J x) :
    ∀ᶠ y in 𝓝 x, I y = J y :=
  ((h.eventually_le h'.qcAt he.le).and (h'.eventually_le h.qcAt he.ge)).mono
    fun _ hy ↦ le_antisymm hy.1 hy.2

lemma FGAt.exists₂ (h : FGAt x I) (h' : FGAt x J) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (K L : Ideal Γ(X, U)),
      K.FG ∧ Represents I K ∧ L.FG ∧ Represents J L := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  obtain ⟨V,hx,hV,L,hL,h'⟩ := h'.exists_affine_nhds (W.isOpen.eventually_mem hx)
  exact ⟨V,hx,_,L, Ideal.FG.map hK _, h.res (homOfLE fun y ↦ hV y), hL,h'⟩

lemma fgAt_bot (x : X) : FGAt x (fun _ ↦ ⊥) :=
  ⟨⊤, trivial, ⊥, Submodule.fg_bot, fun _ _ ↦ Ideal.map_bot⟩

lemma FGAt.sup (h : FGAt x I) (h' : FGAt x J) : FGAt x (fun y ↦ I y ⊔ J y) := by
  obtain ⟨W,hx,K,L,hK,h,hL,h'⟩ := h.exists₂ h'
  refine ⟨W,hx,K ⊔ L,Submodule.FG.sup hK hL, fun y hy ↦ ?_⟩
  rw [Ideal.map_sup, h y hy, h' y hy]

end FGAt

open scoped nonZeroDivisors

section principal

variable {R S : Type*} [CommRing R] [CommRing S]

namespace PrincipalCartier
variable {I J : Ideal R}

lemma top : PrincipalCartier (⊤ : Ideal R) :=
  ⟨1, one_mem _, Ideal.span_singleton_one.symm⟩

end PrincipalCartier

end principal

section Cartier

variable {I J : X.IdealSheafData}

lemma IsCartier.exists_span (h : I.IsCartier) (x : X) :
    ∃ s, X.RegAt x s ∧ ∀ᶠ y in 𝓝 x, I.stalk y = Ideal.span {s y} ∧ s y ∈ (X.Os y)⁰ := by
  obtain ⟨a,-,e⟩ := h.exists_stalk x
  obtain ⟨s,hs,rfl⟩ := X.exists_regAt a
  exact ⟨s,hs, ((h.fg.fgAt x).eventually_eq (fgAt_span_singleton hs) e).mono fun y hy ↦
    ⟨hy,(h.principal y).of_le_span hy.le⟩⟩

lemma isCartier_of_exists_span (h : ∀ x : X,
    ∃ s, X.RegAt x s ∧ ∀ᶠ y in 𝓝 x, I.stalk y = Ideal.span {s y} ∧ s y ∈ (X.Os y)⁰) :
    I.IsCartier := by
  refine ⟨fg_iff.mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨s,hs,e⟩ := h x
    exact (fgAt_span_singleton hs).congr (e.mono fun _ hy ↦ hy.1.symm)
  · obtain ⟨s,-,e⟩ := h x
    exact ⟨s x,e.self_of_nhds.2,e.self_of_nhds.1⟩

lemma IsCartier.exists_affine_nhds (h : I.IsCartier)
    {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (_ : ∀ y ∈ U.1, p y) (a : Γ(X, U)),
      a ∈ (Γ(X, U))⁰ ∧ I.ideal U = Ideal.span {a} := by
  obtain ⟨s,hs,e⟩ := h.exists_span x
  obtain ⟨W,hx,hW⟩ := IdealSheafData.exists_affine_nhds ((hp.and hs.eventually).and e)
  have hr : X.RegOn W s := fun y hy ↦ (hW y hy).1.2
  obtain ⟨a,ha⟩ := hr.exists_section
  refine ⟨W,hx,fun y hy ↦ (hW y hy).1.1,a, nonZeroDivisors_of_germOs a (fun y hy ↦ ?_),
    ideal_ext W.2 fun y hy ↦ ?_⟩
  · rw [ha]; exact (hW y hy).2.2
  · rw [map_germOs_ideal, Ideal.map_span, Set.image_singleton, ha]
    exact (hW y hy).2.1

lemma isCartier_iff : I.IsCartier ↔
    ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1) (a : Γ(X, U)),
      a ∈ (Γ(X, U))⁰ ∧ I.ideal U = Ideal.span {a} := by
  constructor
  · intro h x
    obtain ⟨W,hx,-,a,ha⟩ := h.exists_affine_nhds (x := x) (eventually_true _)
    exact ⟨W,hx,a,ha⟩
  · intro h
    refine isCartier_of_exists_span fun x ↦ ?_
    obtain ⟨W,hx,a,ha,e⟩ := h x
    refine ⟨_, X.regOn_rawOf W a x hx, (W.1.isOpen.eventually_mem hx).mono fun y hy ↦ ?_⟩
    rw [X.rawOf_apply a hy, ← map_germOs_ideal I W y hy, e,
      Ideal.map_span, Set.image_singleton]
    exact ⟨rfl, nonZeroDivisors_flat _ (flat_germOs W.2 y hy) ha⟩

end Cartier

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Blowup_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Blowups

Universal-property predicate `Scheme.IdealSheafData.IsBlowup`.
Formal consequences like compatibility with flat base change,
and the chart criterion for maps from affine pieces to a blowup.
-/

section
noncomputable section

open CategoryTheory Limits
open OAI.NumberTheory.Transcendence.TerminalAtlas

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y Z W : Scheme.{u}}

variable {I : X.IdealSheafData} {p : Y ⟶ X}

namespace PrincipalCartier
open IsLocalRing
variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  {I K : Ideal R}

lemma le_of_iSup (h : PrincipalCartier I) {ι : Sort*} (J : ι → Ideal R)
    (e : iSup J = I) : ∃ i, I ≤ J i := by
  by_contra! hn
  exact h.not_le_maximal_mul (e.ge.trans (iSup_le fun i ↦
    h.le_maximal_mul ((le_iSup J i).trans e.le) (hn i)))

end PrincipalCartier

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Blowup_Construction
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Construction of blowups

Existence and affine chart description, by gluing terminal charts. No
separatedness, Noetherian, or even finite generation hypotheses.

* `IsBlowup.chartSpec`: spectrum of a blowup ring maps openly to blowup.
* `IsBlowup.isAffineOpen_stdChart`: standard affine opens.
* `IdealSheafData.blowup`: a chosen model.
-/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors
open OAI.NumberTheory.Transcendence.TerminalAtlas

namespace AlgebraicGeometry

universe u
variable {R B : Type u} [CommRing R] [CommRing B]
variable {X Y : Scheme.{u}}

open Scheme Scheme.IdealSheafData

namespace Sp

lemma ideal_top_global (I : Ideal R) :
    (ideal I).ideal ⟨⊤, isAffineOpen_top _⟩ = I.map Sp.global.toRingHom := by
  rw [ideal_eq]
  exact (equivOfIsAffine.apply_symm_apply (I.comap Sp.global.symm)).trans
    (Ideal.map_comap_of_equiv Sp.global).symm

lemma stalk_comap_ideal (I : Ideal R) (f : X ⟶ Sp R) (x : X) :
    ((ideal I).comap f).stalk x = I.map ((X.germOs ⊤ x trivial).comp (adj f)) := by
  rw [stalk_comap, ← (ideal I).map_germOs_ideal ⟨⊤, isAffineOpen_top _⟩ _ trivial,
    ideal_top_global, Ideal.map_map, Ideal.map_map]
  refine congrArg (fun φ : R →+* X.Os x ↦ I.map φ) (RingHom.ext fun r ↦ ?_)
  exact f.mapOs_germOs ⊤ x trivial (global r)

lemma isCartier_ideal (I : Ideal R) (h : PrincipalCartier I) : (ideal I).IsCartier := by
  rw [isCartier_iff]
  intro x
  refine ⟨⟨⊤, isAffineOpen_top _⟩,trivial,?_⟩
  rw [ideal_top_global]
  exact h.map _ (RingHom.Flat.of_bijective Sp.global.bijective)

lemma ideal_span_le {I : Ideal R} {a : R} (ha : a ∈ I) :
    ideal (Ideal.span {a}) ≤ ideal I :=
  ideal_le_ideal.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))

end Sp

namespace IsBlowupRing
variable {I : Ideal R} {a : R} {φ : R →+* B}

lemma final (h : IsBlowupRing I a φ) :
    Final (chartCondition (Sp.ideal_span_le h.mem)) (Sp.map φ) where
  good := by
    change ((Sp.ideal I).comap (Sp.map φ)).IsCartier
    rw [Sp.comap_ideal]
    exact Sp.isCartier_ideal _ ⟨_,h.regular,h.map_ideal⟩
  holds y := by
    change ((Sp.ideal I).comap (Sp.map φ)).stalk y ≤
      ((Sp.ideal (Ideal.span {a})).comap (Sp.map φ)).stalk y
    rw [Sp.comap_ideal, Sp.comap_ideal, h.map_ideal, Ideal.map_span, Set.image_singleton]
  lift {X} f hf hc := by
    let ψ := Sp.adj f
    have he (x : X) : ((Sp.ideal I).comap f).stalk x ≤
        Ideal.span {X.germOs ⊤ x trivial (ψ a)} := by
      refine (show _ ≤ ((Sp.ideal (Ideal.span {a})).comap f).stalk x from hc x).trans ?_
      rw [Sp.stalk_comap_ideal, Ideal.map_span, Set.image_singleton]
      exact le_rfl
    have hr (x : X) (_ : x ∈ (⊤ : X.Opens)) : X.germOs ⊤ x trivial (ψ a) ∈ (X.Os x)⁰ :=
      ((show ((Sp.ideal I).comap f).IsCartier from hf).principal x).of_le_span (he x)
    have hd : ∀ b ∈ I, ψ a ∣ ψ b := by
      intro b hb
      refine dvd_of_germOs _ _ hr fun x _ ↦ Ideal.mem_span_singleton.mp (he x ?_)
      rw [Sp.stalk_comap_ideal]
      exact Ideal.mem_map_of_mem ((X.germOs ⊤ x trivial).comp ψ) hb
    have hreg := nonZeroDivisors_of_germOs (ψ a) hr
    obtain ⟨l,hl⟩ := h.exists_map ψ hreg hd
    obtain ⟨g,rfl⟩ := Sp.adj.surjective l
    have w (k : X ⟶ Sp B) : (Sp.adj k).comp φ = Sp.adj (k ≫ Sp.map φ) :=
      RingHom.ext fun r ↦ (Sp.adj_comp_map k φ r).symm
    exact ⟨g,Sp.adj.injective ((w g).symm.trans hl),fun k hk ↦
      Sp.adj.injective (h.unique hreg ((w k).trans (congrArg Sp.adj hk)) hl)⟩

end IsBlowupRing

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Ideal_Smooth
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smoothly generated ideals -/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X}

open IdealSheafData

/-- The ideal is locally cut out by relative coordinates.
Ambient smoothness required only on the support. -/
structure SmoothIdeal (f : X ⟶ S) (I : X.IdealSheafData) : Prop where
  fg : I.FG
  coord : ∀ x ∈ I.support, ∃ (ι : Type u) (_ : Finite ι) (z : ι → X.Os x),
    f.Coord x z ∧ I.stalk x = Ideal.span (Set.range z)

variable {I : X.IdealSheafData}

lemma SmoothIdeal.smoothAt (h : f.SmoothIdeal I) (hx : x ∈ I.support) :
    f.SmoothAt x := by
  obtain ⟨_,_,_,hc,-⟩ := h.coord x hx
  exact hc.smoothAt

variable {Y T : Scheme.{u}}

lemma Coord.smoothIdeal_coord {ι : Type*} [Finite ι] {z : ι → X.Os x}
    (h : f.Coord x z) (e : I.stalk x = Ideal.span (Set.range z)) :
    ∃ (ι : Type u) (_ : Finite ι) (z : ι → X.Os x),
      f.Coord x z ∧ I.stalk x = Ideal.span (Set.range z) := by
  let b := (equivShrink.{u} ι).symm
  exact ⟨_,Finite.of_injective _ b.injective,z ∘ b,h.reindex b,by
    rw [Set.range_comp, b.surjective.range_eq, Set.image_univ, e]⟩

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Blowup_AffineSpace
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Blowing up coordinate subspaces

We give explicit charts for blowing up a coordinate ideal in affine space.
The chart indexed by `i` in a set of coordinates `C` is again affine space,
mapping down by `AffineSpace.blow S C i`. The exceptional pulls back
to the `i`th coordinate ideal.

* `AffineSpace.blowCoords`: monomial substitution
* `IsBlowup.affineSpaceChart`: the open immersion
-/

section
noncomputable section

open CategoryTheory
open scoped nonZeroDivisors
open OAI.NumberTheory.Transcendence.TerminalAtlas

namespace AlgebraicGeometry

open Scheme IdealSheafData

universe u
variable {S X : Scheme.{u}} {n : Type u}

namespace Scheme.IdealSheafData.IsBlowup

open AffineSpace

variable [Finite n] {C : Set n} {p : X ⟶ 𝔸(n; S)}
  (h : (coordSpan S C).IsBlowup p) (i : n) (hi : i ∈ C)

/-- Explicit chart on the blowup of a coordinate subspace. -/
def affineSpaceChart (i : n) (hi : i ∈ C) : 𝔸(n; S) ⟶ X :=
  h.lift (blow S C i) (final_blow S C hi).good

@[reassoc (attr := simp)]
lemma affineSpaceChart_fac : h.affineSpaceChart i hi ≫ p = blow S C i :=
  h.lift_fac ..

end Scheme.IdealSheafData.IsBlowup

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Line
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line bundles on a ringed space

Concrete model: identify each stalk with the ring (discontinuous framing).
We then have a sheaf structure with the property that locally it is just a
(possibly discontinuous) unit times the ring sheaf. Raw sections of every
line bundle all have the same type. The line bundles form an actual commutative
group, while isomorphisms correspond to nowhere-vanishing sections of quotients.

For ergonomic calculations we recommend working directly with regularity
predicates `L.RegAt`, `L.RegOn`, `L.Reg` on raw sections. To construct a line bundle
from local data, use `LineBundle.Atlas`. For extensionality it suffices to exhibit a
common local frame around each point (see `LineBundle.ext_frame`).

Also defines `ModSh.twist` on modules (same stalks, twisted regularity).
-/

section

namespace OAI.NumberTheory.Transcendence
noncomputable section
open Filter Topology

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}

structure LineBundle (R : RingSh (TopSite X)) where
  sheets : TopSheets (fun x : X => R x)
  trivialization (x : X) :
    ∃ u : R.Rawˣ, ∀ᶠ y in 𝓝 x, ∀ s, sheets.RegAt y s ↔ R.RegAt y (↑(u⁻¹) * s)

namespace LineBundle

abbrev RegAt (L : LineBundle R) (x : X) (s : R.Raw) := L.sheets.RegAt x s
def RegOn (L : LineBundle R) (W : Set X) (s : R.Raw) := ∀ ⦃x⦄, x ∈ W → L.RegAt x s
def Reg (L : LineBundle R) (s : R.Raw) := ∀ x, L.RegAt x s

variable {L M : LineBundle R} {s t : R.Raw} {u v : R.Rawˣ} {x : X} {U : Set X}

theorem exists_frame (L : LineBundle R) (x : X) : ∃ u : R.Rawˣ, L.RegAt x u := by
  obtain ⟨u, hu⟩ := L.trivialization x
  refine ⟨u, (hu.self_of_nhds u).mpr ?_⟩
  rw [Units.inv_mul]
  exact R.regAt_one x

theorem RegAt.left_mul (hs : L.RegAt x s) (ht : R.RegAt x t) :
    L.RegAt x (t * s) := by
  obtain ⟨u, hu⟩ := L.trivialization x
  apply (hu.self_of_nhds _).mpr
  rw [mul_left_comm]
  exact ht.mul ((hu.self_of_nhds _).mp hs)

theorem isUnit_apply (u : R.Rawˣ) (x : X) : IsUnit (u.val x) :=
  u.isUnit.map (Pi.evalRingHom R x)

theorem RegAt.mul_frame_iff (hu : L.RegAt x u) :
    L.RegAt x (s * u.val) ↔ R.RegAt x s :=
  ⟨Sheets.regAt_reflect (f := fun y z => z * u.val y) (fun _ => hu.left_mul)
    (Eventually.of_forall fun y => (isUnit_apply u y).isRegular.right),
    hu.left_mul⟩

theorem RegAt.frame_iff (hu : L.RegAt x u) :
    L.RegAt x s ↔ R.RegAt x (↑(u⁻¹) * s) := by
  rw [← hu.mul_frame_iff, mul_comm _ u.val, Units.mul_inv_cancel_left]

theorem RegAt.eventually (h : L.RegAt x s) : ∀ᶠ y in 𝓝 x, L.RegAt y s :=
  Sheets.RegAt.eventually h

theorem RegAt.congr (h : L.RegAt x s) (e : ∀ᶠ y in 𝓝 x, s y = t y) :
    L.RegAt x t :=
  Sheets.RegAt.congr h e

@[ext]
theorem ext (h : ∀ x s, L.RegAt x s ↔ M.RegAt x s) : L = M := by
  have : L.sheets = M.sheets := Sheets.eq_of_regAt h
  cases L; cases M; exact (LineBundle.mk.injEq ..).mpr this

theorem ext_frame (h : ∀ x, ∃ u : R.Rawˣ, L.RegAt x u ∧ M.RegAt x u) : L = M :=
  ext fun x _ =>
    let ⟨_, h₁, h₂⟩ := h x
    h₁.frame_iff.trans h₂.frame_iff.symm

@[simp] theorem regAt_zero (L : LineBundle R) (x : X) : L.RegAt x 0 := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.frame_iff, mul_zero]
  exact R.regAt_zero x

theorem RegAt.add (hs : L.RegAt x s) (ht : L.RegAt x t) : L.RegAt x (s + t) := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.frame_iff, mul_add]
  exact (hu.frame_iff.mp hs).add (hu.frame_iff.mp ht)

theorem RegAt.neg (hs : L.RegAt x s) : L.RegAt x (-s) := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.frame_iff, mul_neg]
  exact (hu.frame_iff.mp hs).neg

instance instAdditiveStalkSheets (L : LineBundle R) : L.sheets.Additive where
  zero := Sheets.global_of_regAt (L.regAt_zero)
  add := Sheets.map₂_of_regAt fun _ _ _ => RegAt.add
  neg := Sheets.map_of_regAt fun _ _ => RegAt.neg

instance instHasSMulStalkSheetsSheets (L : LineBundle R) : R.sheets.HasSMul L.sheets where
  smul := Sheets.map₂_of_regAt fun _ _ _ h h' => RegAt.left_mul h' h

theorem RegAt.sub (hs : L.RegAt x s) (ht : L.RegAt x t) : L.RegAt x (s - t) :=
  Sheets.RegAt.sub hs ht

@[implicit_reducible]
def toMod (L : LineBundle R) : ModSh R where
  stalk := R
  sheets := L.sheets
  good_zero := L.sheets.good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := Sheets.Good.smul

@[simp] theorem toMod_regAt : L.toMod.RegAt x s ↔ L.RegAt x s := Iff.rfl
@[simp] theorem toMod_regOn : L.toMod.RegOn U s ↔ L.RegOn U s := Iff.rfl

instance instOne : One (LineBundle R) :=
  ⟨⟨R.sheets, fun _ => ⟨1, Eventually.of_forall fun _ _ => by
    rw [inv_one, Units.val_one, one_mul]⟩⟩⟩

@[simp] theorem toMod_one : (1 : LineBundle R).toMod = R.self := rfl
@[simp] theorem one_regAt : (1 : LineBundle R).RegAt x s ↔ R.RegAt x s := Iff.rfl
@[simp] theorem one_regOn : (1 : LineBundle R).RegOn U s ↔ R.RegOn U s := Iff.rfl

theorem regAt_one (R : RingSh (TopSite X)) (x : X) :
    (1 : LineBundle R).RegAt x 1 :=
  R.regAt_one x

/-- Local frames with regular transition functions define a line. -/
structure Atlas (R : RingSh (TopSite X)) where
  Frame (x : X) (u : R.Rawˣ) : Prop
  eventually {x : X} {u : R.Rawˣ} : Frame x u → ∀ᶠ y in 𝓝 x, Frame y u
  cover (x : X) : ∃ u, Frame x u
  compat {x : X} {u v : R.Rawˣ} : Frame x u → Frame x v → R.RegAt x (↑(u⁻¹) * v.val)

def atlas (L : LineBundle R) : Atlas R where
  Frame x u := L.RegAt x u
  eventually := RegAt.eventually
  cover := L.exists_frame
  compat hu hv := hu.frame_iff.mp hv

namespace Atlas

section

variable (a : Atlas R) (N : ModSh R)

def Twisted (x : X) (n : N.Raw) : Prop :=
  ∃ u, a.Frame x u ∧ N.RegAt x ((u⁻¹).val • n)

variable {a} {N}

theorem twisted_iff {n : N.Raw} (hu : a.Frame x u) :
    a.Twisted N x n ↔ N.RegAt x ((u⁻¹).val • n) := by
  refine ⟨?_, fun h => ⟨u, hu, h⟩⟩
  rintro ⟨v, hv, h⟩
  have := (a.compat hu hv).smul h
  rwa [← mul_smul, mul_assoc, Units.mul_inv, mul_one] at this

variable (a) (N)

def twistData : ModSh.GermData R N where
  RegAt := a.Twisted N
  congr h e := by
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu, h.congr (e.mono fun y hy =>
      congrArg (fun z : N y => (u⁻¹).val y • z) hy)⟩
  eventually h := by
    obtain ⟨u, hu, h⟩ := h
    filter_upwards [a.eventually hu, h.eventually] with _ h₁ h₂ using ⟨u, h₁, h₂⟩
  exists_regAt {x} z := by
    obtain ⟨u, hu⟩ := a.cover x
    obtain ⟨w, hw⟩ := MulAction.surjective (isUnit_apply u x).unit z
    obtain ⟨n, hn, rfl⟩ := N.exists_regAt w
    exact ⟨u.val • n, ⟨u, hu, by rwa [← mul_smul, Units.inv_mul, one_smul]⟩, hw⟩
  local_eq h h' e := by
    obtain ⟨u, hu, h⟩ := h
    exact (h.eventuallyEq ((twisted_iff hu).mp h')
      (by rw [Pi.smul_apply', Pi.smul_apply', e])).mono fun y hy =>
        MulAction.injective (isUnit_apply (u⁻¹) y).unit hy
  zero {x} := by
    obtain ⟨u, hu⟩ := a.cover x
    exact ⟨u, hu, by rw [smul_zero]; apply N.regAt_zero⟩
  add h h' := by
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu, by rw [smul_add]; exact h.add ((twisted_iff hu).mp h')⟩
  neg h := by
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu, by rw [smul_neg]; exact h.neg⟩
  smul h h' := by
    obtain ⟨u, hu, h'⟩ := h'
    exact ⟨u, hu, by rw [smul_comm]; exact h.smul h'⟩

theorem twistData_iff (hu : a.Frame x u) {n : N.Raw} :
    (a.twistData N).sheets.RegAt x n ↔ N.RegAt x ((u⁻¹).val • n) :=
  (a.twistData N).regAt_sheets.trans (twisted_iff hu)

end

/-- Line bundle constructed from local frames. -/
def line (a : Atlas R) : LineBundle R where
  sheets := (a.twistData R.self).sheets
  trivialization x := by
    obtain ⟨u, hu⟩ := a.cover x
    exact ⟨u, (a.eventually hu).mono fun _ hy _ => a.twistData_iff R.self hy⟩

theorem regAt_line (a : Atlas R) (h : a.Frame x u) : a.line.RegAt x u := by
  refine (a.twistData_iff R.self h).mpr ?_
  change R.RegAt _ (↑(u⁻¹) * u.val)
  rw [Units.inv_mul]
  exact R.regAt_one x

end Atlas

end LineBundle

/-- Twist of a module by a line bundle. -/
abbrev ModSh.twist (M : ModSh R) (L : LineBundle R) : ModSh R :=
  { (L.atlas.twistData M).modSh with
    stalk := M
    instAddCommGroup := M.instAddCommGroup
    instModule := M.instModule }

namespace LineBundle

variable {L M : LineBundle R} {s t : R.Raw} {u v : R.Rawˣ} {x : X} {U : Set X}

theorem RegAt.twist_iff (hu : L.RegAt x u) {N : ModSh R} {n : N.Raw} :
    (N.twist L).RegAt x n ↔ N.RegAt x ((u⁻¹).val • n) :=
  L.atlas.twistData_iff N hu

instance instMul : Mul (LineBundle R) :=
  ⟨fun L M => {
    sheets := (M.toMod.twist L).sheets
    trivialization x := by
      obtain ⟨u, hu⟩ := L.exists_frame x
      obtain ⟨v, hv⟩ := M.exists_frame x
      refine ⟨u * v, ?_⟩
      filter_upwards [hu.eventually, hv.eventually] with y hy hy' s
      rw [mul_inv_rev, Units.val_mul, mul_assoc]
      exact (hy.twist_iff (N := M.toMod)).trans hy'.frame_iff
  }⟩

theorem RegAt.line_mul_iff (hu : L.RegAt x u) :
    (L * M).RegAt x s ↔ M.RegAt x (↑(u⁻¹) * s) :=
  hu.twist_iff (N := M.toMod)

theorem RegAt.mul (hs : L.RegAt x s) (ht : M.RegAt x t) :
    (L * M).RegAt x (s * t) := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.line_mul_iff, ← mul_assoc]
  exact ht.left_mul (hu.frame_iff.mp hs)

def invAtlas (L : LineBundle R) : Atlas R where
  Frame x u := L.RegAt x ↑(u⁻¹)
  eventually := RegAt.eventually
  cover x := by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨u⁻¹, by rwa [inv_inv]⟩
  compat hu hv := by
    have := hv.frame_iff.mp hu
    rwa [inv_inv, mul_comm] at this

instance instInv : Inv (LineBundle R) := ⟨fun L => L.invAtlas.line⟩

theorem RegAt.inv (hu : L.RegAt x u) :
    (L⁻¹).RegAt x ↑(u⁻¹) :=
  L.invAtlas.regAt_line (show L.RegAt x ↑(u⁻¹⁻¹) by rwa [inv_inv])

instance instCommGroup : CommGroup (LineBundle R) where
  mul_assoc L M N := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    obtain ⟨v, hv⟩ := M.exists_frame x
    obtain ⟨w, hw⟩ := N.exists_frame x
    exact ⟨u * v * w, (hu.mul hv).mul hw, by rw [mul_assoc u]; exact hu.mul (hv.mul hw)⟩
  mul_comm L M := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    obtain ⟨v, hv⟩ := M.exists_frame x
    exact ⟨u * v, hu.mul hv, by rw [mul_comm u]; exact hv.mul hu⟩
  one_mul L := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨u, by simpa only [one_mul] using (regAt_one R x).mul hu, hu⟩
  mul_one L := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨u, by simpa only [mul_one] using hu.mul (regAt_one R x), hu⟩
  inv_mul_cancel L := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨1, by simpa only [Units.inv_mul, Units.val_one] using hu.inv.mul hu, regAt_one R x⟩

theorem RegAt.exists_inv (hs : L.RegAt x s) (h : IsUnit (s x)) :
    ∃ t, (L⁻¹).RegAt x t ∧ ∀ᶠ y in 𝓝 x, s y * t y = 1 := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨t, ht, rfl⟩ := (L⁻¹).sheets.exists_regAt v
  have := hs.mul ht
  rw [mul_inv_cancel] at this
  exact ⟨t, ht, this.eventuallyEq (regAt_one R x) hv⟩

theorem RegAt.eventually_isUnit (hs : L.RegAt x s) (h : IsUnit (s x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (s y) :=
  let ⟨_, _, e⟩ := hs.exists_inv h
  e.mono fun _ hy => isUnit_iff_exists_inv.mpr ⟨_, hy⟩

theorem RegAt.of_mul (h : (L * M).RegAt x (s * t)) (hs : L.RegAt x s)
    (hu : IsUnit (s x)) : M.RegAt x t := by
  obtain ⟨a, ha, e⟩ := hs.exists_inv hu
  have := ha.mul h
  rw [inv_mul_cancel_left] at this
  exact this.congr (e.mono fun y hy => by
    rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, mul_comm _ (s y), hy, one_mul])

section unitize

variable {ι : Type*} {A : ι → Type*} [∀ i, Monoid (A i)]

open Classical in
/-- Modify a family to be pointwise a unit, keeping values where already a unit. -/
def unitize (f : ∀ i, A i) : (∀ i, A i)ˣ :=
  (show IsUnit (fun i => if IsUnit (f i) then f i else 1) from
    Pi.isUnit_iff.mpr <| by
      intro i
      split
      · assumption
      · exact isUnit_one).unit

open Classical in
theorem unitize_apply {f : ∀ i, A i} {i} (h : IsUnit (f i)) :
    (unitize f).val i = f i :=
  ite_eq_left h

end unitize

@[simp] theorem regOn_zero (L : LineBundle R) (U : Set X) : L.RegOn U 0 :=
  fun x _ => L.regAt_zero x

@[simp] theorem reg_zero (L : LineBundle R) : L.Reg 0 :=
  fun x => L.regAt_zero x

theorem Reg.sub (hs : L.Reg s) (ht : L.Reg t) :
    L.Reg (s - t) :=
  fun x => (hs x).sub (ht x)

theorem Reg.mul (hs : L.Reg s) (ht : M.Reg t) :
    (L * M).Reg (s * t) :=
  fun x => (hs x).mul (ht x)

theorem Reg.regOn (hs : L.Reg s) (U : Set X) : L.RegOn U s :=
  fun x _ => hs x

@[simp] theorem regOn_univ : L.RegOn Set.univ s ↔ L.Reg s :=
  ⟨fun h x => h (Set.mem_univ x), fun h => h.regOn _⟩

@[simp] theorem sheets_regOn : L.sheets.RegOn U s ↔ L.RegOn U s := Iff.rfl

def principalAtlas (u : R.Rawˣ) : Atlas R where
  Frame _ v := u = v
  eventually h := Eventually.of_forall fun _ => h
  cover _ := ⟨u, rfl⟩
  compat := by
    rintro x _ _ rfl rfl
    rw [Units.inv_mul]
    exact R.regAt_one x

/-- Change of discontinuous framing by a unit.
`principal R u * L` is obtained from `L` via multiplication by `u`. -/
def principal (R : RingSh (TopSite X)) : R.Rawˣ →* LineBundle R where
  toFun u := (principalAtlas u).line
  map_one' := ext_frame fun x => ⟨1, Atlas.regAt_line _ rfl, regAt_one R x⟩
  map_mul' u v := ext_frame fun _ =>
    ⟨u * v, Atlas.regAt_line _ rfl,
      ((principalAtlas u).regAt_line rfl).mul ((principalAtlas v).regAt_line rfl)⟩

theorem reg_principal (R : RingSh (TopSite X)) (u : R.Rawˣ) : (principal R u).Reg u :=
  fun _ => (principalAtlas u).regAt_line rfl

@[simp]
theorem regAt_principal_mul :
    (principal R u * L).RegAt x (u.val * s) ↔ L.RegAt x s := by
  rw [(reg_principal R u x).line_mul_iff, Units.inv_mul_cancel_left]

@[simp]
theorem reg_principal_mul :
    (principal R u * L).Reg (u.val * s) ↔ L.Reg s :=
  forall_congr' fun _ => regAt_principal_mul

/-- The equivalence relation of being isomorphic as line bundles. -/
def Isomorphic (L M : LineBundle R) : Prop :=
  ∃ u, principal R u * L = M

namespace Isomorphic

@[refl]
theorem refl (L : LineBundle R) : L.Isomorphic L :=
  ⟨1, by rw [map_one, one_mul]⟩

@[symm]
theorem symm (h : L.Isomorphic M) : M.Isomorphic L := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u⁻¹, by rw [map_inv, inv_mul_cancel_left]⟩

end Isomorphic

end LineBundle

end
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_LinePull
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pullback of line bundles

The discontinuous framing model makes this strictly functorial.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open LineBundle Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)} {T : RingSh (TopSite Z)}
variable {f : C(X, Y)} {g : C(Y, Z)}
variable (φ : RingSh.Map (TopSite.map f) S R) (ψ : RingSh.Map (TopSite.map g) T S)
variable {x : X} {U : Set X} {L L' : LineBundle S}

namespace RingSh.Map

def lineAtlas (L : LineBundle S) : LineBundle.Atlas R where
  Frame x v := ∃ u : S.Rawˣ, L.RegAt (f x) u ∧ Units.map φ.rawMap.toMonoidHom u = v
  eventually := by
    rintro x _ ⟨u, hu, rfl⟩
    exact (f.continuous.continuousAt.eventually hu.eventually).mono fun _ h => ⟨u, h, rfl⟩
  cover x := by
    obtain ⟨u, hu⟩ := L.exists_frame (f x)
    exact ⟨_, u, hu, rfl⟩
  compat := by
    rintro x _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    have := φ.regAt (hu.frame_iff.mp hv)
    rw [← map_inv]
    rwa [map_mul] at this

theorem regAt_lineAtlas {s : S.Raw} (hs : L.RegAt (f x) s) :
    (φ.lineAtlas L).line.RegAt x (φ.rawMap s) := by
  obtain ⟨u, hu⟩ := L.exists_frame (f x)
  rw [((φ.lineAtlas L).regAt_line ⟨u, hu, rfl⟩).frame_iff, ← map_inv]
  have := φ.regAt (hu.frame_iff.mp hs)
  rwa [map_mul] at this

def lineMap : LineBundle S →* LineBundle R where
  toFun L := (φ.lineAtlas L).line
  map_one' := ext_frame fun x => ⟨1,
    by simpa only [map_one, Units.val_one] using φ.regAt_lineAtlas (LineBundle.regAt_one S (f x)),
    LineBundle.regAt_one R x⟩
  map_mul' L M := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame (f x)
    obtain ⟨v, hv⟩ := M.exists_frame (f x)
    exact ⟨Units.map φ.rawMap.toMonoidHom (u * v),
      φ.regAt_lineAtlas (hu.mul hv),
      by rw [map_mul]; exact (φ.regAt_lineAtlas hu).mul (φ.regAt_lineAtlas hv)⟩

theorem regAt_lineMap {s : S.Raw} (hs : L.RegAt (f x) s) :
    (φ.lineMap L).RegAt x (φ.rawMap s) :=
  φ.regAt_lineAtlas hs

theorem reg_lineMap {s : S.Raw} (hs : L.Reg s) :
    (φ.lineMap L).Reg (φ.rawMap s) :=
  fun x => φ.regAt_lineMap (hs (f x))

@[simp]
theorem topId_lineMap :
    (topId R).lineMap = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro L
  exact ext_frame fun x =>
    let ⟨u, hu⟩ := L.exists_frame x
    ⟨u, (topId R).regAt_lineMap hu, hu⟩

@[simp]
theorem topComp_lineMap :
    (φ.topComp ψ).lineMap = φ.lineMap.comp ψ.lineMap := by
  apply MonoidHom.ext
  intro L
  exact ext_frame fun x =>
    let ⟨u, hu⟩ := L.exists_frame (g (f x))
    ⟨Units.map (φ.topComp ψ).rawMap.toMonoidHom u,
      (φ.topComp ψ).regAt_lineMap hu, φ.regAt_lineMap (ψ.regAt_lineMap hu)⟩

/-- Pullback comparison map. On stalks it is the ring map, so identifies
the target with base change of the source. -/
def mapLine (L : LineBundle S) :
    ModSh.Map φ L.toMod (φ.lineMap L).toMod where
  stalk x := {
    toFun := φ x
    map_add' := map_add _
    map_smul' := fun _ _ => map_mul (φ x) _ _ }
  good := Sheets.map_pull_iff.mpr fun _ _ hs => φ.regAt_lineMap hs

@[simp] theorem mapLine_stalk_apply (L : LineBundle S) (x : X) (a : S (f x)) :
    φ.mapLine L x a = φ x a := rfl

@[simp] theorem mapLine_rawMap_apply (L : LineBundle S) (s : S.Raw) :
    (φ.mapLine L).rawMap s = φ.rawMap s := rfl

end RingSh.Map

namespace ModSh

variable {N : ModSh S} {M : ModSh R} {φ}

theorem MapRegOn.twist {u : ∀ x, N (f x) →ₛₗ[φ x] M x} (h : MapRegOn φ N M U u)
    (L : LineBundle S) :
    MapRegOn φ (N.twist L) (M.twist (φ.lineMap L)) U u := by
  intro x hx s hs
  obtain ⟨v, hv⟩ := L.exists_frame (f x)
  have hv' : (φ.lineMap L).RegAt x ↑(Units.map φ.rawMap.toMonoidHom v) := φ.regAt_lineMap hv
  rw [hv'.twist_iff, ← map_inv]
  exact (h hx (hv.twist_iff.mp hs)).congr (Eventually.of_forall fun y => (u y).map_smulₛₗ _ _)

def Map.twist (u : Map φ N M) (L : LineBundle S) :
    Map φ (N.twist L) (M.twist (φ.lineMap L)) where
  stalk := u.stalk
  good := Sheets.map_pull_iff.mpr fun x _ h =>
    (u.mapRegOn Set.univ).twist L (Set.mem_univ x) h

@[simp] theorem Map.twist_stalk (u : Map φ N M) (L : LineBundle S) (x : X) :
    u.twist L x = u x := rfl

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_UnitOpen
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Nonvanishing open for raw sections

`Scheme.unitOpen` is the interior of the set where the value is a unit.
This is useful also when the raw function is not regular but is, for
instance, a regular section of a line bundle.
-/

section

namespace AlgebraicGeometry.Scheme

noncomputable section
open CategoryTheory TopologicalSpace Filter Topology

universe u
variable (X : Scheme.{u}) {Y : Scheme.{u}}

variable {X} {x : X} {s : X.Raw} {U : X.Opens}

variable (X)

variable {X}

@[simp]
lemma unitOpen_rawOf (X : Scheme.{u}) (U : X.Opens) (a : Γ(X, U)) :
    X.unitOpen (X.rawOf U a) = X.basicOpen a := by
  apply le_antisymm
  · intro x hx
    have hu := isUnit_of_mem_unitOpen hx
    by_cases h : x ∈ U
    · rw [X.rawOf_apply a h] at hu
      exact (X.mem_basicOpen a x h).mpr hu
    · simp [rawOf, h] at hu
  · exact le_unitOpen.mpr fun x hx => by
      rw [X.rawOf_apply a (X.basicOpen_le a hx)]
      exact (X.mem_basicOpen a x _).mp hx

namespace Hom

variable (f : X ⟶ Y)

/-! Additional API for restriction along open immersions. -/

lemma bijective_mapOs [IsOpenImmersion f] (x : X) : Function.Bijective (f.mapOs x) :=
  ConcreteCategory.bijective_of_isIso (f.stalkMap x)

end Hom

end

end AlgebraicGeometry.Scheme
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_LineScheme
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line bundles on schemes

Use `L : X.Line`. All the `OAI.NumberTheory.Transcendence.LineBundle` API applies.
In particular, `L.RegAt x s`, `L.RegOn U s`, `L.Reg s` predicate
regularity of `s : X.Raw` as a section of `L`.

* `f.lineMap` is pullback, affine or otherwise; `h.pull` on proofs of regularity.
* `L.Isomorphic M` means `∃ u : X.Rawˣ, X.principalLine u * L = M`;
  multiplication by such a `u` is the isomorphism from `L` to `M`.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory AlgebraicGeometry

variable {X Y Z : Scheme.{0}}

namespace AlgebraicGeometry.Scheme

abbrev Line (X : Scheme.{0}) := LineBundle X.𝒪

/-- Synonym to make the `X.Raw` type explicit. -/
abbrev principalLine (X : Scheme.{0}) : X.Rawˣ →* X.Line :=
  LineBundle.principal X.𝒪

theorem RegAt.line {x : X} {s : X.Raw} (h : X.RegAt x s) : (1 : X.Line).RegAt x s :=
  h.to𝒪

namespace Hom

def lineMap (f : X ⟶ Y) : Y.Line →* X.Line :=
  f.map𝒪.lineMap

@[simp]
theorem id_lineMap (X : Scheme.{0}) :
    (𝟙 X : X ⟶ X).lineMap = MonoidHom.id _ :=
  (congrArg RingSh.Map.lineMap (map𝒪_id (X := X))).trans
    (RingSh.Map.topId_lineMap (R := X.𝒪))

@[simp]
theorem comp_lineMap (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).lineMap = f.lineMap.comp g.lineMap :=
  (congrArg RingSh.Map.lineMap (f.map𝒪_comp g)).trans
    (RingSh.Map.topComp_lineMap f.map𝒪 g.map𝒪)

end Hom

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle

section

variable {L M : X.Line} {s t : X.Raw} {u : X.Rawˣ} {x : X} {U : Set X}

theorem RegAt.frame_iff' (hu : L.RegAt x u.val) :
    L.RegAt x s ↔ X.RegAt x (↑(u⁻¹) * s) :=
  hu.frame_iff.trans X.regAt_𝒪

theorem RegOn.frame_iff' (hu : L.RegOn U u.val) :
    L.RegOn U s ↔ X.RegOn U (↑(u⁻¹) * s) :=
  ⟨fun h _ hx => (hu hx).frame_iff'.mp (h hx),
    fun h _ hx => (hu hx).frame_iff'.mpr (h _ hx)⟩

@[simp] theorem reg_principalLine_mul :
    (X.principalLine u * L).Reg (u.val * s) ↔ L.Reg s :=
  reg_principal_mul

theorem exists_frame' (L : X.Line) (x : X) :
    ∃ u : X.Rawˣ, L.RegAt x u.val :=
  L.exists_frame x

theorem RegAt.mem_unitOpen (h : L.RegAt x s) : x ∈ X.unitOpen s ↔ IsUnit (s x) :=
  ⟨Scheme.isUnit_of_mem_unitOpen,
    fun hu => Scheme.mem_unitOpen.mpr (h.eventually_isUnit hu)⟩

theorem Reg.mem_unitOpen (h : L.Reg s) : x ∈ X.unitOpen s ↔ IsUnit (s x) :=
  (h x).mem_unitOpen

end

section

variable (f : X ⟶ Y) {L M : Y.Line} {s : Y.Raw} {U : Set Y}

theorem Reg.pull (h : L.Reg s) : (f.lineMap L).Reg (f.rawMap s) :=
  f.map𝒪.reg_lineMap h

theorem Reg.preimage_unitOpen (h : L.Reg s) :
    f ⁻¹ᵁ Y.unitOpen s = X.unitOpen (f.rawMap s) := by
  ext x
  change f x ∈ Y.unitOpen s ↔ x ∈ X.unitOpen (f.rawMap s)
  rw [h.mem_unitOpen, (h.pull f).mem_unitOpen, f.isUnit_rawMap]

end

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Ideal_Line
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective Cartier ideals to line bundles -/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {L M : LineBundle R} {x : X} {s t : R.Raw}

/-- Regularity against a non-zero-divisor section. -/
lemma RegAt.div (hs : L.RegAt x s) (hr : ∀ᶠ y in 𝓝 x, s y ∈ (R y)⁰)
    (ht : (L * M).RegAt x (s * t)) : M.RegAt x t :=
  M.sheets.regAt_reflect (b := (L * M).sheets) (f := fun y a ↦ s y * a)
    (fun _ h ↦ hs.mul h)
    (hr.mono fun _ h _ _ e ↦ (mul_cancel_left_mem_nonZeroDivisors h).mp e) ht

lemma Reg.div (hs : L.Reg s) (hr : ∀ x, s x ∈ (R x)⁰)
    (ht : (L * M).Reg (s * t)) : M.Reg t :=
  fun x ↦ (hs x).div (Eventually.of_forall hr) (ht x)

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.Scheme.IdealSheafData

open OAI.NumberTheory.Transcendence LineBundle

variable {X : Scheme.{0}} {I : X.IdealSheafData}

namespace IsCartier

variable {e : X.Raw}

lemma cover (h : I.IsCartier) (he : ∀ x, I.stalk x = Ideal.span {e x})
    (x : X) : ∃ u : X.Rawˣ, X.RegAt x (↑(u⁻¹) * e) := by
  obtain ⟨s,hs,hs'⟩ := h.exists_span x
  have ex (y : X) : ∃ a, IsUnit a ∧
      (I.stalk y = Ideal.span {s y} → a * e y = s y) := by
    by_cases hy : I.stalk y = Ideal.span {s y}
    · obtain ⟨a,ha,ea⟩ := exists_unit_of_span_eq
        ((h.principal y).of_le_span (he y).le) ((he y).symm.trans hy)
      exact ⟨a,ha,fun _ ↦ ea⟩

    · exact ⟨1,isUnit_one,fun h' ↦ False.elim (hy h')⟩
  choose a ha ea using ex
  have hu : IsUnit a := Pi.isUnit_iff.mpr ha
  refine ⟨hu.unit⁻¹,?_⟩
  rw [inv_inv]
  exact hs.congr (hs'.mono fun y hy ↦ (ea y hy.1).symm)

lemma compat {x : X} {u v : X.Rawˣ} (hr : ∀ y, e y ∈ (X.Os y)⁰)
    (hu : X.RegAt x (↑(u⁻¹) * e)) (hv : X.RegAt x (↑(v⁻¹) * e)) :
    (1 : X.Line).RegAt x ((u⁻¹).val * v.val) := by
  refine hv.line.div (Eventually.of_forall fun y ↦
    mul_mem (isUnit_apply _ _).mem_nonZeroDivisors (hr y)) ?_
  rw [one_mul]
  have eq : ↑(v⁻¹) * e * (↑(u⁻¹) * v.val) = ↑(u⁻¹) * e := by
    calc
      _ = ↑(u⁻¹) * (v.val * (↑(v⁻¹) * e)) := by ac_rfl
      _ = _ := by rw [Units.mul_inv_cancel_left]
  exact eq.symm ▸ hu.line

lemma exists_line_reg (h : I.IsCartier) (he : ∀ x, I.stalk x = Ideal.span {e x}) :
    ∃ L : X.Line, L.Reg e := by
  let a : Atlas X.𝒪 :=
    { Frame := fun x (u : X.Rawˣ) ↦ X.RegAt x ((u⁻¹).val * e)
      cover := cover h he
      eventually := fun hx ↦ hx.eventually
      compat := fun hu hv ↦ compat
        (fun y ↦ (h.principal y).of_le_span (he y).le) hu hv }
  refine ⟨a.line,fun x ↦ ?_⟩
  obtain ⟨u,hu⟩ := a.cover x
  exact (a.regAt_line hu).frame_iff'.mpr hu

lemma exists_line (h : I.IsCartier) :
    ∃ (L : X.Line) (e : X.Raw), L.Reg e ∧ ∀ x, I.stalk x = Ideal.span {e x} := by
  choose e hr he using h.exists_stalk
  obtain ⟨L,hL⟩ := h.exists_line_reg he
  exact ⟨L,e,hL,he⟩

end IsCartier

lemma fgAt_span_line {L : X.Line} {e : X.Raw} {x : X} (h : L.RegAt x e) :
    FGAt x (fun y ↦ Ideal.span {e y}) := by
  obtain ⟨u,hu⟩ := L.exists_frame' x
  refine (fgAt_span_singleton (hu.frame_iff'.mp h)).congr
    (Eventually.of_forall fun y ↦ ?_)
  exact Ideal.span_singleton_mul_left_unit (Pi.isUnit_iff.mp (u⁻¹).isUnit y) (e y)

lemma exists_ideal_line {L : X.Line} {e : X.Raw} (h : L.Reg e) :
    ∃ I : X.IdealSheafData, ∀ x, I.stalk x = Ideal.span {e x} :=
  ⟨ofStalk _ (fun x ↦ (fgAt_span_line (h x)).qcAt), fun _ ↦ by rw [stalk_ofStalk]⟩

lemma fg_line {L : X.Line} {e : X.Raw} (h : L.Reg e)
    (he : ∀ x, I.stalk x = Ideal.span {e x}) : I.FG := by
  rw [fg_iff, funext he]
  exact fun x ↦ fgAt_span_line (h x)

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Tautological
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# O(1) on projective space, and the universal property

* `PSpace.O1`, `PSpace.X`: the tautological quotient and its sections.
* `PSpace.HasCoords f s`: a morphism `f : T ⟶ PSpace ι` has homogeneous coordinates
  `s : ι → T.Raw`, meaning these agree with the pullbacks of `PSpace.X` up to scalar.
  This predicate does *not* mention the line bundle. It implies existence of a unique
  `L : T.Line` such that all the `s` are regular as sections of `L`; then `L` is
  isomorphic to the pullback of O(1).
* For `h : L.Generates s` we have `h.hom` with `h.hasCoords`; this is the unique
  morphism with these coordinates.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {T T' : Scheme.{0}} {ι κ : Type} {L M : T.Line} {s t : ι → T.Raw}

namespace OAI.NumberTheory.Transcendence.LineBundle

section

variable {σ τ : Type*}

/-- A family of generating global sections. -/
structure Generates (L : T.Line) (s : σ → T.Raw) : Prop where
  reg (i : σ) : L.Reg (s i)
  exists_isUnit (x : T) : ∃ i, IsUnit (s i x)

namespace Generates

variable {v : σ → T.Raw}

theorem exists_mem_unitOpen (h : L.Generates v) (x : T) :
    ∃ i, x ∈ T.unitOpen (v i) :=
  let ⟨i, hi⟩ := h.exists_isUnit x
  ⟨i, (h.reg i).mem_unitOpen.mpr hi⟩

theorem iSup_unitOpen (h : L.Generates v) :
    ⨆ i, T.unitOpen (v i) = ⊤ :=
  top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (h.exists_mem_unitOpen x)

theorem pull (h : L.Generates v) (p : T' ⟶ T) :
    (p.lineMap L).Generates (fun i => p.rawMap (v i)) :=
  ⟨fun i => (h.reg i).pull p, fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit (p x)
    ⟨i, hi.map (p.mapOs x)⟩⟩

theorem mul (h : L.Generates v) {w : τ → T.Raw} (h' : M.Generates w) :
    (L * M).Generates (fun ij : σ × τ => v ij.1 * w ij.2) :=
  ⟨fun _ => (h.reg _).mul (h'.reg _), fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit x
    let ⟨j, hj⟩ := h'.exists_isUnit x
    ⟨(i, j), hi.mul hj⟩⟩

theorem scale (h : L.Generates v) (u : T.Rawˣ) :
    (T.principalLine u * L).Generates (fun i => u.val * v i) :=
  ⟨fun i => reg_principalLine_mul.mpr (h.reg i), fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit x
    ⟨i, (Pi.isUnit_iff.mp u.isUnit x).mul hi⟩⟩

end Generates
end
end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.PSpace

open LineBundle

/-- The standard coordinate sections of O(1). To give them as Raw sections,
we need an identification on each stalk; we use an arbitrary standard chart
containing the point. -/
def X (i : ι) : (PSpace ι).Raw :=
  fun x => (PSpace ι).germOs _ x (exists_mem_chart x).choose_spec (ratio _ i)

theorem isUnit_X (i : ι) (x : PSpace ι) :
    IsUnit (X i x) ↔ x ∈ chart i :=
  isUnit_germ_ratio ..

theorem X_mul_ratio (i j : ι) (x : PSpace ι) (hi : x ∈ chart i) :
    X i x * (PSpace ι).germOs _ x hi (ratio i j) = X j x :=
  germ_ratio_mul ..

theorem unitize_X {i : ι} {x : PSpace ι} (hi : x ∈ chart i) :
    (unitize (X i)).val x = X i x :=
  unitize_apply ((isUnit_X i x).mpr hi)

theorem regAt_ratio_X (i j : ι) (x : PSpace ι) (hi : x ∈ chart i) :
    (PSpace ι).RegAt x (↑(unitize (X i))⁻¹ * X j) := by
  refine ⟨_, hi, ratio i j, fun y hy => ?_⟩
  rw [Pi.mul_apply, ← X_mul_ratio i j y hy, ← mul_assoc]
  have h : ((unitize (X i))⁻¹).val y * X i y = 1 := by
    simpa only [Pi.mul_apply, Pi.one_apply, unitize_X hy] using
      congrFun (unitize (X i)).inv_mul y
  rw [h, one_mul]

def Xatlas (ι : Type) : LineBundle.Atlas (PSpace ι).𝒪 where
  Frame x u := ∃ i, x ∈ chart i ∧ u = unitize (X i)
  eventually := by
    rintro _ _ ⟨i, hi, rfl⟩
    filter_upwards [(chart i).isOpen.mem_nhds hi] with _ hy using ⟨i, hy, rfl⟩
  cover x :=
    let ⟨i, hi⟩ := exists_mem_chart x
    ⟨_, i, hi, rfl⟩
  compat := by
    rintro x _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    apply Scheme.RegAt.to𝒪
    apply (regAt_ratio_X i j x hi).congr
    filter_upwards [(chart j).isOpen.mem_nhds hj] with y hy
    rw [Pi.mul_apply, Pi.mul_apply, unitize_X hy]

/-- The tautological quotient line bundle. -/
def O1 (ι : Type) : (PSpace ι).Line := (Xatlas ι).line

theorem reg_X (i : ι) : (O1 ι).Reg (X i) := by
  intro x
  obtain ⟨j, hj⟩ := exists_mem_chart x
  have h : (O1 ι).RegAt x (↑(unitize (X j)) : (PSpace ι).Raw) :=
    (Xatlas ι).regAt_line ⟨j, hj, rfl⟩
  exact h.frame_iff'.mpr (regAt_ratio_X j i x hj)

@[simp]
theorem unitOpen_X (i : ι) : (PSpace ι).unitOpen (X i) = chart i := by
  refine SetLike.ext fun x => ?_
  rw [(reg_X i).mem_unitOpen, isUnit_X]

theorem generates_X (ι : Type) : (O1 ι).Generates X where
  reg := reg_X
  exists_isUnit x := by
    simp only [isUnit_X]
    exact exists_mem_chart x

theorem generates_pull_X (f : T ⟶ PSpace ι) :
    (f.lineMap (O1 ι)).Generates (fun i => f.rawMap (X i)) :=
  (generates_X ι).pull f

/-- Homogeneous coordinates for a morphism. -/
@[expose]
def HasCoords (f : T ⟶ PSpace ι) (s : ι → T.Raw) : Prop :=
  ∃ u : T.Rawˣ, ∀ i, u.val * f.rawMap (X i) = s i

theorem hasCoords_pull_X (f : T ⟶ PSpace ι) :
    HasCoords f (fun i => f.rawMap (X i)) :=
  ⟨1, fun i => by rw [Units.val_one, one_mul]⟩

variable {f g : T ⟶ PSpace ι}

namespace HasCoords

/-- The scalar in the definition of `HasCoords`, unique. -/
def unit (h : HasCoords f s) : T.Rawˣ := h.choose

theorem unit_mul (h : HasCoords f s) (i : ι) :
    h.unit.val * f.rawMap (X i) = s i :=
  h.choose_spec i

/-- The line bundle of the sections. -/
@[expose]
def line (h : HasCoords f s) : T.Line :=
  T.principalLine h.unit * f.lineMap (O1 ι)

theorem generates (h : HasCoords f s) : h.line.Generates s := by
  have := (generates_pull_X f).scale h.unit
  simp_rw [unit_mul] at this
  exact this

theorem exists_isUnit (h : HasCoords f s) (x : T) : ∃ i, IsUnit (s i x) :=
  h.generates.exists_isUnit x

theorem preimage_chart (h : HasCoords f s) (i : ι) :
    f ⁻¹ᵁ chart i = T.unitOpen (s i) := by
  rw [← unitOpen_X, (reg_X i).preimage_unitOpen, ← h.unit_mul, T.unitOpen_mul,
    T.unitOpen_coe_unit, top_inf_eq]

theorem mul_germ_ratio (h : HasCoords f s) (i j : ι) (x : T) (hx : f x ∈ chart i) :
    s i x * f.mapOs x ((PSpace ι).germOs _ _ hx (ratio i j)) = s j x := by
  rw [← h.unit_mul i, ← h.unit_mul j, Pi.mul_apply, Pi.mul_apply, f.rawMap_apply,
    f.rawMap_apply, mul_assoc, ← map_mul, X_mul_ratio]

theorem mul_app_ratio (h : HasCoords f s) (i j : ι) (x : T) (hx : f x ∈ chart i) :
    s i x * T.germOs _ x hx (f.app _ (ratio i j)) = s j x := by
  rw [← f.mapOs_germOs]
  exact h.mul_germ_ratio ..

theorem mul_appLE_ratio (h : HasCoords f s) (i j : ι) {U : T.Opens}
    (hU : U ≤ f ⁻¹ᵁ chart i) (x : T) (hx : x ∈ U) :
    s i x * T.germOs U x hx (f.appLE _ _ hU (ratio i j)) = s j x := by
  exact (congrArg (s i x * ·) (T.germOs_res (homOfLE hU) x hx _)).trans
    (h.mul_app_ratio i j x _)

theorem comp (h : HasCoords f s) (p : T' ⟶ T) :
    HasCoords (p ≫ f) (fun i => p.rawMap (s i)) :=
  ⟨Units.map p.rawMap.toMonoidHom h.unit, fun i => by
    dsimp only
    rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, ← h.unit_mul i, map_mul]; rfl⟩

theorem scale (h : HasCoords f s) (u : T.Rawˣ) :
    HasCoords f (fun i => u.val * s i) :=
  ⟨u * h.unit, fun i => by rw [Units.val_mul, mul_assoc, h.unit_mul]⟩

theorem scale_of (h : HasCoords f s) (u : T.Rawˣ)
    (hu : ∀ i, u.val * s i = t i) : HasCoords f t := by
  rw [← funext hu]
  exact h.scale u

theorem exists_scale (hs : HasCoords f s) (ht : HasCoords f t) :
    ∃ u : T.Rawˣ, ∀ i, u.val * s i = t i :=
  ⟨ht.unit * hs.unit⁻¹, fun i => by
    rw [Units.val_mul, mul_assoc, ← hs.unit_mul i, Units.inv_mul_cancel_left, ht.unit_mul]⟩

theorem cross (hs : HasCoords f s) (ht : HasCoords f t) (i j : ι) :
    s i * t j = s j * t i := by
  obtain ⟨_, hu⟩ := hs.exists_scale ht
  rw [← hu, ← hu]
  ac_rfl

theorem of_cross (hs : HasCoords f s) (ht : ∀ x : T, ∃ i, IsUnit (t i x))
    (h : ∀ i j, s i * t j = s j * t i) : HasCoords f t := by
  have (x : T) : ∃ a, ∀ i, a * s i x = t i x := by
    obtain ⟨j, hj⟩ := hs.exists_isUnit x
    obtain ⟨a, ha⟩ := MulAction.surjective hj.unit (t j x)
    change s j x * a = _ at ha
    refine ⟨a, fun i => hj.mul_right_inj.mp ?_⟩
    rw [← mul_assoc, ha, mul_comm]
    exact congrFun (h i j) x
  choose a ha using this
  have hu : IsUnit a := Pi.isUnit_iff.mpr fun x => by
    obtain ⟨i, hi⟩ := ht x
    rw [← ha] at hi
    exact isUnit_of_mul_isUnit_left hi
  exact hs.scale_of hu.unit (fun i => funext fun x => ha x i)

theorem unique_unit (hf : HasCoords f s) (hg : HasCoords g s) (i : ι)
    (hi : IsUnit (s i)) : f = g := by
  have hf' : ⊤ ≤ f ⁻¹ᵁ chart i := by
    rw [hf.preimage_chart, Scheme.unitOpen_eq_top.mpr hi]
  have hg' : ⊤ ≤ g ⁻¹ᵁ chart i := by
    rw [hg.preimage_chart, Scheme.unitOpen_eq_top.mpr hi]
  apply hom_ext_chart i hf' hg'
  intro j _
  apply T.germOs_ext
  intro x hx
  exact (Pi.isUnit_iff.mp hi x).mul_right_inj.mp
    ((hf.mul_appLE_ratio i j hf' x hx).trans (hg.mul_appLE_ratio i j hg' x hx).symm)

theorem unitOpen_isUnit (v : T.Raw) :
    IsUnit ((T.unitOpen v).ι.rawMap v) :=
  Pi.isUnit_iff.mpr fun x =>
    (Scheme.isUnit_of_mem_unitOpen x.property).map ((T.unitOpen v).ι.mapOs x)

theorem unique (hf : HasCoords f s) (hg : HasCoords g s) : f = g := by
  refine Scheme.hom_ext_of_forall _ _ fun x => ?_
  obtain ⟨i, hi⟩ := hf.generates.exists_mem_unitOpen x
  exact ⟨_, hi, (hf.comp _).unique_unit (hg.comp _) i (unitOpen_isUnit _)⟩

theorem of_local (h : ∀ x : T, ∃ (Z : Scheme.{0}) (p : Z ⟶ T),
      IsOpenImmersion p ∧ x ∈ Set.range p ∧
      HasCoords (p ≫ f) (fun i => p.rawMap (s i))) :
    HasCoords f s := by
  apply (hasCoords_pull_X f).of_cross
  · intro x
    obtain ⟨_, p, _, ⟨y, rfl⟩, hp⟩ := h x
    obtain ⟨i, hi⟩ := hp.exists_isUnit y
    exact ⟨i, (p.isUnit_rawMap ..).mp hi⟩
  · intro i j
    funext x
    obtain ⟨_, p, _, ⟨y, rfl⟩, hp⟩ := h x
    apply (p.bijective_mapOs y).injective
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul]
    exact congrFun (((hasCoords_pull_X f).comp p).cross hp i j) y

theorem of_mul_appLE_ratio (i : ι) (hi : ⊤ ≤ f ⁻¹ᵁ chart i) (h : IsUnit (s i))
    (e : ∀ j, j ≠ i → ∀ x, s i x * T.germOs ⊤ x trivial (f.appLE _ _ hi (ratio i j)) = s j x) :
    HasCoords f s := by
  have hf := hasCoords_pull_X f
  have hu : IsUnit (f.rawMap (X i)) := Scheme.unitOpen_eq_top.mp (by
    rw [← hf.preimage_chart i]; exact top_le_iff.mp hi)
  let u := h.unit * hu.unit⁻¹
  have hui : u.val * f.rawMap (X i) = s i := by
    change (_ * _) * hu.unit.val = _
    rw [mul_assoc, Units.inv_mul, mul_one]
    rfl
  refine ⟨u, fun j => ?_⟩
  by_cases hj : j = i
  · rwa [hj]
  funext x
  rw [Pi.mul_apply, ← hf.mul_appLE_ratio i j hi x trivial, ← mul_assoc,
    ← Pi.mul_apply, hui, e j hj x]

end HasCoords

theorem exists_hom_unit (hs : ∀ i, L.Reg (s i)) (i : ι) (hi : IsUnit (s i)) :
    ∃ f : T ⟶ PSpace ι, HasCoords f s := by
  have h : L.Reg (↑hi.unit : T.Raw) := by simpa using hs i
  have h' (j : ι) : T.RegOn (⊤ : T.Opens) (↑(hi.unit⁻¹) * s j) :=
    (h.regOn _).frame_iff'.mp ((hs j).regOn _)
  obtain ⟨f, hf, e⟩ := exists_hom_chart i (fun j => (h' j).sectionOf)
  refine ⟨f, HasCoords.of_mul_appLE_ratio i hf hi (fun j hj x => ?_)⟩
  erw [e ⟨j, hj⟩, Scheme.RegOn.germOs_sectionOf]
  exact congrFun (Units.mul_inv_cancel_left hi.unit (s j)) x

open Limits in
theorem exists_hom_of_cover (𝒰 : T.OpenCover)
    (h : ∀ i, ∃ f : 𝒰.X i ⟶ PSpace ι, HasCoords f (fun j => (𝒰.f i).rawMap (s j))) :
    ∃ f : T ⟶ PSpace ι, HasCoords f s := by
  choose f hf using h
  have e (a b) : pullback.fst (𝒰.f a) (𝒰.f b) ≫ f a =
      pullback.snd (𝒰.f a) (𝒰.f b) ≫ f b := by
    have h₁ := (hf a).comp (pullback.fst (𝒰.f a) (𝒰.f b))
    have h₂ := (hf b).comp (pullback.snd (𝒰.f a) (𝒰.f b))
    simp only [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, pullback.condition] at h₁ h₂
    exact h₁.unique h₂
  refine ⟨𝒰.glueMorphisms f e, HasCoords.of_local fun x =>
    ⟨_, _, inferInstance, 𝒰.covers x, ?_⟩⟩
  rw [𝒰.ι_glueMorphisms]
  exact hf _

theorem exists_hom (h : L.Generates s) :
    ∃ f : T ⟶ PSpace ι, HasCoords f s := by
  let 𝒰 := T.openCoverOfIsOpenCover _ h.iSup_unitOpen
  exact exists_hom_of_cover 𝒰 fun i =>
    exists_hom_unit (h.pull (𝒰.f i)).reg i (HasCoords.unitOpen_isUnit _)

end AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.LineBundle.Generates

variable (h : L.Generates s)
include h

/-- The morphism associated to a family of generating sections. -/
def hom : T ⟶ PSpace ι := (PSpace.exists_hom h).choose

theorem hasCoords : PSpace.HasCoords h.hom s :=
  (PSpace.exists_hom h).choose_spec

@[simp] theorem pull_hom (p : T' ⟶ T) :
    (h.pull p).hom = p ≫ h.hom :=
  (h.pull p).hasCoords.unique (h.hasCoords.comp p)

@[simp] theorem scale_hom (u : T.Rawˣ) :
    (h.scale u).hom = h.hom :=
  (h.scale u).hasCoords.unique (h.hasCoords.scale u)

end OAI.NumberTheory.Transcendence.LineBundle.Generates

namespace AlgebraicGeometry.PSpace

@[simp] theorem generates_pull_X_hom (f : T ⟶ PSpace ι) :
    (generates_pull_X f).hom = f :=
  (generates_pull_X f).hasCoords.unique (hasCoords_pull_X f)

/-! ### Relative projective space -/

open Limits
variable (S : Scheme.{0})

/-- Relative O(1). -/
abbrev relO1 (ι : Type) : (S ⨯ PSpace ι).Line :=
  (prod.snd : S ⨯ PSpace ι ⟶ _).lineMap (O1 ι)

/-- Relative coordinate sections. -/
abbrev relX (i : ι) : (S ⨯ PSpace ι).Raw :=
  (prod.snd : S ⨯ PSpace ι ⟶ _).rawMap (X i)

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Blowup_Projection
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Projection to projective space from a blowup

When a family of sections generates an ideal that becomes effective Cartier,
the corresponding map to projective space exists on the blowup.

* `PSpace.Incidence`: cross-relations for sections (not necessarily generating)
* `IsBlowup.exists_incidence`
* `IsBlowup.originProjection` blowing up the origin of affine space
-/

section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

namespace AlgebraicGeometry

open Scheme IdealSheafData

variable {T T' : Scheme.{0}} {ι : Type}

namespace PSpace

/-- Incidence equations. -/
def Incidence (f : T ⟶ PSpace ι) (s : ι → T.Raw) : Prop :=
  ∀ i j, s i * f.rawMap (X j) = s j * f.rawMap (X i)

variable {f g : T ⟶ PSpace ι} {s t : ι → T.Raw}

lemma HasCoords.incidence (h : HasCoords f s) : Incidence f s :=
  h.cross (hasCoords_pull_X f)

namespace Incidence

lemma scale (h : Incidence f s) (a : T.Raw) :
    Incidence f (fun i ↦ a * s i) := fun i j ↦ by
  rw [mul_assoc, mul_assoc, h]

lemma comp (h : Incidence f s) (p : T' ⟶ T) :
    Incidence (p ≫ f) (fun i ↦ p.rawMap (s i)) := fun i j ↦ by
  rw [Hom.comp_rawMap, RingHom.comp_apply, RingHom.comp_apply, ← map_mul,
    ← map_mul, h]

lemma of_scale {a : T.Raw} (h : Incidence f s)
    (hr : ∀ x, a x ∈ (T.Os x)⁰) (e : ∀ i, a * t i = s i) :
    Incidence f t := by
  intro i j
  have hs := h i j
  rw [← e, ← e, mul_assoc, mul_assoc] at hs
  exact funext fun x ↦ (mul_cancel_left_mem_nonZeroDivisors (hr x)).mp (congrFun hs x)

lemma hasCoords (h : Incidence f s) (hu : ∀ x : T, ∃ i, IsUnit (s i x)) :
    HasCoords f s :=
  (hasCoords_pull_X f).of_cross hu fun i j ↦ by
    rw [mul_comm, h, mul_comm]

lemma exists_scale (h : Incidence f s) :
    ∃ a, ∀ i, a * f.rawMap (X i) = s i := by
  have ex (x : T) : ∃ b, ∀ i, b * f.rawMap (X i) x = s i x := by
    obtain ⟨j,hj⟩ := (hasCoords_pull_X f).exists_isUnit x
    obtain ⟨b,eb⟩ := show _ ∣ s j x from hj.dvd
    refine ⟨b, fun i ↦ hj.mul_right_inj.mp ?_⟩
    rw [← mul_assoc, ← eb, mul_comm _ (s i x)]
    exact congrFun (h j i) x
  choose a ea using ex
  exact ⟨a, fun i ↦ funext fun x ↦ ea x i⟩

lemma span_eq {a : T.Raw} (ea : ∀ i, a * f.rawMap (X i) = s i) (x : T) :
    Ideal.span (Set.range fun i ↦ s i x) = Ideal.span {a x} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    dsimp only
    rw [← ea]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
  · obtain ⟨i,hi⟩ := (hasCoords_pull_X f).exists_isUnit x
    rw [← Ideal.span_singleton_mul_right_unit hi (a x)]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨i,(congrFun (ea i) x).symm⟩)

lemma unique (h : Incidence f s) (h' : Incidence g s)
    (hc : ∀ x, PrincipalCartier (Ideal.span (Set.range fun j ↦ s j x))) :
    f = g := by
  obtain ⟨a,ea⟩ := h.exists_scale
  exact (hasCoords_pull_X f).unique
    ((h'.of_scale (fun x ↦ (hc x).of_le_span (span_eq ea x).le) ea).hasCoords
      (hasCoords_pull_X f).exists_isUnit)

end Incidence

lemma generates_of_span {L M : T.Line} {e : T.Raw} (he : L.Reg e)
    (hr : ∀ x, e x ∈ (T.Os x)⁰)
    (hs : ∀ i, (L * M).Reg (s i))
    (h : ∀ x, Ideal.span (Set.range fun i ↦ s i x) = Ideal.span {e x}) :
    ∃ t : ι → T.Raw, M.Generates t ∧ ∀ i, e * t i = s i := by
  have hd (i x) : e x ∣ s i x :=
    Ideal.mem_span_singleton.mp ((h x).le (Ideal.subset_span ⟨i,rfl⟩))
  choose t ht using hd
  have eq (i) : e * t i = s i := funext fun x ↦ (ht i x).symm
  refine ⟨t,⟨fun i ↦ he.div hr (by rw [eq]; exact hs i), fun x ↦ ?_⟩,eq⟩
  have pc : PrincipalCartier (Ideal.span {e x}) := ⟨_,hr x,rfl⟩
  obtain ⟨i,hi⟩ := pc.le_of_iSup (fun i ↦ Ideal.span {s i x})
    (by simpa only [Ideal.span_range_eq_iSup] using h x)
  rw [ht i x] at hi
  exact ⟨i,(span_le_mul_iff (hr x)).mp hi⟩

lemma exists_incidence {L : T.Line} {I : T.IdealSheafData}
    (hc : I.IsCartier) (hs : ∀ i, L.Reg (s i))
    (h : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) :
    ∃! f, Incidence f s := by
  obtain ⟨N,e,he,ee⟩ := hc.exists_line
  obtain ⟨t,ht,et⟩ := generates_of_span (M := N⁻¹ * L) he
    (fun x ↦ (hc.principal x).of_le_span (ee x).le) (by rwa [mul_inv_cancel_left])
    (fun x ↦ (h x).symm.trans (ee x))
  have hi : Incidence ht.hom s := by rw [← funext et]; exact ht.hasCoords.incidence.scale e
  exact ⟨_,hi,fun _ hg ↦ (hi.unique hg (fun x ↦ (h x) ▸ hc.principal x)).symm⟩

end PSpace

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Ideal_Colon
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ideal quotients -/

section
noncomputable section

open CategoryTheory
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} {x : X}

lemma Represents.quotBy {I J : IdealFamily X} {U : X.Opens} (hU : IsAffineOpen U)
    {A B : Ideal Γ(X, U)} (h : Represents I A) (h' : Represents J B) (hB : B.FG) :
    Represents (fun y ↦ (I y).quotBy (J y)) (A.quotBy B) := by
  intro y hy
  dsimp only
  rw [← h y hy, ← h' y hy]
  let := (X.germOs U y hy).toAlgebra
  have : IsLocalization (hU.primeIdealOf ⟨y,hy⟩).asIdeal.primeCompl (X.Os y) :=
    hU.isLocalization_stalk ⟨y,hy⟩
  exact IsLocalization.map_quotBy (hU.primeIdealOf ⟨y,hy⟩).asIdeal.primeCompl _ A hB

lemma QCAt.quotBy {I J : IdealFamily X} (h : QCAt x I) (h' : FGAt x J) :
    QCAt x (fun y ↦ (I y).quotBy (J y)) := by
  obtain ⟨U,hx,A,hA⟩ := h
  obtain ⟨V,hv,hv',B,hB,hr⟩ := h'.exists_affine_nhds (U.isOpen.eventually_mem hx)
  exact ⟨V,hv,_,(hA.res (homOfLE (fun y ↦ hv' y))).quotBy V.2 hr hB⟩

variable {I J K : X.IdealSheafData}

lemma stalk_quotBy_le (x : X) :
    (I.quotBy J).stalk x ≤ (I.stalk x).quotBy (J.stalk x) := by
  rw [quotBy, stalk_iSup]
  exact iSup_le fun K ↦ Ideal.le_quotBy_iff.mpr
    (by rw [← stalk_mul]; exact stalk_mono K.property x)

lemma le_quotBy_iff_stalk :
    K ≤ I.quotBy J ↔ ∀ x, K.stalk x ≤ (I.stalk x).quotBy (J.stalk x) := by
  refine ⟨fun h x ↦ (stalk_mono h x).trans (stalk_quotBy_le x), fun h ↦ ?_⟩

  have : K * J ≤ I := by simpa only [le_iff_stalk, stalk_mul, ← Ideal.le_quotBy_iff] using h
  exact le_iSup (fun K : {K // K * J ≤ I} ↦ K.val) ⟨K,this⟩

lemma le_quotBy_iff : K ≤ I.quotBy J ↔ K * J ≤ I := by
  rw [le_quotBy_iff_stalk, le_iff_stalk]
  simp only [Ideal.le_quotBy_iff, stalk_mul]

lemma quotBy_mul_le : I.quotBy J * J ≤ I :=
  le_quotBy_iff.mp le_rfl

lemma stalk_quotBy (I : X.IdealSheafData) (h : J.FG) (x : X) :
    (I.quotBy J).stalk x = (I.stalk x).quotBy (J.stalk x) := by
  have hh y := (I.qcAt_stalk y).quotBy (h.fgAt y)
  have le : ofStalk _ hh ≤ I.quotBy J := by rw [le_quotBy_iff_stalk, stalk_ofStalk]; intro; rfl
  have := stalk_mono le x
  rw [stalk_ofStalk] at this
  exact le_antisymm (stalk_quotBy_le x) this

lemma comap_quotBy_le {Y : Scheme.{u}} (I J : X.IdealSheafData) (f : Y ⟶ X) :
    (I.quotBy J).comap f ≤ (I.comap f).quotBy (J.comap f) := by
  rw [le_quotBy_iff, ← comap_mul]
  exact comap_mono f quotBy_mul_le

lemma IsCartier.bot_quotBy (h : I.IsCartier) : (⊥ : X.IdealSheafData).quotBy I = ⊥ :=
  ext_stalk fun x ↦ by
    obtain ⟨a,ha,e⟩ := h.exists_stalk x
    rw [stalk_quotBy _ h.fg, e, stalk_bot, Ideal.bot_quotBy_span_eq_bot]
    exact ha

lemma isCartier_of_bot_quotBy (hf : I.FG) (h : (⊥ : X.IdealSheafData).quotBy I = ⊥)
    (he : ∀ x, ∃ a, I.stalk x = Ideal.span {a}) : I.IsCartier where
  fg := hf
  exists_stalk x := by
    obtain ⟨a,e⟩ := he x
    refine ⟨a,?_,e⟩
    have := congrArg (stalk · x) h
    change stalk _ x = _ at this
    rwa [stalk_quotBy _ hf, stalk_bot, e, Ideal.bot_quotBy_span_eq_bot] at this

lemma isCartier_of_comap {Y : Scheme.{u}} (f : Y ⟶ X) (hd : f.ker = ⊥)
    (hc : (I.comap f).IsCartier) (hf : I.FG)
    (he : ∀ x, ∃ a, I.stalk x = Ideal.span {a}) : I.IsCartier := by
  refine isCartier_of_bot_quotBy hf ?_ he
  have := comap_quotBy_le ⊥ I f
  rwa [comap_bot, hc.bot_quotBy, le_bot_iff, comap_eq_bot_iff, hd, le_bot_iff] at this

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Blowup_Proper
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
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

namespace OAI.NumberTheory.Transcendence.LineBundle.Reg

variable {L : T.Line} {s t : T.Raw}

lemma zero_of_ker (h : L.Reg s) (p : U ⟶ T) (hp : p.ker = ⊥) (hs : p.rawMap s = 0) :
    s = 0 := by
  obtain ⟨I,e⟩ := Scheme.IdealSheafData.exists_ideal_line h
  have hi : I ≤ p.ker :=
    (p.le_ker_iff_stalk I).mpr fun x ↦ by
      rw [e, Ideal.span_le, Set.singleton_subset_iff]
      exact RingHom.mem_ker.mpr (congrFun hs x)
  have hb : I = ⊥ := le_bot_iff.mp (hi.trans hp.le)
  funext y
  have hy := (e y).symm
  rw [hb, Scheme.IdealSheafData.stalk_bot] at hy
  exact Ideal.span_singleton_eq_bot.mp hy

lemma eq_of_ker (h : L.Reg s) (ht : L.Reg t) (p : U ⟶ T)
    (hp : p.ker = ⊥) (e : p.rawMap s = p.rawMap t) : s = t :=
  sub_eq_zero.mp ((h.sub ht).zero_of_ker p hp (by rw [map_sub, e, sub_self]))

end OAI.NumberTheory.Transcendence.LineBundle.Reg

namespace AlgebraicGeometry

open Scheme IdealSheafData

variable {ι : Type}

namespace PSpace.Incidence

variable {L : T.Line} {s : ι → T.Raw} {f : T ⟶ PSpace ι}

lemma of_ker (p : U ⟶ T) (hp : p.ker = ⊥) (hs : ∀ i, L.Reg (s i))
    (h : Incidence (p ≫ f) (fun i ↦ p.rawMap (s i))) :
    Incidence f s := by
  intro i j
  refine ((hs i).mul ((reg_X j).pull f)).eq_of_ker ((hs j).mul ((reg_X i).pull f)) p hp ?_
  rw [map_mul, map_mul, ← RingHom.comp_apply _ _ (X j),
    ← RingHom.comp_apply _ _ (X i), ← Hom.comp_rawMap]
  exact h i j

lemma exists_reg_scale (h : Incidence f s) (hs : ∀ i, L.Reg (s i)) :
    ∃ a : T.Raw, (L / f.lineMap (O1 ι)).Reg a ∧ ∀ i, a * f.rawMap (X i) = s i := by
  obtain ⟨a,e⟩ := h.exists_scale
  refine ⟨a,fun x ↦ ?_,e⟩
  obtain ⟨i,hi⟩ := (hasCoords_pull_X f).exists_isUnit x
  apply OAI.NumberTheory.Transcendence.LineBundle.RegAt.of_mul _ (((reg_X i).pull f) x) hi
  rw [mul_div_cancel, mul_comm _ a, e]
  exact hs i x

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.span_mul
    (h : L.Generates s) (a : T.Raw) (x : T) :
    Ideal.span (Set.range fun i ↦ a x * s i x) = Ideal.span {a x} := by
  obtain ⟨i,hi⟩ := h.exists_isUnit x
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
  · rw [← Ideal.span_singleton_mul_right_unit hi (a x)]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨i,rfl⟩)

lemma isCartier (h : Incidence f s) (hs : ∀ i, L.Reg (s i))
    {I : T.IdealSheafData} (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (p : U ⟶ T) (hp : p.ker = ⊥) (hc : (I.comap p).IsCartier) :
    I.IsCartier := by
  obtain ⟨a,ha,ea⟩ := h.exists_reg_scale hs
  have e (x) : I.stalk x = Ideal.span {a x} := by
    simp_rw [he, ← ea]
    exact (generates_pull_X f).span_mul a x
  exact isCartier_of_comap p hp hc (fg_line ha e) (fun x ↦ ⟨_,e x⟩)

end PSpace.Incidence

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_BaseChange
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.instIsOpenImmersionOfAffine _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Base-changing projective and quasi-projective morphisms -/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {X Y S X' S' : Scheme.{0}}

variable (f : X ⟶ Y) (g : Y ⟶ S)

lemma IsQuasiProjective.comp_isImmersion [IsImmersion f] [QuasiCompact f]
    [h : IsQuasiProjective g] : IsQuasiProjective (f ≫ g) where
  embedding := by
    obtain ⟨ι, _, u, hu⟩ := h.embedding
    refine ⟨ι, ‹_›, f ≫ u, ?_⟩
    rw [← prod.comp_lift]
    infer_instance
  quasiCompact :=
    letI := h.quasiCompact
    inferInstance

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Ample
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ample line bundles

Ample and globally generated are absolute notions; very ample is relative
to a base, and uses an immersion into a **finite trivial** projective space.

Basic properties, such as the characterization of ample: some power is the
pullback of O(1) by an **affine** morphism to projective space (in particular
X is separated). We also include the characterization of quasi-affineness by
ampleness of the trivial bundle.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence TopologicalSpace

variable {X Y Z S : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle

/-- A line bundle is ample if the scheme is quasi-compact and can be covered
by affine opens cut out by sections of positive powers. -/
structure IsAmple (L : X.Line) : Prop where
  compactSpace : CompactSpace X
  exists_affine (x : X) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw,
      (L ^ n).Reg s ∧ IsUnit (s x) ∧ IsAffineOpen (X.unitOpen s)

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.PSpace

variable (ι : Type) [Finite ι]

instance compactSpace_absolute : CompactSpace (PSpace ι) :=
  QuasiCompact.compactSpace_of_compactSpace (terminal.from _)

instance isSeparated_absolute : (PSpace ι).IsSeparated := ⟨inferInstance⟩

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Twist
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Twisting sheaves of modules

Regularity in twists, iterated twists, twist functor on morphisms,
and maps out of a line bundle.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
variable {x : X} {U : Set X} {L K : LineBundle R} {M : ModSh R} {N : ModSh R}

namespace ModSh

/-- Regularity of a section in a twist. These abbreviations specify that
the type of raw sections is independent of the line bundle, so one can
easily rewrite in the latter (e.g. `pow_add`). -/
abbrev TwRegAt (M : ModSh R) (L : LineBundle R) (x : X) (s : M.Raw) : Prop :=
  (M.twist L).RegAt x s

abbrev TwRegOn (M : ModSh R) (L : LineBundle R) (U : Set X) (s : M.Raw) : Prop :=
  (M.twist L).RegOn U s

end ModSh

namespace LineBundle

variable {s : R.Raw} {u : R.Rawˣ} {m : M.Raw}

theorem RegAt.tw_iff (h : L.RegAt x u) :
    M.TwRegAt L x m ↔ M.RegAt x ((u⁻¹).val • m) := h.twist_iff

theorem RegAt.smul_twist (hs : L.RegAt x s) (hm : M.RegAt x m) :
    M.TwRegAt L x (s • m) := by
  obtain ⟨_, hu⟩ := L.exists_frame x
  rw [hu.tw_iff, ← mul_smul]
  exact (hu.frame_iff.mp hs).smul hm

theorem RegAt.smul_twist_iff (hs : L.RegAt x s) (h : IsUnit (s x)) :
    M.TwRegAt L x (s • m) ↔ M.RegAt x m := by
  obtain ⟨v, hv⟩ := L.exists_frame x
  rw [hv.tw_iff, ← mul_smul]
  exact ⟨fun h' => h'.of_smul (hv.frame_iff.mp hs) ((isUnit_apply _ _).mul h),
    (hv.frame_iff.mp hs).smul⟩

end LineBundle

namespace ModSh

variable {m : M.Raw}

theorem twist_one_regAt :
    (M.twist 1).RegAt x m ↔ M.RegAt x m := by
  have : (1 : LineBundle R).RegAt x ↑(1 : R.Rawˣ) := R.regAt_one x
  rw [this.twist_iff, inv_one, Units.val_one, one_smul]

@[simp] theorem twRegAt_one : M.TwRegAt 1 x m ↔ M.RegAt x m := twist_one_regAt

theorem twist_twist_regAt :
    ((M.twist K).twist L).RegAt x m ↔ M.TwRegAt (L * K) x m := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  obtain ⟨v, hv⟩ := K.exists_frame x
  have h : (L * K).RegAt x ↑(u * v) := hu.mul hv
  rw [hu.twist_iff, hv.twist_iff, h.tw_iff, mul_inv_rev, Units.val_mul, mul_smul]

theorem TwRegAt.smul {s : R.Raw} (h : M.TwRegAt K x m) (hs : L.RegAt x s) :
    M.TwRegAt (L * K) x (s • m) :=
  twist_twist_regAt.mp (hs.smul_twist h)

/-! ## Morphisms of twists -/

theorem homRegOn_twist_iff {f : ∀ x, M x →ₗ[R x] N x} :
    (M.twist L).HomRegOn (N.twist L) U f ↔ M.HomRegOn N U f := by
  constructor
  · intro hf y hy s hs
    obtain ⟨u, hu⟩ := L.exists_frame y
    apply (hu.smul_twist_iff (LineBundle.isUnit_apply _ _)).mp
    have := hf hy (hu.smul_twist hs)
    simpa only [Pi.smul_apply', map_smul] using! this
  · intro hf y hy s hs
    obtain ⟨u, hu⟩ := L.exists_frame y
    apply hu.twist_iff.mpr
    simpa only [Pi.smul_apply', map_smul] using! hf hy (hu.twist_iff.mp hs)

def Hom.twist (f : M.Hom N) (L : LineBundle R) :
    (M.twist L).Hom (N.twist L) :=
  (homRegOn_twist_iff.mpr (f.homRegOn _)).hom

@[simp] theorem Hom.twist_stalk (f : M.Hom N) (L : LineBundle R) (x : X) :
    f.twist L x = f x := rfl

@[simp] theorem Hom.comp_twist {P : ModSh R} (g : N.Hom P) (f : M.Hom N)
    (L : LineBundle R) :
    (g.comp f).twist L = (g.twist L).comp (f.twist L) := rfl

@[simp] theorem Hom.id_twist :
    (id M).twist L = id (M.twist L) := rfl

/-- A homomorphism `L → M` corresponds to a section of `L⁻¹ ⊗ M`. -/
theorem homRegOn_of_line_iff {m : M.Raw} :
    L.toMod.HomRegOn M U
      (fun x => (LinearMap.id : R x →ₗ[R x] R x).smulRight (m x)) ↔ M.TwRegOn L⁻¹ U m := by
  constructor
  · intro h y hy
    obtain ⟨u, hu⟩ := L.exists_frame y
    change M.TwRegAt L⁻¹ y m
    rw [hu.inv.tw_iff, inv_inv]
    exact h hy hu
  · intro h y hy s hs
    change R.Raw at s
    change M.RegAt y (s • m)
    have : M.TwRegAt L⁻¹ y m := h hy
    simpa only [mul_inv_cancel, twRegAt_one] using this.smul (L := L) hs

def lineCoeff (f : L.toMod.Hom M) : M.Raw :=
  fun x => f x (1 : R x)

theorem lineCoeff_apply (f : L.toMod.Hom M) (x : X) (a : R x) :
    a • lineCoeff f x = f x a :=
  (map_smul (f x) a (1 : R x)).symm.trans (congrArg (f x) (mul_one a))

theorem twRegOn_lineCoeff (f : L.toMod.Hom M) :
    M.TwRegOn L⁻¹ U (lineCoeff f) := by
  apply homRegOn_of_line_iff.mp
  exact (f.homRegOn U).congr (fun _ _ => Filter.Eventually.of_forall
    fun _ => LinearMap.ext fun _ => (lineCoeff_apply ..).symm)

def homOfLine (m : M.Raw) (h : M.TwRegOn L⁻¹ Set.univ m) : L.toMod.Hom M :=
  (homRegOn_of_line_iff.mpr h).hom

@[simp] theorem homOfLine_apply (m : M.Raw) (h : M.TwRegOn L⁻¹ Set.univ m)
    (x : X) (a : R x) :
    homOfLine m h x a = a • m x := rfl

def lineHomEquiv (L : LineBundle R) (M : ModSh R) :
    L.toMod.Hom M ≃+ (M.twist L⁻¹).Sections where
  toFun f := Sheets.mkGlobal (M.twist L⁻¹).sheets (lineCoeff (M := M) (L := L) f) (Sheets.global_of_regAt
    fun x => twRegOn_lineCoeff f (Set.mem_univ x))
  invFun s := homOfLine (fun x => s x ()) (fun x _ => s.isGlobal.regAt x)
  left_inv _ := Hom.ext (funext fun x => LinearMap.ext fun a => lineCoeff_apply _ x a)
  right_inv _ := Sheets.Hom.ext (funext fun _ => funext fun _ => one_smul _ _)
  map_add' _ _ := by rfl

@[simp]
theorem lineHomEquiv_apply (f : L.toMod.Hom M) (x : X) :
    lineHomEquiv L M f x () = f x (1 : R x) := rfl

@[simp]
theorem lineHomEquiv_symm_apply (s : (M.twist L⁻¹).Sections) (x : X) (a : R x) :
    (lineHomEquiv L M).symm s x a = a • s x () := rfl

def smulMap (M : ModSh R) (s : R.Raw) (h : L.Reg s) :
    M.Hom (M.twist L) where
  stalk x := s x • (LinearMap.id : M x →ₗ[R x] M x)
  good := Sheets.map_of_regAt fun y _ => (h y).smul_twist

@[simp] theorem smulMap_apply (M : ModSh R) (s : R.Raw) (h : L.Reg s) (x : X) (a : M x) :
    M.smulMap s h x a = s x • a := rfl

def smulEquiv (M : ModSh R) (u : R.Rawˣ) (h : L.Reg u) :
    M.Equiv (M.twist L) :=
  .ofBijective (M.smulMap u h) (fun x => (LineBundle.isUnit_apply u x).smul_bijective)

@[simp] theorem smulEquiv_apply (M : ModSh R) (u : R.Rawˣ) (h : L.Reg u) (x : X) (a : M x) :
    M.smulEquiv u h x a = u.val x • a := rfl

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Topos_Quotient
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Geom.comp_id _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.Geom.id_comp _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quotient sheaves

Descent of morphisms/operations along surjections. Construction of a quotient
sheaf, given stalkwise quotient maps whose kernel pairs are open.
-/

section

namespace OAI.NumberTheory.Transcendence.Sheets

open CategoryTheory

variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {A' : S.pt → Type*} {B' : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {a' : Sheets A'} {b' : Sheets B'}
variable {f : ∀ p, A p → B p}

/-- Stalkwise surjective morphisms are locally surjective.
Here we need just a preimage of the given value. -/
theorem Map.local_lift (hf : a.Map b f)
    {U : S.Obj} {s : S.Fam B U} (hs : b.Good s)
    {p : S.pt} {x : S.ptOver U p} {v : A p} (h : f p v = s p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t : S.Fam A V, a.Good t ∧ t p y = v ∧
        ∀ q z, f q (t q z) = s q (S.map i q z) := by
  obtain ⟨V, y, i, rfl, t, ht, rfl⟩ := a.exists_good_over x v
  obtain ⟨W, z, j, rfl, e⟩ := b.local_eq (hf ht) (hs.res i) y h
  exact ⟨W, z, j ≫ i, S.map_comp .., _, ht.res j, rfl, by simpa using e⟩

theorem Map.local_surj (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {U : S.Obj} {s : S.Fam B U} (hs : b.Good s) {p : S.pt} (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t : S.Fam A V, a.Good t ∧
        ∀ q z, f q (t q z) = s q (S.map i q z) := by
  obtain ⟨v, hv⟩ := hsurj p (s p x)
  obtain ⟨V, y, i, rfl, t, ht, -, e⟩ := hf.local_lift hs hv
  exact ⟨V, y, i, rfl, t, ht, e⟩

/-- A function on the stalks of `b` is a morphism if its composite with a surjection is. -/
theorem Map.of_surjective (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {g : ∀ p, B p → C p} (h : a.Map c (fun p x => g p (f p x))) :
    b.Map c g := by
  intro U s hs
  refine c.locality fun p x => ?_
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := hf.local_surj hsurj hs x
  exact ⟨V, y, i, rfl, (h ht).congr (fun q z => congrArg (g q) (e q z))⟩

theorem Map₂.of_surjective (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {f' : ∀ p, A' p → B' p} (hf' : a'.Map b' f') (hsurj' : ∀ p, Function.Surjective (f' p))
    {g : ∀ p, B p → B' p → C p}
    (h : a.Map₂ a' c (fun p x y => g p (f p x) (f' p y))) :
    b.Map₂ b' c g := by
  intro U s s' hs hs'
  refine c.locality fun p x => ?_
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := hf.local_surj hsurj hs x
  obtain ⟨W, z, j, rfl, t', ht', e'⟩ := hf'.local_surj hsurj' (hs'.res i) y
  exact ⟨W, z, j ≫ i, S.map_comp .., (h (ht.res j) ht').congr (fun q z => by
    simp only [e, e', S.map_comp])⟩

/-- Operations descend along a quotient on which they're well-defined. -/
theorem Map.additive_of_surjective [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)]
    [ha : a.Additive] (f : ∀ p, A p →+ B p) (hf : a.Map b (fun p => f p))
    (hsurj : ∀ p, Function.Surjective (f p)) : b.Additive where
  zero U := (hf (ha.zero U)).congr fun _ _ => map_zero _
  add := Map₂.of_surjective hf hsurj hf hsurj
    (fun _ _ _ hs ht => (hf (ha.add hs ht)).congr fun _ _ => map_add _ _ _)
  neg := Map.of_surjective hf hsurj
    (fun _ _ hs => (hf (ha.neg hs)).congr fun _ _ => map_neg _ _)

/-- Kernel pair open: sections agreeing at one point under `f` agree locally under `f`. -/
def KernelPairOpen (a : Sheets A) (f : ∀ p, A p → B p) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s t : S.Fam A U⦄, a.Good s → a.Good t →
    ∀ ⦃p : S.pt⦄ (x : S.ptOver U p), f p (s p x) = f p (t p x) →
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
        ∀ q z, f q (s q (S.map i q z)) = f q (t q (S.map i q z))

def quotientBasis (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    Basis B where
  Basic {U} s := ∃ t : S.Fam A U, a.Good t ∧ s = fun p x => f p (t p x)
  res := by
    rintro _ _ i _ ⟨_, ht, rfl⟩
    exact ⟨_, ht.res i, rfl⟩
  exists_basic {p} v := by
    obtain ⟨w, rfl⟩ := hsurj p v
    obtain ⟨U, x, t, ht, rfl⟩ := a.exists_good w
    exact ⟨U, x, _, ⟨_, ht, rfl⟩, rfl⟩
  local_eq := by rintro _ _ _ ⟨_, hs, rfl⟩ ⟨_, ht, rfl⟩; exact fun x => hf hs ht x

/-- Give a stalkwise quotient its sheaf structure. -/
def quotient (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) : Sheets B :=
  (a.quotientBasis f hf hsurj).generate

theorem map_quotient (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    a.Map (a.quotient f hf hsurj) f :=
  fun _ _ hs => (a.quotientBasis f hf hsurj).good ⟨_, hs, rfl⟩

end OAI.NumberTheory.Transcendence.Sheets
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_ModSh_Sub
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Subsheaves of modules

`M.Sub` is the type of subsheaves of a sheaf of modules. An element
is specified by submodules of the stalks with a proof that they are
open, i.e., membership of a section at a point implies membership
locally. This is the same as stability under the Godement comonad.

* `P.mod` subtype module
* Complete lattice of subsheaves, `core` right adjoint to taking stalks
* `map`, `comap`, `ker`, `range`
* `P.quotient`, `P.mkQ`, `P.liftQ`, `P.mapQ`
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site (G)

variable {S : Site} {R : RingSh S}
variable {M : ModSh R} {N : ModSh R}

namespace ModSh

namespace Hom

def restrict (f : M.Hom N) {P : M.Sub} {Q : N.Sub} (h : P ≤ Q.comap f) :
    P.mod.Hom Q.mod where
  stalk p := (f p).restrict (fun _ hx => h p hx)
  good _ _ hs := f.good hs

@[simp] theorem restrict_stalk (f : M.Hom N) {P : M.Sub} {Q : N.Sub}
    (h : P ≤ Q.comap f) (p : S.pt) :
    f.restrict h p = (f p).restrict (fun _ hx => h p hx) := rfl

end Hom

namespace Sub

@[simp] theorem range_subtype (P : M.Sub) : P.subtype.range = P := by ext; simp

@[simp] theorem ker_subtype (P : M.Sub) : P.subtype.ker = ⊥ := by ext; simp

end Sub

end ModSh

/-! ## Quotients -/

namespace Sheets

theorem kernelPairOpen_of_open_ker
    {A : S.pt → Type*} {B : S.pt → Type*}
    [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)]
    {a : Sheets A} [a.Additive] (f : ∀ p, A p →+ B p)
    (hk : a.Open (fun p x => f p x = 0)) :
    a.KernelPairOpen (fun p => f p) := by
  intro U s t hs ht p x e
  obtain ⟨V, y, i, h, g⟩ := hk (hs.sub ht) x (by simp [e])
  exact ⟨V, y, i, h, fun q z => by simpa [sub_eq_zero] using g q z⟩

end Sheets

namespace ModSh.Sub

variable (P : M.Sub)

theorem kernelPairOpen_mkQ : M.sheets.KernelPairOpen (fun p => (P p).mkQ) :=
  Sheets.kernelPairOpen_of_open_ker (fun p => (P p).mkQ.toAddMonoidHom)
    (P.isOpen.congr fun _ _ => (Submodule.Quotient.mk_eq_zero _).symm)

def quotientSheets : Sheets (fun p => M p ⧸ P p) :=
  M.sheets.quotient _ P.kernelPairOpen_mkQ (fun p => (P p).mkQ_surjective)

theorem map_mkQ : M.sheets.Map P.quotientSheets (fun p => (P p).mkQ) :=
  Sheets.map_quotient _ _

theorem additive_quotientSheets : P.quotientSheets.Additive :=
  Sheets.Map.additive_of_surjective (fun p => (P p).mkQ.toAddMonoidHom) P.map_mkQ
    (fun p => (P p).mkQ_surjective)

theorem smul_quotientSheets :
    R.sheets.Map₂ P.quotientSheets P.quotientSheets (fun _ => (· • ·)) :=
  Sheets.Map₂.of_surjective (RingSh.Hom.id R).good (fun _ => Function.surjective_id)
    P.map_mkQ (fun p => (P p).mkQ_surjective)
    (fun _ _ _ ha hs => P.map_mkQ (M.good_smul ha hs))

@[implicit_reducible]
def quotientAux : ModSh R where
  stalk p := M p ⧸ P p
  sheets := P.quotientSheets
  good_zero := P.additive_quotientSheets.zero _
  good_add h g := P.additive_quotientSheets.add h g
  good_neg h := P.additive_quotientSheets.neg h
  good_smul h g := P.smul_quotientSheets h g

abbrev quotient : ModSh R :=
  { P.quotientAux with
    stalk := fun p => M p ⧸ P p
    instAddCommGroup := fun _ => inferInstance
    instModule := fun _ => inferInstance }

def mkQ : M.Hom P.quotient where
  stalk p := (P p).mkQ
  good := P.map_mkQ

@[simp] theorem mkQ_stalk (p : S.pt) : P.mkQ p = (P p).mkQ := rfl

theorem mkQ_surjective (p : S.pt) : Function.Surjective (P.mkQ p) :=
  (P p).mkQ_surjective

@[simp] theorem ker_mkQ : P.mkQ.ker = P := by ext; simp

def liftQ (f : M.Hom N) (h : P ≤ f.ker) : P.quotient.Hom N where
  stalk p := (P p).liftQ (f p) (h p)
  good := P.mkQ.good.of_surjective P.mkQ_surjective f.good

@[simp] theorem liftQ_stalk (f : M.Hom N) (h) (p : S.pt) :
    P.liftQ f h p = (P p).liftQ (f p) (h p) := rfl

@[simp] theorem liftQ_comp_mkQ (f : M.Hom N) (h) :
    (P.liftQ f h).comp P.mkQ = f := by ext; rfl

def mapQ (Q : N.Sub) (f : M.Hom N) (h : P ≤ Q.comap f) :
    P.quotient.Hom Q.quotient where
  stalk p := (P p).mapQ (Q p) (f p) (h p)
  good := P.mkQ.good.of_surjective P.mkQ_surjective (Q.mkQ.comp f).good

@[simp] theorem mapQ_stalk (Q : N.Sub) (f : M.Hom N) (h) (p : S.pt) :
    P.mapQ Q f h p = (P p).mapQ (Q p) (f p) (h p) := rfl

@[simp] theorem mapQ_comp_mkQ (Q : N.Sub) (f : M.Hom N) (h) :
    (P.mapQ Q f h).comp P.mkQ = Q.mkQ.comp f := by ext; rfl

end ModSh.Sub

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_QC_AffineModel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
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

/-! ## Models of sheaves on ringed spaces -/

universe u v w
variable {X : Type} [TopologicalSpace X]
variable {R : RingSh.{0,u} (TopSite X)}
variable {A D : Type*} [CommRing A] [AddCommGroup D] [Module A D]


/-! ## Affine opens of a ringed space -/

namespace RingSh

/-- Data exhibiting an open as the spectrum of its ring of sections. -/
structure AffineData (R : RingSh (TopSite X)) (U : Opens X) where
  toSpec : U ≃ₜ PrimeSpectrum (R.Sec U)
  loc (x : U) :
    letI := (R.germ U x ⟨x.property⟩).toAlgebra
    IsLocalization.AtPrime (R x) (toSpec x).asIdeal

end RingSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_QC_Scheme
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quasi-coherence on affine opens

* `IsAffineOpen.affineData`: the homeomorphism to Spec of
  our concrete section ring and localization property.
* `ModSh.extends_of_qcAt`: clear denominators of sections over qcqs.
* `ModSh.secModels_iff_qcAt`: on an affine, quasi-coherence is
  equivalent to being modeled by the module of sections.
* As consequences: exactness of sections and detection of exactness;
  finite generation; pullback and scalar extension; stability under
  kernels and cokernels. On locally Noetherian schemes we characterize
  finite presentation too.

All uses of affineness of a scheme open, and of local Noetherianity,
use the Mathlib definitions. We start with a couple of lemmas for the
ringed space generality.
-/

section
noncomputable section

open TopologicalSpace Filter Topology Function OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry

variable {X : Scheme.{0}} {U : X.Opens}

/-- On an affine open of a scheme, identification with Spec of the ring of sections. -/
def IsAffineOpen.affineData (hU : IsAffineOpen U) : X.𝒪.AffineData U where
  toSpec :=
    let e : U ≃ₜ PrimeSpectrum Γ(X, U) := hU.isoSpec.hom.homeomorph
    e.trans (PrimeSpectrum.homeomorphOfRingEquiv (X.secEquiv U))
  loc x := by
    let := (X.𝒪.germ U x ⟨x.property⟩).toAlgebra
    let e := (X.secEquiv U).symm
    change IsLocalization ((hU.primeIdealOf x).asIdeal.primeCompl.comap e) (X.𝒪 x)
    apply (IsLocalization.isLocalization_iff_of_base_ringEquiv _ _ e).mpr
    rw [Submonoid.map_comap_eq_self_of_surjective e.surjective]
    exact hU.isLocalization_stalk x

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Segre
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Segre embedding

Prove it is mono from homogeneous coordinates. For finite index types
we conclude it is a closed immersion by properness.
-/

section
noncomputable section

open CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.PSpace

/-- The Segre embedding. -/
def segre (ι κ : Type) : PSpace ι ⨯ PSpace κ ⟶ PSpace (ι × κ) :=
  ((generates_pull_X prod.fst).mul (generates_pull_X prod.snd)).hom

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Projective
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}} {ι : Type} (f : X ⟶ Y) (g : Y ⟶ S)

/-! ## Affine morphisms and affine space -/

instance instIsQuasiProjectiveOverSchemeAffineSpaceInferInstanceOverClassOfFinite [Finite ι] : IsQuasiProjective (𝔸(ι; S) ↘ S) := by
  classical
  let i : Option ι := none
  let e : { j // j ≠ i } ≃ ι :=
    (Equiv.optionSubtype i ⟨Equiv.refl _, rfl⟩).symm
  have : IsIso (AffineSpace.reindex e S) := by
    refine ⟨AffineSpace.reindex e.symm S, ?_, ?_⟩
    · have h₁ := (AffineSpace.reindex_comp (TypeCat.ofHom e.symm) (TypeCat.ofHom e) S).symm
      exact h₁.trans ((congrArg (fun f : ι → ι => AffineSpace.reindex f S)
        (funext e.apply_symm_apply)).trans (AffineSpace.reindex_id S))
    · have h₂ := (AffineSpace.reindex_comp (TypeCat.ofHom e) (TypeCat.ofHom e.symm) S).symm
      exact h₂.trans ((congrArg (fun f : {j // j ≠ i} → {j // j ≠ i} => AffineSpace.reindex f S)
        (funext e.symm_apply_apply)).trans (AffineSpace.reindex_id S))
  let h := AffineSpace.reindex e S ≫ PSpace.ofAffine S i
  have hw : h ≫ prod.fst = 𝔸(ι; S) ↘ S := by simp [h]
  have : IsOpenImmersion h := by unfold h; infer_instance
  refine ⟨⟨Option ι, inferInstance, h ≫ prod.snd, ?_⟩, inferInstance⟩
  rw [← hw, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
  infer_instance

theorem IsQuasiProjective.of_affine [IsAffine X] [IsAffine Y]
    [LocallyOfFiniteType f] : IsQuasiProjective f := by
  obtain ⟨_, _, g, hg, _⟩ := exists_isClosedImmersion_affineSpace f
  rw [← hg]
  exact .comp_isImmersion g _

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Blowup_Projective
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projectivity of blowups

In particular the blowup of a quasi-projective scheme
(over an affine base) in an ideal of finite type is projective
over the scheme.
-/

section
noncomputable section

open CategoryTheory Filter

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}}

/-- The locus is cut out as the unit locus of a section of an ample line. -/
def AmpleUnit (U : Set X) : Prop :=
  ∃ (L : X.Line) (s : X.Raw), L.IsAmple ∧ L.Reg s ∧ (∀ x, IsUnit (s x) ↔ x ∈ U)

open IdealSheafData

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Blowup_Smooth
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Blowing up smooth centers

Local chart formula and compatibility with changing the parameter base.
The chart proof reduces by smooth pullback to affine space.
-/

section
noncomputable section

open CategoryTheory Limits Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

open AffineSpace

universe u

variable {S X Y : Scheme.{u}} {I : X.IdealSheafData} {p : Y ⟶ X}
  {f : X ⟶ S}

variable {X' Y' : Scheme.{u}} {p' : Y' ⟶ X'}

section

variable {n : Type u} [Finite n] {C : Set n}

lemma _root_.AlgebraicGeometry.Scheme.Hom.Coord.exists_affineSpace_ideal
    {x : X} (z : n → X.Raw)
    (hc : f.Coord x (fun j ↦ z j x)) (hz : ∀ j, X.RegAt x (z j))
    (hf : FGAt x I.stalk)
    (hI : I.stalk x = Ideal.span (Set.range fun j : C ↦ z j.val x)) :
    ∃ (U : X.Opens) (_ : x ∈ U) (a : U.toScheme ⟶ 𝔸(n; S)),
      Smooth a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      (∀ j, a.rawMap (raw S j) = U.ι.rawMap (z j)) ∧
      I.comap U.ι = (coordSpan S C).comap a := by
  have e := hf.eventually_eq (fgAt_span (s := fun j : C ↦ z j.val) (fun _ ↦ hz _)) hI
  have r := eventually_all.mpr (fun j ↦ (hz j).eventually)
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp ((e.and r).and (hc.eventually z hz))
  obtain ⟨a,ha,ea,hz'⟩ := Hom.exists_affineSpace_on_of_coord (f := f) ⟨U,ho⟩ z
    (fun j _ hy ↦ (hU hy).1.2 j) (fun _ hy ↦ (hU hy).2)
  refine ⟨_,hx,a,ha,ea,hz',ext_stalk fun y ↦ ?_⟩
  rw [stalk_comap, stalk_comap_coordSpan, (@hU (Opens.ι ⟨U,ho⟩ y) y.2).1.1, Ideal.map_span, ← Set.range_comp]
  simp only [hz']
  rfl

end

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Cx_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

lemma cl_def {x : X.E i} (hx : X.Cycle x) : X.cl x = X.cyclesCl i ⟨x, hx⟩ := by
  unfold cl; rw [dite_eq_left hx]

@[simp] lemma cyclesCl_apply (x : X.cycles i) : X.cyclesCl i x = X.cl x.1 := by
  rw [cl_def x.2]

lemma cl_surj (a : X.H i) : ∃ x, X.Cycle x ∧ X.cl x = a := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ a
  exact ⟨x.1, x.2, (cl_def x.2).trans hx⟩

lemma cl_eq_zero {x : X.E i} (hx : X.Cycle x) : X.cl x = 0 ↔ X.Bdry x := by
  rw [cl_def hx]
  exact QuotientAddGroup.eq_zero_iff _

@[simp] lemma cl_zero : X.cl (0 : X.E i) = 0 :=
  (cl_eq_zero cycle_zero).mpr bdry_zero

@[simp] lemma cl_d (h : i + 1 = j) (x : X.E i) :
    X.cl (X.d h x) = 0 := (cl_eq_zero (cycle_d _ _)).mpr (bdry_d _ _)

section
variable {x y : X.E i}

@[simp] lemma cl_add (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl (x + y) = X.cl x + X.cl y := by
  rw [cl_def hx, cl_def hy, cl_def (hx.add hy)]
  exact map_add (X.cyclesCl i) ⟨x, hx⟩ ⟨y, hy⟩

@[simp] lemma cl_sub (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl (x - y) = X.cl x - X.cl y := by
  rw [cl_def hx, cl_def hy, cl_def (hx.sub hy)]
  exact map_sub (X.cyclesCl i) ⟨x, hx⟩ ⟨y, hy⟩

@[simp] lemma cl_neg (hx : X.Cycle x) : X.cl (-x) = -X.cl x := by
  rw [cl_def hx, cl_def hx.neg]
  exact map_neg (X.cyclesCl i) ⟨x, hx⟩

@[simp] lemma cl_zsmul (n : ℤ) (hx : X.Cycle x) : X.cl (n • x) = n • X.cl x := by
  rw [cl_def hx, cl_def (hx.zsmul n)]
  exact map_zsmul (X.cyclesCl i) n ⟨x, hx⟩

end

section
variable {A : Type*} [AddCommGroup A]

/-- Constructing maps out of cohomology. -/
def desc (X : Cx) (f : X.E i → A)
    (add : ∀ x y, X.Cycle x → X.Cycle y → f (x + y) = f x + f y)
    (bd : ∀ x, X.Bdry x → f x = 0) :
    X.H i →+ A :=
  QuotientAddGroup.lift _
    { toFun := fun x => f x.val
      map_zero' := bd _ bdry_zero
      map_add' := fun x y => add _ _ x.prop y.prop }
    (fun _ hx => bd _ hx)

@[simp] lemma desc_cl (f : X.E i → A) (add bd) {x : X.E i} (hx : X.Cycle x) :
    X.desc f add bd (X.cl x) = f x := by
  rw [cl_def hx]; rfl

lemma H_ext {f g : X.H i →+ A} (h : ∀ x, X.Cycle x → f (X.cl x) = g (X.cl x)) :
    f = g := by
  ext a
  obtain ⟨x, hx, rfl⟩ := cl_surj a
  exact h x hx

end

namespace Hom

/-- Map induced in cohomology. -/
@[expose, implicit_reducible] def H (f : X ⟶ₖ Y) (i : ℤ) : X.H i →+ Y.H i :=
  HCore.map f i

@[simp] lemma H_cl (f : X ⟶ₖ Y) {x : X.E i} (hx : X.Cycle x) :
    f.H i (X.cl x) = Y.cl (f.f i x) := by
  rw [cl_def hx, cl_def (hx.map f)]
  rfl

@[simp] lemma id_H (i : ℤ) : (id X).H i = AddMonoidHom.id _ := by
  apply H_ext; intro x hx; simp [hx]

@[simp] lemma comp_H (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) (i : ℤ) :
    (g.comp f).H i = (g.H i).comp (f.H i) := by
  apply H_ext; intro x hx; simp [hx]

@[simp] lemma zero_H (i : ℤ) : (0 : X ⟶ₖ Y).H i = 0 := by
  apply H_ext; intro x hx; simp [hx]

@[simp] lemma add_H (f g : X ⟶ₖ Y) (i : ℤ) : (f + g).H i = f.H i + g.H i := by
  apply H_ext; intro x hx; simp [hx]

end Hom

section
variable {Y Z : Cx.{u}}

@[simp] lemma id_H (i : ℤ) : Hom.H (𝟙 X) i = AddMonoidHom.id _ := Hom.id_H i
@[simp] lemma comp_H (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).H i = (g.H i).comp (f.H i) := Hom.comp_H g f i
@[simp] lemma zero_H (i : ℤ) : (0 : X ⟶ Y).H i = 0 := Hom.zero_H i
@[simp] lemma add_H (f g : X ⟶ Y) (i : ℤ) : (f + g).H i = f.H i + g.H i := Hom.add_H f g i

end

/-- Vanishing in low chain degrees. -/
@[expose] def IsGE (X : Cx) (b : ℤ) : Prop := ∀ i, i < b → Subsingleton (X.E i)

/-- Vanishing in high chain degrees. -/
@[expose] def IsLE (X : Cx) (b : ℤ) : Prop := ∀ i, b < i → Subsingleton (X.E i)

@[expose] def BoundedBelow (X : Cx) : Prop := ∃ b, X.IsGE b

@[expose] def Acyclic (X : Cx) : Prop := ∀ i, Subsingleton (X.H i)

namespace Hom

/-- A quasi-isomorphism. -/
@[expose] def Qiso (f : X ⟶ₖ Y) : Prop := ∀ i, Function.Bijective (f.H i)

@[simp] lemma qiso_id : (id X).Qiso := by
  intro i; rw [id_H]; exact Function.bijective_id

end Hom
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Deligne_Excise
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Excision pairs and valuation points -/
section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y Z X' Y' Z' : Scheme.{u}}
variable {i : Z ⟶ X} {f : Y ⟶ X}
variable {V : Type u} [CommRing V]

section Val

variable [IsDomain V] [ValuationRing V]

lemma Scheme.Hom.existsUnique_val (f : Y ⟶ X) [hf : IsProper f]
    {K : Type u} [Field K] [Algebra V K] [IsFractionRing V K]
    (x : X.pt V) (y : Y.pt K) (e : f.pt y = x.map (algebraMap V K)) :
    ∃! z, f.pt z = x ∧ z.map (algebraMap V K) = y := by
  let s : ValuativeCommSq f := { R := V, K := K, i₁ := y.hom, i₂ := x.hom,
                                  commSq := ⟨congrArg pt.hom e⟩ }
  rw [IsProper.eq_valuativeCriterion] at hf
  obtain ⟨u⟩ := hf.1.1.1 s
  let d : s.commSq.LiftStruct := u.default
  exact ⟨⟨d.l⟩, ⟨pt.ext d.fac_right, pt.ext d.fac_left⟩, fun z h =>
    pt.ext <| congrArg CommSq.LiftStruct.l <| u.uniq
      ⟨z.hom, congrArg pt.hom h.2, congrArg pt.hom h.1⟩⟩

end Val

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Point_Sub
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.SFT.Cart.instIsIsoSchemeHom _root_.AlgebraicGeometry.SFT.Hom.isClosedImmersion_from_base _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.SFT.instIsIsoProdMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.DualNumber.localRing
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.SFT.Cart.base_hom _root_.AlgebraicGeometry.SFT.Cart.cast_hom _root_.AlgebraicGeometry.SFT.Cart.comp_hom _root_.AlgebraicGeometry.SFT.Cart.id_hom _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.pair_fst_snd _root_.AlgebraicGeometry.SFT.post_X _root_.AlgebraicGeometry.SFT.post_comp _root_.AlgebraicGeometry.SFT.post_hom _root_.AlgebraicGeometry.SFT.post_id _root_.AlgebraicGeometry.SFT.post_π _root_.AlgebraicGeometry.SFT.prodFunctor_map _root_.AlgebraicGeometry.SFT.prodFunctor_obj _root_.AlgebraicGeometry.SFT.prodMap_id _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.toBase_hom _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Open and closed subschemes in SFT

For open subschemes, we restrict to locally noetherian base schemes,
so that every open subscheme is of finite type.
-/

section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.SFT

universe u
variable {S : Scheme.{u}} (A : SFT S) {B C : SFT S}

section Open

variable [IsLocallyNoetherian S]

instance instLocallyNoetherian : IsLocallyNoetherian A.X :=
  LocallyOfFiniteType.isLocallyNoetherian A.π

end Open

section Closed

open Scheme.IdealSheafData

/-- Closed subscheme defined by an ideal. -/
abbrev closedSub (I : A.X.IdealSheafData) : SFT S where
  X := I.subscheme
  π := I.subschemeι ≫ A.π
  sft := by
    have : IsSFT I.subschemeι := {}
    infer_instance

def closedImm (I : A.X.IdealSheafData) : A.closedSub I ⟶ A :=
  ⟨I.subschemeι, rfl⟩

lemma closedImm_hom (I : A.X.IdealSheafData) :
    (A.closedImm I).hom = I.subschemeι := rfl

instance instIsClosedImmersionHomClosedImm (I : A.X.IdealSheafData) : IsClosedImmersion (A.closedImm I).hom :=
  inferInstanceAs (IsClosedImmersion I.subschemeι)

instance instMonoClosedImm (I : A.X.IdealSheafData) : Mono (A.closedImm I) :=
  (forget S).mono_of_mono_map (by change Mono (A.closedImm I).hom; infer_instance)

@[simp]
lemma ker_closedImm (I : A.X.IdealSheafData) : (A.closedImm I).hom.ker = I := I.ker_subschemeι

end Closed

instance instCompactSpaceCarrierCarrierCommRingCatX [CompactSpace S] : CompactSpace A.X :=
  QuasiCompact.compactSpace_of_compactSpace A.π

instance instIsNoetherianX [IsNoetherian S] : IsNoetherian A.X where

end AlgebraicGeometry.SFT
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_PD_Defs
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.SFT.Cart.instIsIsoSchemeHom _root_.AlgebraicGeometry.SFT.Hom.isClosedImmersion_from_base _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.SFT.instIsIsoProdMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pair conditions for duality

Here an SFT pair with complement is given by two morphisms
`i : D ⟶ X`, `j : U ⟶ X`; D intended closed, U open complement.
`TruePair i j`. Also the good conditions for Poincaré duality
(open vs pair) and for Thom (supports on closed part).
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.SFT

universe u

variable {S : Scheme.{u}} {D U X : SFT S}

/-- Closed and open complements. -/
structure TruePair (i : D ⟶ X) (j : U ⟶ X) : Prop where
  closed : IsClosedImmersion i.hom
  openImm : IsOpenImmersion j.hom
  range : Set.range j.hom = (Set.range i.hom)ᶜ

open Scheme.IdealSheafData

lemma Hom.truePair_vanishingIdeal (j : U ⟶ X) [IsOpenImmersion j.hom] :
    TruePair (X.closedImm (vanishingIdeal j.hom.opensRange.compl)) j where
  closed := inferInstance
  openImm := inferInstance
  range := by
    rw [closedImm_hom, range_subschemeι, coe_support_vanishingIdeal]
    exact (compl_compl (Set.range j.hom)).symm

end AlgebraicGeometry.SFT
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_PD_Smooth
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.Hom.isClosedImmersion_from_base _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smoothness of products, and pairing with a section -/

section
open CategoryTheory
namespace AlgebraicGeometry.SFT

universe u
variable {S T : Scheme.{u}} {X Y : SFT S}

instance smooth_fst [Smooth Y.π] : Smooth (fst X Y).hom :=
  MorphismProperty.of_isPullback (P := @Smooth) (prod_pb X Y).flip inferInstance

instance smooth_snd [Smooth X.π] : Smooth (snd X Y).hom :=
  MorphismProperty.of_isPullback (P := @Smooth) (prod_pb X Y) inferInstance

end AlgebraicGeometry.SFT
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Point_AChart
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

/-! ## Affine point dictionary -/

namespace IsAffineOpen

variable {U : X.Opens} (h : IsAffineOpen U)

/-- Universal point of the affine open. -/
def genericPt : X.pt Γ(X, U) :=
  ⟨h.fromSpec⟩

end IsAffineOpen

/-! ## Generation and existence -/

/-! ## Localization -/

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Point_Limits
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.Hom.isClosedImmersion_from_base _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsClosedImmersionHomClosedImm _root_.AlgebraicGeometry.SFT.instIsNoetherianX _root_.AlgebraicGeometry.SFT.instLocallyNoetherian _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.SFT.smooth_fst _root_.AlgebraicGeometry.SFT.smooth_snd _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Limits and coproducts in SFT -/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.SFT

universe u v
variable {S T : Scheme.{u}} {A B C D : SFT S}


/-! ## Finite limits -/

variable {fst₀ : D ⟶ A} {snd₀ : D ⟶ B} {f : A ⟶ C} {g : B ⟶ C}


/-! ## Finite coproducts -/


instance instReflectsColimitsOfSizeSchemeForget : ReflectsColimitsOfSize.{v} (forget S) := by
  refine ⟨fun {J _} => ⟨fun {F} => ⟨?_⟩⟩⟩
  intro c h
  let f (d : Cocone F) : c.pt.X ⟶ d.pt.X := h.desc ((forget S).mapCocone d)
  have hf (d : Cocone F) (j) : (c.ι.app j).hom ≫ f d = (d.ι.app j).hom := h.fac _ _
  refine ⟨{ desc := fun d => ⟨f d, ?_⟩
            fac := fun d j => Hom.ext (hf d j)
            uniq := ?_ }⟩
  · apply h.hom_ext
    intro j
    change (c.ι.app j).hom ≫ _ = (c.ι.app j).hom ≫ _
    erw [← Category.assoc, hf, Hom.over, Hom.over]
  · intro d m hm
    apply Hom.ext
    exact h.uniq ((forget S).mapCocone d) m.hom fun j => congrArg Hom.hom (hm j)

end AlgebraicGeometry.SFT
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Point_Residue
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.pt_conj _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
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

/-- Residue ring hom from the stalk. -/
def res (X : Scheme.{u}) (x : X) : X.Os x →+* X.residueField x :=
  (X.residue x).hom

lemma res_surjective (x : X) : Function.Surjective (X.res x) :=
  X.residue_surjective _

/-- The canonical residue point. -/
def ptRes (X : Scheme.{u}) (x : X) : X.pt (X.residueField x) :=
  ⟨X.fromSpecResidueField x⟩

lemma ptRes_def (x : X) : X.ptRes x = (X.ptOs x).map (X.res x) := rfl

namespace pt

@[simp] lemma support_ptRes (x : X) : (X.ptRes x).support = x :=
  fromSpecResidueField_apply ..

@[simp] lemma evalOs'_ptRes (x : X) :
    (X.ptRes x).evalOs' x (support_ptRes x) = X.res x :=
  ptOs_map_injective x (ptOs_map_evalOs' ..)

@[simp] lemma eval_ptRes (x : X) (s : X.Raw) :
    (X.ptRes x).eval s = X.res x (s x) := by
  rw [eval_def' _ x (support_ptRes _), evalOs'_ptRes]

/-- Evaluation on the residue field at a specified point. -/
def evalRes' (a : X.pt K) (x : X) (h : a.support = x) : X.residueField x →+* K :=
  IsLocalRing.ResidueField.lift (R := X.Os x) (a.evalOs' x h)

/-- Evaluation on the residue field. -/
def evalRes (a : X.pt K) : X.residueField a.support →+* K :=
  a.evalRes' _ rfl

lemma evalRes'_comp_res (a : X.pt K) (x : X) (h : a.support = x) :
    (a.evalRes' x h).comp (X.res x) = a.evalOs' x h := rfl

@[simp] lemma ptRes_map_evalRes' (a : X.pt K) (x : X) (h : a.support = x) :
    (X.ptRes x).map (a.evalRes' x h) = a := by
  rw [ptRes_def, map_map, evalRes'_comp_res, ptOs_map_evalOs']

@[simp] lemma ptRes_map_evalRes (a : X.pt K) :
    (X.ptRes a.support).map a.evalRes = a :=
  ptRes_map_evalRes' a _ rfl

end pt

namespace Hom

variable (f : X ⟶ Y)

lemma mapRes_res (x : X) (r : Y.Os (f x)) :
    f.mapRes x (Y.res (f x) r) = X.res x (f.mapOs x r) := rfl

lemma pt_ptRes (x : X) :
    f.pt (X.ptRes x) = (Y.ptRes (f x)).map (f.mapRes x) :=
  Scheme.pt.ext (f.SpecMap_residueFieldMap_fromSpecResidueField x).symm

lemma bijective_mapRes_of_surjective {x : X} (hf : Function.Surjective (f.mapOs x)) :
    Function.Bijective (f.mapRes x) := by
  refine ⟨(f.mapRes x).injective, fun k ↦ ?_⟩
  obtain ⟨a, rfl⟩ := res_surjective x k
  obtain ⟨r, rfl⟩ := hf a
  exact ⟨_, f.mapRes_res x r⟩

lemma bijective_mapRes [SurjectiveOnStalks f] (x : X) :
    Function.Bijective (f.mapRes x) :=
  f.bijective_mapRes_of_surjective (SurjectiveOnStalks.stalkMap_surjective f x)

end Hom

end Scheme

open Scheme.pt

namespace Sp

local instance instIsPrimeCarrierOfAsIdeal (x : Sp R) : (x.asIdeal : Ideal R).IsPrime := x.isPrime

/-- Standard identification of the stalk. -/
def osEquiv (x : Sp R) : (Sp R).Os x ≃+* Localization.AtPrime x.asIdeal :=
  (Spec.stalkIso (.of R) x).commRingCatIsoToRingEquiv

/-- Standard identification of the residue field. -/
def resEquiv (x : Sp R) : (Sp R).residueField x ≃+* x.asIdeal.ResidueField :=
  (Scheme.Spec.residueFieldIso (.of R) x).commRingCatIsoToRingEquiv

lemma osEquiv_raw (x : Sp R) (r : R) :
    osEquiv x (raw r x) = algebraMap R _ r := by
  apply (osEquiv x).symm.injective
  rw [RingEquiv.symm_apply_apply, raw_eq_germ]
  exact (ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv x) r).symm

lemma osEquiv_ptOs (x : Sp R) (r : R) :
    osEquiv x (((Sp R).ptOs x).toRingHom r) = algebraMap R _ r := by
  rw [← raw_apply, osEquiv_raw]

lemma resEquiv_res (x : Sp R) (r : (Sp R).Os x) :
    resEquiv x ((Sp R).res x r) = IsLocalRing.residue _ (osEquiv x r) := rfl

lemma resEquiv_ptRes (x : Sp R) (r : R) :
    resEquiv x (((Sp R).ptRes x).toRingHom r) = algebraMap R _ r := by
  rw [Scheme.ptRes_def, toRingHom_map, RingHom.comp_apply, resEquiv_res, osEquiv_ptOs]
  rfl

lemma isLocalization_ptOs (x : Sp R) :
    letI := ((Sp R).ptOs x).toRingHom.toAlgebra
    IsLocalization.AtPrime ((Sp R).Os x) (x.asIdeal : Ideal R) := by
  let := ((Sp R).ptOs x).toRingHom.toAlgebra
  let e : (Sp R).Os x ≃ₐ[R] Localization.AtPrime x.asIdeal :=
    { osEquiv x with commutes' := osEquiv_ptOs x }
  exact (IsLocalization.isLocalization_iff_of_algEquiv _ e).mpr inferInstance

end Sp

namespace Scheme.pt

lemma mapRes_comp_pt_ptRes (i : X ⟶ Y) (f : Y ⟶ Sp R) (x : X) :
    (i.mapRes x).comp (f.pt (Y.ptRes (i x))).toRingHom =
      ((i ≫ f).pt (X.ptRes x)).toRingHom := by
  rw [← Sp.toRingHom_map, ← pt_map, ← i.pt_ptRes, pt_comp]

end Scheme.pt

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Point_Section
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.Hom.isClosedImmersion_from_base _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsClosedImmersionHomClosedImm _root_.AlgebraicGeometry.SFT.instIsNoetherianX _root_.AlgebraicGeometry.SFT.instLocallyNoetherian _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.SFT.instReflectsColimitsOfSizeSchemeForget _root_.AlgebraicGeometry.SFT.smooth_fst _root_.AlgebraicGeometry.SFT.smooth_snd _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.DualNumber.localRing
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.ker_closedImm _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational points / sections

`X.ratPt` on `SchFT R` uses `Sp.pt (RingHom.id R)`.
`sectionEquiv` identifies these with sections.
`Cart.ratEquiv` identifies rational points of a base change
with the fiber of points over `Sp.pt f`.

For algebraically closed fields we translate the closed point
bijection to this `SFT` language, with consequences like detecting
factorization into a closed subscheme on rational points.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

namespace SFT

section

variable {R A : Type u} [CommRing R] [CommRing A]
variable {X Y : SchFT R}

/-- R-valued points over R. -/
abbrev ratPt (X : SchFT R) := X.pt (Sp.pt (.id R))

/-- Rational points as sections. -/
def sectionEquiv (X : SchFT R) : X.ratPt ≃ (base (Sp R) ⟶ X) where
  toFun x := ⟨x.val.hom, (congrArg Scheme.pt.hom x.property).trans Sp.map_id⟩
  invFun s := ⟨⟨s.hom⟩, Scheme.pt.ext (s.over.trans Sp.map_id.symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma sectionEquiv_hom (x : X.ratPt) :
    (X.sectionEquiv x).hom = x.val.hom := rfl

@[simp] lemma sectionEquiv_pt (f : X ⟶ Y) (x : X.ratPt) :
    Y.sectionEquiv (f.pt x) = X.sectionEquiv x ≫ f := rfl

end

end SFT

open CategoryTheory.Limits

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_SNCBasic
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic properties of relative strict normal crossings

Local predicate `f.SNCAt x D`, stability and locality of `f.SNC D`.
Includes an affine criterion, Cartier property and a basic spreading-out lemma.
-/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

universe u

variable {X Y S T : Scheme.{u}} {ι κ : Type*}

variable {f : X ⟶ S} {x : X} {D : ι → X.IdealSheafData}

variable {E : κ → X.IdealSheafData}

lemma SNCAt.of_stalk_eq [Finite κ] (h : f.SNCAt x D)
    (fg : ∀ i : active x E, FGAt x (E i).stalk)
    {e : active x E → ι} (he : Function.Injective e)
    (heq : ∀ i : active x E, (E i).stalk x = (D (e i)).stalk x) :
    f.SNCAt x E := by
  obtain ⟨z, hc, hz⟩ := h.coord
  have ha (i : active x E) : x ∈ (D (e i)).support := by
    rw [mem_support_iff_stalk_ne_top, ← heq, ← mem_support_iff_stalk_ne_top]
    exact i.property
  exact of_coord fg hc (e := fun i ↦ ⟨_, ha i⟩)
    (fun _ _ hij ↦ he (congrArg Subtype.val hij)) fun i ↦ (heq i).trans (hz ⟨_, ha i⟩)

lemma SNCAt.of_eventually_eq [Finite κ] (h : f.SNCAt x D)
    {e : active x E → ι} (he : Function.Injective e)
    (heq : ∀ i : active x E, ∀ᶠ y in 𝓝 x, (E i).stalk y = (D (e i)).stalk y) :
    f.SNCAt x E :=
  h.of_stalk_eq (fun i ↦ (h.fgAt _).congr ((heq i).mono fun _ ↦ Eq.symm))
    he fun i ↦ (heq i).self_of_nhds

lemma SNCAt.restrict (h : f.SNCAt x D) {e : κ → ι} (he : Function.Injective e) :
    f.SNCAt x (D ∘ e) := by
  have := h.finite
  have := Finite.of_injective _ he
  exact h.of_eventually_eq (he.comp Subtype.val_injective) fun _ ↦ .of_forall fun _ ↦ rfl

lemma SNC.restrict (h : f.SNC D) {e : κ → ι} (he : Function.Injective e) :
    f.SNC (D ∘ e) := by
  have := h.finite
  have := Finite.of_injective _ he
  exact snc_iff.mpr fun x ↦ (h.sncAt x).restrict he

variable {g : S ⟶ T}

variable {i : Y ⟶ X} {p : Y ⟶ T} {y : Y}

/-- Active labels for the pullback family. -/
def activeComap (i : Y ⟶ X) (y : Y) (D : ι → X.IdealSheafData) :
    active y (fun k ↦ (D k).comap i) ≃ active (i y) D :=
  Equiv.subtypeEquivRight fun k ↦ by rw [support_comap]; rfl

lemma fg_comap {I : X.IdealSheafData} (h : FGAt (i y) I.stalk) :
    FGAt y (I.comap i).stalk :=
  (h.comap i y).congr (.of_forall fun _ ↦ (stalk_comap ..).symm)

lemma SNCAt.comap_of_coord (h : f.SNCAt (i y) D)
    (hc : ∀ z : active (i y) D → X.Os (i y),
      f.Coord (i y) z → p.Coord y (i.mapOs y ∘ z)) :
    p.SNCAt y (fun k ↦ (D k).comap i) := by
  have := h.finite
  obtain ⟨z, hz, ez⟩ := h.coord
  refine of_coord (fun k ↦ fg_comap (h.fgAt k)) (hc z hz)
    (activeComap i y D).injective fun k ↦ ?_
  have hk : (D k).stalk (i y) = _ := ez (activeComap i y D k)
  rw [stalk_comap, hk, Ideal.map_span, Set.image_singleton]
  rfl

lemma SNCAt.precomp (h : f.SNCAt (i y) D) (hi : i.SmoothAt y) :
    (i ≫ f).SNCAt y (fun k ↦ (D k).comap i) :=
  h.comap_of_coord fun _ hc ↦ hc.precomp hi

lemma SNC.precomp (h : f.SNC D) (i : Y ⟶ X) [Smooth i] :
    (i ≫ f).SNC (fun k ↦ (D k).comap i) :=
  have := h.finite
  snc_iff.mpr fun y ↦ (h.sncAt (i y)).precomp (i.smoothAt y)

variable {j : T ⟶ S}

section Cartier

open MvPolynomial

variable {R A : Type*} [CommRing R] [CommRing A] {a : R →+* A} {z : ι → A}

lemma SNCAt.principal (h : f.SNCAt x D) (k : ι) :
    PrincipalCartier ((D k).stalk x) := by
  by_cases hk : (D k).stalk x = ⊤
  · exact hk.symm ▸ PrincipalCartier.top
  · let i : active x D := ⟨k, (mem_support_iff_stalk_ne_top _).mpr hk⟩
    obtain ⟨w, hw, ew⟩ := h.coord
    exact ⟨w i, hw.mem_nonZeroDivisors i, ew i⟩

lemma SNC.isCartier (h : f.SNC D) (k : ι) : (D k).IsCartier :=
  ⟨h.fg k, fun x ↦ (h.sncAt x).principal k⟩

end Cartier

variable {B : κ → S.IdealSheafData}

section spread

/-! Descent through morphisms inducing isomorphisms on stalks,
for spreading out the SNC property. -/

open Scheme.pt

variable {A : Type u} [CommRing A] [IsLocalRing A]

lemma faithfullyFlat_mapOs (f : X ⟶ S) [Flat f] (x : X) :
    (f.mapOs x).FaithfullyFlat := by
  let := (f.mapOs x).toAlgebra
  have : Module.Flat (S.Os (f x)) (X.Os x) := Flat.stalkMap _ _
  have : IsLocalHom (algebraMap (S.Os (f x)) (X.Os x)) :=
    inferInstanceAs (IsLocalHom (f.mapOs x))
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

end spread

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Closed
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

namespace RingHom

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    {f : R →+* A} {g : A →+* B} {ι κ : Type*} {z : ι → A} {t : κ → A}

section Coord

variable [IsLocalRing A] [IsLocalRing B] [IsLocalHom g]

/-- Coordinate systems lift along local maps. -/
lemma FormalCoord.of_postcomp
    (h : (g.comp f).FormalCoord (g ∘ z))
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) :
    f.FormalCoord z := by
  refine (formalCoord_iff_surjective_evalPi hf ft g).mpr fun v => ?_
  obtain ⟨w, hw⟩ := h.surjective_evalPi (RingHom.id B) v
  exact ⟨Tangent.push (RingHom.id R) g rfl rfl w, hw⟩

open IsLocalRing

lemma UnramCoord.of_surjective (h : (g.comp f).UnramCoord (g ∘ z))
    (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) :
    f.UnramCoord (Sum.elim z t) := by
  let r := residue B
  rw [unramCoord_iff_injective_evalPi ft (r.comp g), injective_iff_map_eq_zero]
  intro v hv
  have ker_le : ker g ≤ ker v.dualHom := by
    rw [hk, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have ht : t i ∈ ker g := hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩
    exact mem_ker.mpr (TrivSqZeroExt.ext (by simp [mem_ker.mp ht]) (congrFun hv (.inr i)))
  let d := g.liftOfSurjective hg ⟨v.dualHom, ker_le⟩
  have e : d.comp g = v.dualHom := g.liftOfSurjective_comp ..
  obtain ⟨w, hw⟩ := Tangent.exists_dualHom (f := g.comp f) (x := r) d
    ((RingHom.cancel_right hg).mp (by rw [RingHom.comp_assoc, e, Tangent.red_comp_dualHom]))
    (by rw [← RingHom.comp_assoc, e, Tangent.dualHom_comp, RingHom.comp_assoc])
  rw [← hw] at e
  have he (a : A) : w (g a) = v a :=
    congrArg TrivSqZeroExt.snd (RingHom.congr_fun e a)
  have : w = 0 := h.ext_tangent fun i => (he _).trans (congrFun hv (.inl i))
  rw [this] at he
  exact Tangent.ext fun a => (he a).symm

omit [IsLocalHom g] in
lemma UnramCoord.ker_eq_of_quotient
    (h : f.UnramCoord (Sum.elim z t)) (hb : (g.comp f).FormalCoord (g ∘ z))
    (hg : Function.Surjective g) (fg : (ker g).FG) (ht : ∀ i, t i ∈ ker g) :
    ker g = Ideal.span (Set.range t) := by
  let J := Ideal.span (Set.range t)
  have hj : J ≤ ker g := Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ht i)
  let K := J ⊔ ker g * ker g
  let p := Ideal.Quotient.mk K
  have hK : K ≤ ker g := sup_le hj Ideal.mul_le_left
  let q := Ideal.Quotient.lift K g hK
  have e : q.comp p = g := rfl
  have nil : IsNilpotent (ker q) := by
    refine ⟨2, ?_⟩
    have eq : ker q = (ker g).map p := by
      exact (Ideal.map_comap_of_surjective p Ideal.Quotient.mk_surjective (ker q)).symm
    change _ = (⊥ : Ideal _)
    rw [eq, pow_two, ← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact le_sup_right
  obtain ⟨b, hp, he, hz⟩ := hb.lift (Ideal.Quotient.lift_surjective_of_surjective _ _ hg)
    nil (a := RingHom.id B) (r := p.comp f) rfl (p ∘ z) (fun _ => rfl)
  have eq : b.comp g = p := by
    refine h.ext nil (by rw [← RingHom.comp_assoc, hp, e]; rfl)
      (by rw [RingHom.comp_assoc, he]) (Sum.rec hz fun i => ?_)
    change b (g (t i)) = p (t i)
    rw [mem_ker.mp (ht i), map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show J ≤ K from le_sup_left) (Ideal.subset_span ⟨i, rfl⟩))).symm
  have hk : ker g ≤ K := by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change p a = 0
    rw [← eq, RingHom.comp_apply, mem_ker.mp ha, map_zero]
  refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot fg ?_ hk) hj
  rw [jacobson_eq_maximalIdeal _ bot_ne_top]
  exact le_maximalIdeal (ker_ne_top g)

lemma FormalChart.extract_ker
    (h : (g.comp f).FormalChart (g ∘ z)) (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (fg : (ker g).FG)
    (hk : ker g = Ideal.span (Set.range t)) :
    ∃ a : Fin (f.rdim - Nat.card ι) → κ,
      f.FormalChart (Sum.elim z (t ∘ a)) ∧ ker g = Ideal.span (Set.range (t ∘ a)) := by
  obtain ⟨a, ha⟩ := (h.formalCoord.of_postcomp hf ft).exists_chart_of_unramCoord ft
    (h.unramCoord.of_surjective ft hg hk)
  exact ⟨a, ha, ha.unramCoord.ker_eq_of_quotient h.formalCoord hg fg
    (fun i => hk.symm ▸ Ideal.subset_span ⟨_,rfl⟩)⟩

omit [IsLocalHom g] in
lemma FormalCoord.rdim_quotient (h : f.FormalCoord z) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    f.rdim = (g.comp f).rdim + Nat.card ι := by
  obtain ⟨u, hu⟩ := h.exists_chart ft
  rw [(hu.quotient hg hk).rdim_eq, Nat.card_fin, Nat.sub_add_cancel (h.card_le ft)]

lemma FormalChart.of_surjective
    (h : (g.comp f).FormalChart (g ∘ z))
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) [_root_.Finite κ]
    (le : (g.comp f).rdim + Nat.card κ ≤ f.rdim) :
    f.FormalChart (Sum.elim z t) := by
  have := (h.formalCoord.of_postcomp hf ft).finite ft
  exact (h.unramCoord.of_surjective ft hg hk).chart hf ft (by rw [Nat.card_sum, ← h.rdim_eq]; exact le)

lemma FormalCoord.of_surjective
    (h : (g.comp f).FormalCoord (g ∘ z))
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) [_root_.Finite κ]
    (le : (g.comp f).rdim + Nat.card κ ≤ f.rdim) :
    f.FormalCoord (Sum.elim z t) := by
  obtain ⟨u, hu⟩ := h.exists_chart (ft.comp (FiniteType.of_surjective g hg).essFiniteType)
  choose v hv using fun i => hg (u i)
  have h' : (g.comp f).FormalChart (g ∘ Sum.elim z v) := by
    convert hu using 1
    all_goals try with_reducible_and_instances rfl
    exact funext (Sum.rec (fun _ => rfl) hv)
  convert (h'.of_surjective hf ft hg hk le).formalCoord.restrict
    (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩) using 1
  all_goals try with_reducible_and_instances rfl
  exact funext (Sum.rec (fun _ => rfl) (fun _ => rfl))

lemma FormallySmooth.formalCoord_ker (h : (g.comp f).FormallySmooth)
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) [_root_.Finite κ]
    (le : (g.comp f).rdim + Nat.card κ ≤ f.rdim) :
    f.FormalCoord t :=
  ((formalCoord_empty.mpr h).of_surjective (z := Empty.elim) hf ft hg hk le).restrict (e := Sum.inr) Sum.inr_injective

lemma FormallySmooth.extract_ker
    (h : (g.comp f).FormallySmooth) (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (fg : (ker g).FG)
    (hk : ker g = Ideal.span (Set.range t)) :
    ∃ a : Fin (f.rdim - (g.comp f).rdim) → κ,
      f.FormalCoord (t ∘ a) ∧ ker g = Ideal.span (Set.range (t ∘ a)) := by
  obtain ⟨u, hu⟩ := h.exists_chart (ft.comp (FiniteType.of_surjective g hg).essFiniteType)
  choose z hz using fun i => hg (u i)
  have hc : (g.comp f).FormalChart (g ∘ z) := by convert hu using 1 <;> first | (with_reducible_and_instances rfl) | (exact funext hz)
  have he := hc.extract_ker hf ft hg fg hk
  rw [Nat.card_fin] at he
  obtain ⟨a, ha, eq⟩ := he
  exact ⟨a, ha.formalCoord.restrict (e := Sum.inr) Sum.inr_injective, eq⟩

lemma FormallySmooth.exists_formalCoord_ker
    (h : (g.comp f).FormallySmooth) (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (fg : (ker g).FG) :
    ∃ t : Fin (f.rdim - (g.comp f).rdim) → A,
      f.FormalCoord t ∧ ker g = Ideal.span (Set.range t) := by
  obtain ⟨a,h⟩ := h.extract_ker hf ft hg fg (t := ((↑) : ker g → A)) (by simp; exact (Ideal.span_eq _).symm)
  exact ⟨_,h⟩

end Coord
end RingHom

open CategoryTheory Topology
namespace AlgebraicGeometry.Scheme

universe u

variable {Z X S : Scheme.{u}} {f : X ⟶ S}

namespace Hom

open IdealSheafData

section FP

variable {i : Z ⟶ X} [IsClosedImmersion i]

lemma forall_fpAt_iff_affine {U : S.Opens} {V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) :
    (∀ x ∈ V, f.FPAt x) ↔ (f.appLE U V e).hom.FinitePresentation := by
  rw [← Sp.fp_map_iff, fp_iff_forall_fpAt]
  constructor
  · intro h x
    apply FPAt.of_comp (g := hU.fromSpec) _ (fpAt ..)
    rw [show Sp.map (f.appLE U V e).hom ≫ hU.fromSpec = hV.fromSpec ≫ f from
      hU.SpecMap_appLE_fromSpec f hV e]
    exact (fpAt ..).comp (h _ (hV.range_fromSpec.le (Set.mem_range_self x)))
  · intro h x hx
    obtain ⟨y, rfl⟩ := hV.range_fromSpec.ge hx
    apply FPAt.of_open
    rw [← hU.SpecMap_appLE_fromSpec f hV e]
    exact (h y).comp (fpAt ..)

lemma fp_iff_fg_ker_affine (U : X.affineOpens) :
    (∀ z, i z ∈ U.1 → i.FPAt z) ↔ (i.ker.ideal U).FG := by
  have e : (∀ z, i z ∈ U.1 → i.FPAt z) ↔ (i.appLE U.1 _ le_rfl).hom.FinitePresentation :=
    forall_fpAt_iff_affine U.2 (U.2.preimage i) le_rfl
  rw [e, i.ker_apply, appLE_eq_app]
  exact fp_iff_fg _ (i.app_surjective _ U.2)

lemma fp_iff_fg_ker : LocallyOfFinitePresentation i ↔ i.ker.FG := by
  rw [fp_iff_forall_fpAt]
  refine ⟨fun h U => (fp_iff_fg_ker_affine U).mp fun z _ => h z, fun h z => ?_⟩
  obtain ⟨U,hz⟩ := exists_mem_affine (i z)
  exact (fp_iff_fg_ker_affine U).mpr (h U) z hz

lemma fpAt_iff_fgAt_ker {z : Z} : i.FPAt z ↔ FGAt (i z) i.ker.stalk := by
  constructor
  · intro h
    have he := h.eventually
    rw [i.isClosedEmbedding.isInducing.nhds_eq_comap, Filter.eventually_comap] at he
    obtain ⟨U,hz,hu⟩ := refine_affine he
    exact (fg_ideal_iff U).mp ((fp_iff_fg_ker_affine U).mp fun z hz => hu _ hz z rfl) _ hz
  · intro h
    obtain ⟨U,hz,hu⟩ := refine_affine h.eventually
    exact (fp_iff_fg_ker_affine U).mpr ((fg_ideal_iff U).mpr hu) z hz

lemma FPAt.fg_ker_mapOs {z : Z} (h : i.FPAt z) : (RingHom.ker (i.mapOs z)).FG := by
  rw [← i.stalk_ker]
  exact (fpAt_iff_fgAt_ker.mp h).fg

end FP
end Hom

namespace Hom

variable {i : Z ⟶ X} [IsClosedImmersion i] {z : Z}
    {ι κ : Type*} {t : ι → X.Os (i z)} {s : κ → X.Os (i z)}

lemma Coord.closed (h : f.Coord (i z) t) (hi : i.FPAt z)
    (hk : i.ker.stalk (i z) = Ideal.span (Set.range t)) :
    (i ≫ f).SmoothAt z := by
  refine ⟨hi.comp h.fpAt, ?_⟩
  rw [comp_mapOs]
  exact h.formal.formallySmooth_quotient (i.stalkMap_surjective z)
    ((i.stalk_ker z).symm.trans hk)

lemma Coord.closed_sum (h : f.Coord (i z) (Sum.elim t s)) (hi : i.FPAt z)
    (hk : i.ker.stalk (i z) = Ideal.span (Set.range t)) :
    (i ≫ f).Coord z (i.mapOs z ∘ s) := by
  refine ⟨hi.comp h.fpAt, ?_⟩
  rw [comp_mapOs]
  exact h.formal.quotient (i.stalkMap_surjective z) ((i.stalk_ker z).symm.trans hk)

lemma SmoothAt.exists_coord_closed (h : (i ≫ f).SmoothAt z) (hf : f.SmoothAt (i z)) :
    ∃ t : Fin (f.rdim (i z) - (i ≫ f).rdim z) → X.Os (i z),
      f.Coord (i z) t ∧ i.ker.stalk (i z) = Ideal.span (Set.range t) := by
  have hh := h.formal
  unfold rdim
  rw [comp_mapOs] at hh ⊢
  obtain ⟨t, ht, he⟩ := hh.exists_formalCoord_ker hf.formal hf.fpAt.essFiniteType
    (i.stalkMap_surjective z) (h.fpAt.of_comp hf.fpAt).fg_ker_mapOs
  exact ⟨t, ⟨hf.fpAt, ht⟩, (i.stalk_ker z).trans he⟩

lemma _root_.RingHom.FormalCoord.of_same_span
    {R A : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    {p : R →+* A} {u : ι → A} {v : κ → A}
    (h : p.FormalCoord u) (ft : p.EssFiniteType)
    (hne : Ideal.span (Set.range u) ≠ ⊤) (he : Ideal.span (Set.range v) = Ideal.span (Set.range u))
    [_root_.Finite κ] (hle : Nat.card κ ≤ Nat.card ι) :
    p.FormalCoord v := by
  let I := Ideal.span (Set.range u)
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsLocalRing (A ⧸ I) := .of_surjective _ Ideal.Quotient.mk_surjective
  exact (h.formallySmooth_quotient Ideal.Quotient.mk_surjective (Ideal.mk_ker (I := I))).formalCoord_ker
    h.formallySmooth ft Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans he.symm)
    ((Nat.add_le_add_left hle _).trans (h.rdim_quotient ft Ideal.Quotient.mk_surjective Ideal.mk_ker).ge)

lemma Coord.of_same_span {x : X} {u : ι → X.Os x} {v : κ → X.Os x}
    (h : f.Coord x u) (hne : Ideal.span (Set.range u) ≠ ⊤)
    (he : Ideal.span (Set.range v) = Ideal.span (Set.range u))
    [Finite κ] (hle : Nat.card κ ≤ Nat.card ι) :
    f.Coord x v :=
  ⟨h.fpAt, h.formal.of_same_span h.fpAt.essFiniteType hne he hle⟩

end Hom

variable {ι κ : Type*} {x : X}

namespace IdealSheafData

lemma fgAt_iSup [Finite ι] {D : ι → X.IdealSheafData}
    (h : ∀ i, FGAt x (D i).stalk) : FGAt x (iSup D).stalk := by
  let := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (p := fun I : X.IdealSheafData => FGAt x I.stalk) ?_
    (fun _ a _ b => ?_) (fun i _ => h i)
  · exact (fgAt_bot x).congr (Filter.Eventually.of_forall fun _ => (stalk_bot _).symm)
  · exact (a.sup b).congr (Filter.Eventually.of_forall fun _ => (stalk_sup ..).symm)

lemma fg_iSup [Finite ι] {D : ι → X.IdealSheafData}
    (h : ∀ i, (D i).FG) : (iSup D).FG :=
  fg_iff.mpr fun _ => fgAt_iSup fun i => (h i).fgAt _

end IdealSheafData

namespace Hom
open IdealSheafData

variable {D : ι → X.IdealSheafData} {i : Z ⟶ X} [IsClosedImmersion i] {z : Z}

lemma SNCAt.exists_coord_range (h : f.SNCAt x D) {e : κ → ι}
    (he : Function.Injective e) (hx : x ∈ (⨆ j, D (e j)).support) :
    ∃ t : κ → X.Os x, f.Coord x t ∧
      (∀ j, (D (e j)).stalk x = Ideal.span {t j}) ∧
      (⨆ j, D (e j)).stalk x = Ideal.span (Set.range t) := by
  simp only [support_iSup, TopologicalSpace.Closeds.mem_iInf] at hx
  obtain ⟨u, hu, hh⟩ := h.coord
  let p (j : κ) : active x D := ⟨_, hx j⟩
  have hp : Function.Injective p := fun _ _ h => he (congrArg (fun i => i.val) h)
  refine ⟨_, hu.restrict hp, fun j => hh (p j), ?_⟩
  rw [stalk_iSup, Ideal.span_range_eq_iSup]
  exact iSup_congr fun j => hh (p j)

lemma SNC.smoothIdeal_range (h : f.SNC D) {e : κ → ι} (he : Function.Injective e) :
    f.SmoothIdeal (⨆ j, D (e j)) := by
  have := h.finite
  have := Finite.of_injective _ he
  refine ⟨fg_iSup (fun _ => h.fg _), fun x hx => ?_⟩
  obtain ⟨_, hc, -, he⟩ := (h.sncAt x).exists_coord_range he hx
  exact hc.smoothIdeal_coord he

lemma SNC.smoothIdeal_mem (h : f.SNC D) (j : ι) : f.SmoothIdeal (D j) := by
  simpa using h.smoothIdeal_range (e := fun _ : Unit => j)
    (Function.injective_of_subsingleton _)

lemma SNCAt.stratum_range {σ : Type*} (h : f.SNCAt (i z) D)
    {e : κ → ι} {m : σ → ι}
    (he : Function.Injective e) (hm : Function.Injective m) (hne : ∀ a b, e a ≠ m b)
    (hk : i.ker = ⨆ j, D (e j)) :
    (i ≫ f).SNCAt z (fun j => (D (m j)).comap i) := by
  have := h.finite
  have := Finite.of_injective _ he
  have := Finite.of_injective _ hm
  have fp : i.FPAt z := fpAt_iff_fgAt_ker.mpr (by
    rw [hk]
    exact fgAt_iSup fun j => h.fgAt (e j))
  let E := fun j => (D (m j)).comap i
  let p : κ ⊕ active z E → ι := Sum.elim e (m ∘ Subtype.val)
  have hp : Function.Injective p :=
    Sum.elim_injective.mpr ⟨he, hm.comp Subtype.val_injective, fun a b => hne a b⟩
  have hx : i z ∈ (⨆ j, D (p j)).support := by
    have hx : i z ∈ (⨆ j, D (e j)).support := hk ▸ mem_support_image
    simp only [support_iSup, TopologicalSpace.Closeds.mem_iInf] at hx ⊢
    refine Sum.rec hx fun j => ?_
    have hj : z ∈ ((D (m j)).comap i).support := j.2
    rw [support_comap] at hj
    exact hj
  obtain ⟨t, hc, ht, -⟩ := h.exists_coord_range hp hx
  have hc' : f.Coord (i z) (Sum.elim (t ∘ Sum.inl) (t ∘ Sum.inr)) := by
    convert hc using 1
    all_goals try with_reducible_and_instances rfl
    exact funext (Sum.rec (fun _ => rfl) (fun _ => rfl))
  refine ⟨inferInstance, fun j => ((h.fgAt (m j)).comap i z).congr
      (Filter.Eventually.of_forall fun _ => (stalk_comap ..).symm),
    _, hc'.closed_sum fp ?_, fun j => ?_⟩
  · rw [hk, stalk_iSup, Ideal.span_range_eq_iSup]
    exact iSup_congr fun j => ht (.inl j)
  · rw [stalk_comap, (show (D (m j)).stalk (i z) = _ from ht (.inr j)),
      Ideal.map_span, Set.image_singleton]
    rfl

lemma SNC.stratum_range {σ : Type*} (h : f.SNC D)
    {e : κ → ι} {m : σ → ι}
    (he : Function.Injective e) (hm : Function.Injective m) (hne : ∀ a b, e a ≠ m b)
    (hk : i.ker = ⨆ j, D (e j)) :
    (i ≫ f).SNC (fun j => (D (m j)).comap i) := by
  have := h.finite
  have := Finite.of_injective _ hm
  exact snc_iff.mpr fun _ => (h.sncAt _).stratum_range he hm hne hk

lemma SNC.stratum_one (h : f.SNC D) (j : ι) (hk : i.ker = D j) :
    (i ≫ f).SNC (fun j' : {i // i ≠ j} => (D j'.val).comap i) :=
  h.stratum_range (e := fun _ : Unit => j) (Function.injective_of_subsingleton _)
    Subtype.val_injective (fun _ b => b.2.symm) (by simpa)

end Hom
end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Difference
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.pt_conj _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite differences and partial derivatives in étale coordinates; critical points

Given a regular function `g` on `X`, on `X ×_S X`, locally along the diagonal,

  `g(x₁) - g(x₂) = ∑ i, (zᵢ(x₁) - zᵢ(x₂)) uᵢ(x₁,x₂)`

for any given étale coordinates `z` over `S` (see `Chart.exists_difference`).
Restricting `uᵢ` to the diagonal yields the i-th partial derivative.
This gives an algebraic proof of regularity of the stalkwise-defined raw
partial derivatives (`Chart.regAt_derivRaw`).

We also introduce predicates `Critical` at local-ring-valued points, and
`Morse` meaning nondegenerate critical point at field-valued points (though
we state the definitions and some lemmas generally). These are phrased via
tangent vectors for ease of functoriality under base change and étale maps.
See `Chart.critical_iff`, `Chart.morse_iff` for coordinate descriptions.
-/

section
noncomputable section

open CategoryTheory Limits Filter Topology

universe u

namespace RingHom

variable {R A k : Type*} [CommRing R] [CommRing A] [CommRing k]
  {ι : Type*} {f : R →+* A} {z : ι → A}

open Classical in
/-- Partial derivative in the chart `z`, or 0 outside the formal chart case. -/
def partDeriv (f : R →+* A) (z : ι → A) (i : ι) : f.Tangent (RingHom.id A) :=
  if h : f.FormalChart z then
    ((h.bijective_evalPi (RingHom.id A)).2 (fun j ↦ if i = j then 1 else 0)).choose
  else 0

def partDir (f : R →+* A) (x : A →+* k) (z : ι → A) (i : ι) : f.Tangent x :=
  Tangent.map x (f.partDeriv z i)

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {ι : Type*} {x : X}
  {A : Type u} [CommRing A] [IsLocalRing A] {p : X.pt A}

namespace Tangent

variable (v : f.Tangent p)

@[simp] lemma raw_neg (s : X.Raw) : v.raw (-s) = -v.raw s := map_neg v (s _)

@[simp] lemma raw_sum (s : Finset ι) (t : ι → X.Raw) :
    v.raw (∑ i ∈ s, t i) = ∑ i ∈ s, v.raw (t i) := by simp [raw]

end Tangent

/-- Raw partial derivative as a derivation of raw rings. Useful on
the locus where `z` gives a chart. -/
def derivRaw (f : X ⟶ S) (z : ι → X.Raw) (i : ι) :
    f.rawMap.Tangent (RingHom.id X.Raw) :=
  .mk (fun g x ↦ (f.mapOs x).partDeriv (fun j ↦ z j x) i (g x))
    (fun g h ↦ funext fun x ↦ map_add _ (g x) (h x))
    (fun g h ↦ funext fun x ↦ RingHom.Tangent.leibniz _ (g x) (h x))
    (fun r ↦ funext fun x ↦ RingHom.Tangent.base _ (r (f x)))

variable (f) (z : ι → X.Raw)

/-- Tangent along a coordinate direction (if `z` gives a chart). -/
def coordDir (p : X.pt A) (i : ι) : f.Tangent p :=
  (f.mapOs p.support).partDir p.evalOs (fun j ↦ z j p.support) i

variable {f}

/-! ## Finite differences -/

open Scheme.pt

variable {W : Scheme.{u}} {a b : W ⟶ X} {d : X ⟶ W}

section fintype

variable [Fintype ι]

/-- Finite-difference identity at `y` expressing `g(a) - g(b)` as a linear
combination of the `zᵢ(a) - zᵢ(b)`. -/
def DifferenceAt (a b : W ⟶ X) (y : W) (z : ι → X.Raw) (g : X.Raw) (u : ι → W.Raw) : Prop :=
  a.rawMap g y - b.rawMap g y =
    ∑ i, (a.rawMap (z i) y - b.rawMap (z i) y) * u i y

end fintype

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_Dimension
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A : Type u} [CommRing A] {k : Type u} [Field k]

lemma topologicalKrullDim_sp (A : Type u) [CommRing A] :
    topologicalKrullDim (Sp A) = ringKrullDim A :=
  (Scheme.topologicalKrullDim_eq _).trans
    ((Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum _)).trans
      Order.krullDim_orderDual)

/-- Residual transcendence degree. -/
def Scheme.Hom.resTrdeg (f : X ⟶ Sp k) (x : X) : ℕ∞ :=
  (f.pt (X.ptRes x)).toRingHom.trdegENat

lemma Scheme.Hom.resTrdeg_comp (i : X ⟶ Y) (f : Y ⟶ Sp k) (x : X) :
    (i ≫ f).resTrdeg x = f.resTrdeg (i x) + (i.mapRes x).trdegENat := by
  rw [resTrdeg, ← pt.mapRes_comp_pt_ptRes, RingHom.trdegENat_comp_field, resTrdeg]

lemma Scheme.Hom.resTrdeg_comp_of_isPreimmersion (i : X ⟶ Y) [IsPreimmersion i]
    (f : Y ⟶ Sp k) (x : X) :
    (i ≫ f).resTrdeg x = f.resTrdeg (i x) := by
  rw [resTrdeg_comp, RingHom.trdegENat_of_surjective (i.bijective_mapRes x).surjective, add_zero]

namespace Sp

set_option backward.isDefEq.respectTransparency false in
lemma height_eq_ringKrullDim (x : Sp A) :
    (Order.height x : WithBot ℕ∞) = ringKrullDim (A ⧸ x.asIdeal) := by
  let i := map (Ideal.Quotient.mk x.asIdeal)
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let η : Sp (A ⧸ x.asIdeal) := ⟨⊥, inferInstance⟩
  have e : i η = x := PrimeSpectrum.ext (Ideal.mk_ker)
  rw [← topologicalKrullDim_sp, Scheme.dim_eq_height (x := η) (fun y =>
      (specOrderIsoPrimeSpectrum _).le_iff_le.mp (show ⊥ ≤ y.asIdeal from bot_le)),
    ← i.height_of_isClosedImmersion, e]

lemma presentation (f : Sp A ⟶ Sp k) [LocallyOfFiniteType f] :
    ∃ g : k →+* A, g.FiniteType ∧ map g = f := by
  let a : (Sp k).pt A := ⟨f⟩
  have e : map a.toRingHom = f := congrArg Scheme.pt.hom (pt_toRingHom a)
  exact ⟨_, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom a.toRingHom) |>.mp (show LocallyOfFiniteType (map _) from e.symm ▸ inferInstance), e⟩

set_option backward.isDefEq.respectTransparency false in
lemma height_affine (f : Sp A ⟶ Sp k) [LocallyOfFiniteType f] (x : Sp A) :
    Order.height x = f.resTrdeg x := by
  obtain ⟨g,hg,rfl⟩ := presentation f
  let := g.toAlgebra
  have : Algebra.FiniteType k A := hg
  let P : Ideal A := x.asIdeal
  let q := algebraMap k (A ⧸ P)
  let j := algebraMap (A ⧸ P) P.ResidueField
  have e : (resEquiv x).toRingHom.comp ((map g).pt ((Sp A).ptRes x)).toRingHom = j.comp q := by
    rw [map_pt, toRingHom_pt]
    ext t
    change resEquiv x _ = j (algebraMap _ _ t)
    rw [RingHom.comp_apply, resEquiv_ptRes, IsScalarTower.algebraMap_apply k A (A ⧸ P)]
    exact IsScalarTower.algebraMap_apply A (A ⧸ P) P.ResidueField _
  have ej : j.trdegENat = 0 := by
    have := IsLocalization.isAlgebraic P.ResidueField (nonZeroDivisors (A ⧸ P))
    rw [RingHom.trdegENat_algebraMap, trdeg_eq_zero, map_zero]
  have h := congrArg RingHom.trdegENat e
  rw [RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (show Function.Surjective (resEquiv x).toRingHom
      from (resEquiv x).surjective),
    RingHom.trdegENat_comp _ _ q.injective (IsFractionRing.injective ..),
    ej, add_zero, add_zero] at h
  rw [Scheme.Hom.resTrdeg, h, ← WithBot.coe_eq_coe, height_eq_ringKrullDim,
    Algebra.FiniteType.ringKrullDim_eq_trdeg k, RingHom.trdegENat_algebraMap]

lemma finite_affine (f : Sp A ⟶ Sp k) [LocallyOfFiniteType f] :
    topologicalKrullDim (Sp A) < ⊤ := by
  obtain ⟨g,hg,rfl⟩ := presentation f
  let := g.toAlgebra
  have : Algebra.FiniteType k A := hg
  rw [topologicalKrullDim_sp]
  exact Algebra.FiniteType.ringKrullDim_lt_top k A

lemma altitude_affine [IsIntegral (Sp A)] (f : Sp A ⟶ Sp k) [LocallyOfFiniteType f]
    (x : Sp A) :
    ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) =
      topologicalKrullDim (Sp A) := by
  obtain ⟨g,hg,rfl⟩ := presentation f
  let := g.toAlgebra
  have : Algebra.FiniteType k A := hg
  have : IsDomain A := (affine_isIntegral_iff (.of A)).mp ‹_›
  rw [topologicalKrullDim_sp, ← Order.height_orderIso (specOrderIsoPrimeSpectrum _) x,
    ← Order.coheight_orderIso (specOrderIsoPrimeSpectrum _) x, add_comm]
  exact Algebra.FiniteType.height_add_coheight_eq k x

end Sp

namespace Scheme.Hom

lemma through_affine (x : X) :
    ∃ (A : CommRingCat.{u}) (i : Sp A ⟶ X), IsOpenImmersion i ∧ x ∈ Set.range i := by
  obtain ⟨j,y,rfl⟩ := X.affineCover.exists_eq x
  exact ⟨_, X.affineCover.f j, inferInstanceAs (IsOpenImmersion (X.affineCover.f j)), y, rfl⟩

variable (f : X ⟶ Sp k) [LocallyOfFiniteType f]

lemma strictMono_resTrdeg : StrictMono f.resTrdeg := by
  intro x y h
  obtain ⟨A,i,hi,a,rfl⟩ := through_affine x
  obtain ⟨b,rfl⟩ := (show y ⤳ i a from h.le).mem_open i.isOpenEmbedding.isOpen_range
    (Set.mem_range_self a)
  rw [← i.resTrdeg_comp_of_isPreimmersion, ← i.resTrdeg_comp_of_isPreimmersion,
    ← Sp.height_affine, ← Sp.height_affine]
  refine Order.height_strictMono (i.lt_iff_of_isPreimmersion.mp h) ?_
  exact WithBot.coe_lt_coe.mp (lt_of_le_of_lt (height_le_dim a) (Sp.finite_affine (i ≫ f)))

lemma height_eq_resTrdeg (x : X) : Order.height x = f.resTrdeg x := by
  refine le_antisymm ?_ ?_
  · simpa using Order.height_le_height_apply_of_strictMono _ f.strictMono_resTrdeg x
  · obtain ⟨A,i,hi,a,rfl⟩ := through_affine x
    rw [← i.resTrdeg_comp_of_isPreimmersion, ← Sp.height_affine]
    exact i.height_le_of_isPreimmersion _

lemma height_eq_trdeg (x : X) : Order.height x =
    (f.pt (X.ptRes x)).toRingHom.trdegENat :=
  f.height_eq_resTrdeg x

include f
lemma height_add (i : Y ⟶ X) [LocallyOfFiniteType i] (y : Y) :
    Order.height (i y) + (i.mapRes y).trdegENat = Order.height y := by
  rw [height_eq_resTrdeg f, height_eq_resTrdeg (i ≫ f), resTrdeg_comp]

lemma height_apply_le (i : Y ⟶ X) [LocallyOfFiniteType i] (y : Y) :
    Order.height (i y) ≤ Order.height y :=
  (f.height_add i y).le.trans' le_self_add

lemma height_eq_of_isPreimmersion (i : Y ⟶ X) [IsPreimmersion i] [LocallyOfFiniteType i]
    (y : Y) :
    Order.height (i y) = Order.height y :=
  le_antisymm (f.height_apply_le i y) (i.height_le_of_isPreimmersion y)

lemma height_eq_of_isOpenImmersion (i : Y ⟶ X) [IsOpenImmersion i] (y : Y) :
    Order.height (i y) = Order.height y :=
  f.height_eq_of_isPreimmersion i y

lemma height_add_coheight [IsIntegral X] (x : X) :
    ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) = topologicalKrullDim X := by
  obtain ⟨A,i,hi,a,rfl⟩ := through_affine x
  have : Nonempty (Sp A) := ⟨a⟩
  have := isIntegral_of_isOpenImmersion i
  obtain ⟨η,hη⟩ := (show (⊤ : X) ⤳ i a from show i a ≤ ⊤ by exact le_top).mem_open i.isOpenEmbedding.isOpen_range
    (Set.mem_range_self a)
  rw [f.height_eq_of_isOpenImmersion, coheight_eq_of_isOpenImmersion,
    Sp.altitude_affine (i ≫ f), Scheme.dim_eq_height (x := η)]
  · rw [← f.height_eq_of_isOpenImmersion i, hη, Scheme.dim_eq_height (x := (⊤ : X)) (fun _ => le_top)]
  · intro b
    rw [← i.le_iff_of_isPreimmersion, hη]
    exact le_top

end Scheme.Hom

open Scheme.IdealSheafData TopologicalSpace

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_RegularSmooth
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

lemma FormalCoord.linearIndependent_jet (x : ι → maximalIdeal A)
    (h : f.FormalCoord (fun i => (x i).val)) :
    LinearIndependent (ResidueField A) (fun i => jet A (x i)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨v,hv⟩ := h.surjective_evalPi (residue A) (fun j => if j = i then 1 else 0)
  obtain ⟨d,hd⟩ := v.exists_jetDual
  have e (j) : d (jet A (x j)) = if j = i then 1 else 0 := (hd _).trans (congrFun hv j)
  simpa [map_smul,e,smul_eq_mul,hi] using congrArg d hg

end Cotangent

end RingHom

namespace RingHom

section Quotient

variable {R P A : Type*} [CommRing R] [CommRing P] [CommRing A]
    [IsRegularLocalRing P] {f : R →+* P}

lemma FormallySmooth.quotient_regular [IsLocalRing A]
    (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    {g : P →+* A} (hs : Function.Surjective g) (hg : (g.comp f).FormallySmooth) :
    IsRegularLocalRing A ∧ f.rdim = (ker g).cotangentRank + (g.comp f).rdim := by
  have := IsLocalHom.of_surjective _ hs
  obtain ⟨t,h,he⟩ := hg.exists_formalCoord_ker hf ft hs (Ideal.fg_of_isNoetherianRing _)
  let x := fun i => (⟨t i, le_maximalIdeal (ker_ne_top g) (he.ge (Ideal.subset_span ⟨i,rfl⟩))⟩ :
    maximalIdeal P)
  have hi := h.linearIndependent_jet x
  have he' : ker g = Ideal.span (Set.range fun i => (x i).val) := he
  constructor
  · have : IsRegularLocalRing (P ⧸ ker g) := by rw [he']; exact .quotient_span x hi
    exact .of_ringEquiv (quotientKerEquivOfSurjective hs)
  · rw [he', Ideal.cotangentRank, Ideal.cotangentImage_span_range, finrank_span_eq_card hi,
      add_comm, ← Nat.card_eq_fintype_card]
    exact h.rdim_quotient ft hs he

end Quotient

section Polynomial

universe u
variable {k : Type u} [Field k] {n : ℕ}

local notation "M" => MvPolynomial (Fin n) k

open AlgebraicGeometry

lemma polynomial (p : Ideal M) [p.IsPrime] :
    let P := Localization.AtPrime p
    let f := algebraMap k P
    f.FormallySmooth ∧ f.EssFiniteType ∧
      f.rdim = ((residue P).comp f).trdegENat + (embeddingDim P : ℕ∞) := by
  intro P f
  have ec := IsScalarTower.algebraMap_eq k M P
  have hc : f.FormalChart ((algebraMap M P) ∘ MvPolynomial.X) := by
    rw [show f = _ from ec]
    exact (formalChart_X ..).postcomp (formallyEtale_algebraMap.mpr
      (Algebra.FormallyEtale.of_isLocalization p.primeCompl))
  refine ⟨hc.formallySmooth, essFiniteType_algebraMap.mpr ?_, ?_⟩
  · exact Algebra.EssFiniteType.comp k M P
  rw [hc.rdim_eq, Nat.card_fin]
  let x : Sp M := ⟨p,inferInstance⟩
  let g := Sp.map (algebraMap k M)
  have : LocallyOfFiniteType g := HasRingHomProperty.Spec_iff.mpr
    (finiteType_algebraMap.mpr inferInstance)
  have eh := g.height_eq_trdeg x
  have ed := g.height_add_coheight x
  let e : _ ≃+* ResidueField P := Sp.resEquiv x
  have h : (residue P).comp f = e.toRingHom.comp (g.pt ((Sp M).ptRes x)).toRingHom := by
    unfold g f
    rw [Sp.map_pt, Sp.toRingHom_pt, ec]
    ext a
    exact (Sp.resEquiv_ptRes x _).symm
  rw [h, trdegENat_comp_field, trdegENat_of_surjective
    (show Function.Surjective e.toRingHom from e.surjective), add_zero, ← eh]
  have hc' : Order.coheight x = embeddingDim P := by
    rw [← idealHeight_eq_coheight, ← WithBot.coe_eq_coe, WithBot.coe_natCast,
      ← IsRegularLocalRing.dim_eq]
    exact (IsLocalization.AtPrime.ringKrullDim_eq_height p P).symm
  rw [← hc', ← WithBot.coe_eq_coe, ed, topologicalKrullDim_sp]
  simp

end Polynomial

section Field

variable {k A : Type*} [Field k] [CommRing A] {f : k →+* A}

lemma FormallySmooth.regular_dimension [IsLocalRing A]
    (h : f.FormallySmooth) (ft : f.EssFiniteType) :
    IsRegularLocalRing A ∧ (f.rdim : ℕ∞) =
      ((residue A).comp f).trdegENat + embeddingDim A := by
  let := f.toAlgebra
  have : Algebra.EssFiniteType k A := ft
  obtain ⟨n,p,hp,u,hs⟩ := Algebra.EssFiniteType.exists_local_presentation k A
  let P := Localization.AtPrime p
  let r := algebraMap k P
  let g := u.toRingHom
  have hsur : Function.Surjective g := hs
  have he : g.comp r = f := RingHom.ext (fun a => u.commutes a)
  obtain ⟨hr,hft,hd⟩ := polynomial p
  obtain ⟨reg,e⟩ := hr.quotient_regular hft hsur (by rwa [he])
  have := IsLocalHom.of_surjective g hsur
  have hek : (residue A).comp f = (ResidueField.map g).comp ((residue P).comp r) := by
    rw [← he]
    ext
    exact (ResidueField.map_residue g _).symm
  refine ⟨reg, ?_⟩
  rw [hek, trdegENat_comp_field,
    trdegENat_of_surjective (surjective_residueField_map g hsur), add_zero]
  rw [e, he, Nat.cast_add, embeddingDim_eq g hsur, Nat.cast_add, add_left_comm] at hd
  simpa using! hd

lemma FormallySmooth.isRegularLocalRing [IsLocalRing A]
    (h : f.FormallySmooth) (ft : f.EssFiniteType) : IsRegularLocalRing A :=
  (h.regular_dimension ft).1

end Field

end RingHom
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_DimensionSmooth
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regularity and relative dimension of smooth schemes

For points over fields: smooth implies regular; converse over perfect fields.
Relative dimension equals dimension plus codimension.

Also:
* coordinate-vs-cotangent-space criterion;
* relative dimension formula over more general noetherian bases;
* irreducible components of smooth schemes are open.
-/

section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {x : X} {ι : Type*}
variable {R : Type u} [CommRing R] {k : Type u} [Field k]

namespace Scheme

namespace Hom

section Affine

variable {f : X ⟶ Sp R}

lemma smoothAt_affine_iff :
    f.SmoothAt x ↔ f.FPAt x ∧ (f.pt (X.ptOs x)).toRingHom.FormallySmooth := by
  rw [← coord_empty (z := Empty.elim), Sp.coord_iff, RingHom.formalCoord_empty]

lemma SmoothAt.formal_affine (h : f.SmoothAt x) :
    (f.pt (X.ptOs x)).toRingHom.FormallySmooth :=
  (smoothAt_affine_iff.mp h).2

set_option backward.isDefEq.respectTransparency false in
lemma FPAt.essFiniteType_affine (h : f.FPAt x) :
    (f.pt (X.ptOs x)).toRingHom.EssFiniteType := by
  rw [Sp.toRingHom_pt_ptOs]
  refine RingHom.EssFiniteType.comp ?_ h.essFiniteType
  let p : PrimeSpectrum R := f x
  let := p.isPrime
  let := ((Sp R).ptOs (f x)).toRingHom.toAlgebra
  have : IsLocalization p.asIdeal.primeCompl _ := Sp.isLocalization_ptOs (f x)
  exact Algebra.EssFiniteType.of_isLocalization _ p.asIdeal.primeCompl

end Affine

section Field

variable {f : X ⟶ Sp k}

lemma SmoothAt.isRegularLocalRing (h : f.SmoothAt x) :
    IsRegularLocalRing (X.Os x) :=
  h.formal_affine.isRegularLocalRing h.fpAt.essFiniteType_affine

lemma SmoothAt.isDomain (h : f.SmoothAt x) :
    IsDomain (X.Os x) :=
  have := h.isRegularLocalRing
  IsRegularLocalRing.isDomain _

end Field

end Hom

namespace Hom
variable (f : X ⟶ Sp k) [Smooth f]
include f

lemma isDomain_os (x : X) : IsDomain (X.Os x) :=
  (f.smoothAt x).isDomain

end Hom
end Scheme
end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Smooth_SNCExponent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exponents of monomials in SNC divisors -/

section

open CategoryTheory
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

universe u

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X}
variable {ι : Type*} {D : ι → X.IdealSheafData} {a : ι → X.Os x}

lemma SNCAt.generator_regular (h : f.SNCAt x D) (i : ι) {b : X.Os x}
    (hb : (D i).stalk x = Ideal.span {b}) : b ∈ (X.Os x)⁰ :=
  (h.principal i).of_le_span hb.le

/-- A product of powers in other labels doesn't vanish on a given label. -/
lemma SNCAt.monomial_stratum (h : f.SNCAt x D)
    (ha : ∀ i, (D i).stalk x = Ideal.span {a i}) (n : ι → ℕ)
    {i : ι} (hi : x ∈ (D i).support) {s : Finset ι} (hs : i ∉ s) :
    (∏ j ∈ s, a j ^ n j) ∉ (D i).stalk x := by
  obtain ⟨y, rfl⟩ := (D i).range_subschemeι.ge hi
  rw [← ker_mapOs_subschemeι, RingHom.mem_ker, map_prod]
  refine nonZeroDivisors.ne_zero (prod_mem fun j hj => ?_)
  rw [map_pow]
  have h' := h.stratum_range
    (e := fun _ : Unit => i) (m := fun _ : Unit => j)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    (fun _ _ e => hs (e ▸ hj)) (by simp [ker_subschemeι])
  exact pow_mem (h'.generator_regular () (by
    rw [stalk_comap, ha, Ideal.map_span, Set.image_singleton])) _

/-- Monomial divisibility is measured by exponents at all active labels. -/
lemma SNCAt.monomial_dvd [Fintype ι] (h : f.SNCAt x D)
    (ha : ∀ i, (D i).stalk x = Ideal.span {a i}) (n m : ι → ℕ) :
    (∏ i, a i ^ n i) ∣ (∏ i, a i ^ m i) ↔ ∀ i, x ∈ (D i).support → n i ≤ m i := by
  classical
  refine ⟨fun hd i hi => ?_, fun hm => Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => ?_)⟩
  · by_contra! hlt
    have hb : a i ^ (m i + 1) ∣ (∏ i, a i ^ m i) :=
      (pow_dvd_pow (a i) hlt).trans ((Finset.dvd_prod_of_mem (fun j => a j ^ n j)
        (Finset.mem_univ i)).trans hd)
    obtain ⟨c, hc⟩ := hb
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), pow_succ, mul_assoc] at hc
    rw [mul_cancel_left_mem_nonZeroDivisors
      (pow_mem (h.generator_regular i (ha i)) _)] at hc
    apply h.monomial_stratum ha m hi (Finset.notMem_erase _ _)
    rw [hc, ha]
    exact Ideal.mem_span_singleton'.mpr ⟨c, mul_comm _ _⟩
  · by_cases hi : x ∈ (D i).support
    · exact pow_dvd_pow _ (hm i hi)
    · rw [mem_support_iff_stalk_ne_top, ha, not_ne_iff, Ideal.span_singleton_eq_top] at hi
      exact (hi.pow _).dvd

end AlgebraicGeometry.Scheme.Hom
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Topos_CxSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complexes of sheaves and arrows

`CxSh.Hom` = chain map.
`CxSh.Arrow A B` = over a geometric map `base` **from B's site to A's site**;
sends sections of A to sections of B (over pulled-back domains).
`Sh.Piece f U V` = over `f : Geom S T`, a morphism **from V to the
inverse image of U**. Thus an Arrow and a Piece with the same orientations
give a section map from sections of A over U to sections of B over V.

No boundedness conventions in this file.
-/

section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

universe u v
variable {S : Site} {T : Site} {R : Site} {Q : Site}

structure CxSh (S : Site.{u}) where
  stalk : S.pt → Cx.{v}
  sheets (i : ℤ) : Sheets (fun p => (stalk p).E i)
  additive (i : ℤ) : (sheets i).Additive
  d_map {i j} (h : i+1=j) : (sheets i).Map (sheets j) (fun p => (stalk p).d h)

attribute [instance] CxSh.additive

namespace CxSh

@[implicit_reducible]
def term (A : CxSh S) (i : ℤ) : AbSh S :=
  ⟨_, A.sheets i, A.additive i⟩

structure Hom (A : CxSh S) (B : CxSh S) where
  app (p : S.pt) : A.stalk p ⟶ₖ B.stalk p
  map (i : ℤ) : (A.sheets i).Map (B.sheets i) (fun p => (app p).f i)

namespace Hom

variable {A : CxSh S} {B : CxSh S} {C : CxSh S} {D : CxSh S}

lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {f g : A.Hom B} (h : ∀ p, f.app p = g.app p) : f = g :=
  app_injective (funext h)

def id (A : CxSh S) : A.Hom A :=
  ⟨fun _ => .id _, fun _ => .id _⟩

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun p => (g.app p).comp (f.app p), fun i => (g.map i).comp (f.map i)⟩

@[simp] lemma id_app (p : S.pt) : (id A).app p = .id _ := rfl

@[simp] lemma comp_app (g : B.Hom C) (f : A.Hom B) (p : S.pt) :
    (g.comp f).app p = (g.app p).comp (f.app p) := rfl

@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl

instance instZero : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ _ _ => Sheets.good_zero _ _⟩⟩

instance instAdd : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun i _ _ hs => (f.map i hs).add (g.map i hs)⟩⟩

instance instNeg : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun i _ _ hs => (f.map i hs).neg⟩⟩

instance instSub : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun i _ _ hs => (f.map i hs).sub (g.map i hs)⟩⟩

instance instSMulNat : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun i _ _ hs => (f.map i hs).nsmul n⟩⟩

instance instSMulInt : SMul ℤ (A.Hom B) :=
  ⟨fun z f => ⟨z • f.app, fun i _ _ hs => (f.map i hs).zsmul z⟩⟩

@[simp] lemma zero_app : (0 : A.Hom B).app = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f-g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : A.Hom B) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : A.Hom B) : (z • f).app = z • f.app := rfl

end Hom

end CxSh

@[implicit_reducible]
def Geom.pullCx (f : Geom S T) (A : CxSh T) : CxSh S where
  stalk p := A.stalk (f p)
  sheets i := f.pullSheets (A.sheets i)
  additive i := f.pull_additive (A.sheets i)
  d_map h := f.pull_map (A.d_map h)

namespace CxSh

structure Arrow (A : CxSh T) (B : CxSh S) where
  base : Geom S T
  app (p : S.pt) : A.stalk (base p) ⟶ₖ B.stalk p
  map (i : ℤ) : (base.pullSheets (A.sheets i)).Map (B.sheets i)
    (fun p => (app p).f i)

@[implicit_reducible]
def Hom.arrow {A : CxSh S} {B : CxSh S} (u : A.Hom B) : A.Arrow B where
  base := .id _
  app := u.app
  map i := by rw [Geom.pull_id]; exact u.map i

namespace Arrow

variable {A : CxSh T} {B : CxSh S} {C : CxSh R} {D : CxSh Q}

lemma ext {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p, HEq (f.app p) (g.app p)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => eq_of_heq (ha p)
  rfl

@[implicit_reducible]
def ofHom (f : Geom S T) (u : (f.pullCx A).Hom B) : A.Arrow B :=
  ⟨f, u.app, u.map⟩

@[implicit_reducible]
def id (A : CxSh T) : A.Arrow A := (Hom.id A).arrow

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  base := u.base.comp v.base
  app p := (v.app p).comp (u.app (v.base p))
  map i := (u.map i).pull_trans (v.map i)

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  ext (Geom.comp_id _) fun _ => .refl _

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  ext (Geom.id_comp _) fun _ => .refl _

end Arrow

@[implicit_reducible]
def sectionCx (A : CxSh S) (U : Sh S) : Cx where
  E i := AddCommGrpCat.of (U.sheets.Hom (A.sheets i))
  d h := {
    toFun := fun x => ⟨fun p y => (A.stalk p).d h (x p y), (A.d_map h).comp x.map⟩
    map_zero' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_zero _)
    map_add' := fun _ _ => Sheets.Hom.ext (funext fun _ => funext fun _ => map_add _ _ _) }
  d_d _ _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => Cx.d_d ..)

end CxSh

namespace Sh

structure Piece (f : Geom S T) (U : Sh T) (V : Sh S) where
  app (p : S.pt) : V p → U (f p)
  map : V.sheets.Map (f.pullSheets U.sheets) app

namespace Piece

variable {f : Geom S T} {g : Geom R S}
variable {U : Sh T} {V : Sh S} {W : Sh R}

@[ext] lemma ext {i j : Piece f U V} (h : ∀ p x, i.app p x = j.app p x) : i = j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  obtain rfl : i = j := funext fun p => funext (h p)
  rfl

end Piece

end Sh

namespace CxSh

variable {U : Sh T} {V : Sh S}
variable {A : CxSh T} {B : CxSh S}

def sectionEval (A : CxSh T) (U : Sh T) (p : T.pt) (x : U p) :
    A.sectionCx U ⟶ₖ A.stalk p where
  f i := Sheets.evalAdd _ (A.sheets i) p x
  comm _ _ := rfl

lemma section_ext {i : ℤ} {s t : (A.sectionCx U).E i}
    (h : ∀ p x, (A.sectionEval U p x).f i s = (A.sectionEval U p x).f i t) : s = t :=
  Sheets.Hom.ext (funext fun p => funext (h p))

lemma map_sectionEval {i : ℤ} (s : (A.sectionCx U).E i) :
    U.sheets.Map (A.sheets i) (fun p x => (A.sectionEval U p x).f i s) :=
  Sheets.Hom.map s

def mkSection (A : CxSh T) {i : ℤ} (s : ∀ p, U p → (A.stalk p).E i)
    (hs : U.sheets.Map (A.sheets i) s) : (A.sectionCx U).E i :=
  ⟨s, hs⟩

namespace Arrow

def onSection (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    A.sectionCx U ⟶ₖ B.sectionCx V where
  f i := {
    toFun := fun s =>
      B.mkSection
        (fun p x => (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i s))
        (((u.map i).comp (u.base.pull_map (A.map_sectionEval s))).comp k.map)
    map_zero' := by
      apply section_ext
      intro p x
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i 0) = _
      rw [map_zero, map_zero, map_zero]
    map_add' := by
      intro s t
      apply section_ext
      intro p x
      rw [map_add]
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i (s+t)) = _
      rw [map_add, map_add]
      rfl }
  comm h s :=
    section_ext fun p x => (u.app p).comm h _

end Arrow

@[implicit_reducible]
def const (S : Site) (X : Cx) : CxSh S where
  stalk _ := X
  sheets i := Sheets.const S (X.E i)
  additive _ := Sheets.const_additive S _
  d_map _ := Sheets.map_const S _

@[implicit_reducible]
def Arrow.const (f : Geom S T) {X : Cx} {Y : Cx} (u : X ⟶ₖ Y) :
    (CxSh.const T X).Arrow (CxSh.const S Y) where
  base := f
  app _ := u
  map i := by
    change (f.pullSheets (Sheets.const _ _)).Map (Sheets.const _ _) _
    rw [f.pull_const]
    exact Sheets.map_const S (u.f i)

end CxSh
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Topos_AbArrow
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arrows on abelian sheaves; low-degree Godement cochains

Abelian sheaf maps API patterned on `CxSh`. `AbSh.D0`, `D1`, `D2`
explicit discontinuous cochains in Godement degrees 0,1,2.

`δ0` has sign global minus coaction; `δ1` alternates global minus
duplication plus coaction. The comparison with the actual Godement
total complex is developed separately. Includes naturality, exactness
(vertical), `Hom.Connecting` (connecting cocycle in degree 1, sign +δ).
Also `AbSh.sub` for open subgroups and `AbSh.Hom.kernel`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function Site

variable {S : Site} {T : Site} {R : Site} {Q : Site}

namespace AbSh

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S} {D : AbSh S}

def id (A : AbSh S) : A.Hom A :=
  ⟨fun _ => .id _, .id _⟩

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun p => (g.app p).comp (f.app p), g.map.comp f.map⟩

@[simp] lemma id_app (p : S.pt) : (id A).app p = .id _ := rfl

@[simp] lemma comp_app (g : B.Hom C) (f : A.Hom B) (p : S.pt) :
    (g.comp f).app p = (g.app p).comp (f.app p) := rfl

@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl

instance instZero : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ _ => Sheets.good_zero _ _⟩⟩

instance instAdd : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ hs => (f.map hs).add (g.map hs)⟩⟩

instance instNeg : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun _ _ hs => (f.map hs).neg⟩⟩

instance instSub : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ hs => (f.map hs).sub (g.map hs)⟩⟩

instance instSMulNat : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ hs => (f.map hs).nsmul n⟩⟩

instance instSMulInt : SMul ℤ (A.Hom B) :=
  ⟨fun z f => ⟨z • f.app, fun _ _ hs => (f.map hs).zsmul z⟩⟩

@[simp] lemma zero_app : (0 : A.Hom B).app = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f-g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : A.Hom B) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : A.Hom B) : (z • f).app = z • f.app := rfl

end Hom

structure Arrow (A : AbSh T) (B : AbSh S) where
  base : Geom S T
  app (p : S.pt) : A.stalk (base p) →+ B.stalk p
  map : (base.pullSheets A.sheets).Map B.sheets (fun p => app p)

@[implicit_reducible]
def Hom.arrow {A : AbSh S} {B : AbSh S} (u : A.Hom B) : A.Arrow B where
  base := .id _
  app := u.app
  map := by rw [Geom.pull_id]; exact u.map

namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R} {D : AbSh Q}

@[implicit_reducible]
def ofHom (f : Geom S T) (u : (f.pullAb A).Hom B) : A.Arrow B :=
  ⟨f, u.app, u.map⟩

@[implicit_reducible]
def id (A : AbSh T) : A.Arrow A := (Hom.id A).arrow

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  base := u.base.comp v.base
  app p := (v.app p).comp (u.app (v.base p))
  map := u.map.pull_trans v.map

end Arrow

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

@[implicit_reducible]
def Arrow.const (f : Geom S T) (u : X →+ Y) : (AbSh.const T X).Arrow (AbSh.const S Y) where
  base := f
  app _ := u
  map := show (f.pullSheets (.const T X)).Map _ _ from
    (f.pull_const X).symm ▸ Sheets.map_const S u

end AbSh

@[implicit_reducible]
def CxSh.Arrow.term {A : CxSh T} {B : CxSh S} (u : A.Arrow B) (i : ℤ) :
    (A.term i).Arrow (B.term i) :=
  ⟨u.base, fun p => (u.app p).f i, u.map i⟩

namespace AbSh

/-! ## Discontinuous cochains -/

@[implicit_reducible]
def sky (A : AbSh S) : AbSh S where
  stalk p := .of (G (fun q => A.stalk q) p)
  sheets := G.sheets _
  additive := inferInstanceAs (Sheets.Additive (G.sheets (fun q => A.stalk q)))

abbrev D0 (A : AbSh S) := ∀ p, A.stalk p

/-! ## Subgroups and kernels -/

end AbSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_PeriodRelations_CompactSupports_Compactification
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.Hom.isClosedImmersion_from_base
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compactification models

A small API in the language of `SFT`. Goal later compactly supported
cohomology via relative pairs. Context new paper 6.

* `XHom` maps across bases.
* `X.CModel` compactification with boundary. `X.Compactifiable`.
* Refinement via graph closure. In particular extensions for maps
  proper relative to the change of base.
-/

section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.SFT

variable {S T V : Scheme.{0}} {u : S ⟶ T} {v : T ⟶ V} {w : S ⟶ V}
  {X X' : SFT S} {Y Y' : SFT T} {Z : SFT V}

/-- An arrow of SFT schemes, over a map of bases. -/
@[ext] structure XHom (u : S ⟶ T) (X : SFT S) (Y : SFT T) where
  hom : X.X ⟶ Y.X
  «over» : hom ≫ Y.π = X.π ≫ u

attribute [reassoc (attr := simp)] XHom.over

@[simps] def Cart.x (c : Cart u X Y) : XHom u X Y :=
  ⟨c.hom,c.over⟩

@[simps] def Hom.x (f : X ⟶ X') : XHom (𝟙 S) X X' :=
  ⟨f.hom,by simp⟩

namespace XHom

@[simps] def ofId (f : XHom (𝟙 S) X X') : X ⟶ X' :=
  ⟨f.hom,by simp⟩

@[simp] lemma ofId_x (f : X ⟶ X') : (f.x).ofId = f := rfl
@[simp] lemma x_ofId (f : XHom (𝟙 S) X X') : f.ofId.x = f := rfl

variable (f : XHom u X Y)

@[simps] def comp (g : XHom v Y Z) (e : u ≫ v = w) : XHom w X Z :=
  ⟨f.hom ≫ g.hom,by simp [e]⟩

@[simps] def pre (a : X' ⟶ X) : XHom u X' Y :=
  ⟨a.hom ≫ f.hom,by simp⟩

@[simps] def post (b : Y ⟶ Y') : XHom u X Y' :=
  ⟨f.hom ≫ b.hom,by simp⟩

end XHom

/-! ## Models -/

/-- A compactification pair with interior `X`. -/
structure CModel (X : SFT S) where
  P : SFT S
  D : SFT S
  b : D ⟶ P
  j : X ⟶ P
  [proper : IsProper P.π]
  pair : TruePair b j

attribute [instance] CModel.proper

namespace CModel

variable (M : X.CModel)

instance instIsOpenImmersionHomJ : IsOpenImmersion M.j.hom := M.pair.openImm
instance instIsClosedImmersionHomB : IsClosedImmersion M.b.hom := M.pair.closed
instance instIsProperπD : IsProper M.D.π := by
  rw [← M.b.over]
  infer_instance

/-- A model with reduced boundary. -/
@[implicit_reducible] def ofOpen {P : SFT S} (j : X ⟶ P) [IsOpenImmersion j.hom] [IsProper P.π] :
    X.CModel where
  P := P
  D := _
  b := _
  j := j
  pair := j.truePair_vanishingIdeal

instance instIsReducedXDOfOpen {P : SFT S} (j : X ⟶ P) [IsOpenImmersion j.hom] [IsProper P.π] :
    IsReduced (ofOpen j).D.X := by
  dsimp [ofOpen, closedSub]
  infer_instance

/-- Extension to models. -/
structure Ext (N : Y.CModel) (f : XHom u X Y) where
  p : XHom u M.P N.P
  d : XHom u M.D N.D
  inside : M.j.hom ≫ p.hom = f.hom ≫ N.j.hom
  boundary : M.b.hom ≫ p.hom = d.hom ≫ N.b.hom

attribute [reassoc] Ext.inside Ext.boundary

end CModel

/-- Admits a compactification. -/
class Compactifiable (X : SFT S) : Prop where
  exists_model : Nonempty X.CModel

lemma CModel.compactifiable (M : X.CModel) : X.Compactifiable :=
  ⟨⟨M⟩⟩

/-- Model for a proper scheme. -/
@[implicit_reducible] def closedModel (X : SFT S) [IsProper X.π] : X.CModel :=
  have : IsOpenImmersion (Hom.hom <| 𝟙 X) := by rw [id_hom]; infer_instance
  CModel.ofOpen (𝟙 X)

namespace CModel

variable {M : X.CModel} {N : Y.CModel} {f : XHom u X Y}

/-- Enlarge the boundary, thus getting a model for an open subscheme. -/
structure Enlarge (M : X.CModel) (j : X' ⟶ X) where
  E : SFT S
  i : M.D ⟶ E
  b : E ⟶ M.P
  fac : i ≫ b = M.b
  inc : X' ⟶ M.P
  inc_eq : inc = j ≫ M.j
  pair : TruePair b inc

attribute [reassoc (attr := simp)] Enlarge.fac

namespace Enlarge

variable {j : X' ⟶ X} (k : M.Enlarge j)

instance instIsClosedImmersionHomB : IsClosedImmersion k.b.hom := k.pair.closed

instance instIsClosedImmersionHomI : IsClosedImmersion k.i.hom :=
  have : IsClosedImmersion (k.i.hom ≫ k.b.hom) := by
    rw [← comp_hom,k.fac]
    infer_instance
  .of_comp _ k.b.hom

end Enlarge

end CModel
end AlgebraicGeometry.SFT
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Scheme_FunctionField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing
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

variable (X) [IsIntegral X]

/-- Function field. -/
def Fn : Type := X.Os (genericPoint X)

end AlgebraicGeometry.Scheme
end
end
end


