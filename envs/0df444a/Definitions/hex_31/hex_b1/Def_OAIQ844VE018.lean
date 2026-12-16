-- Prove2me | Definitions.hex_31.hex_b1.Def_OAIQ844VE018
-- name    : OAIQ844VE018
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:50:08.509489+00:00
-- url     : https://prove2.me/theorems/31b180ce-0f15-544e-869e-408eaa4abc31
-- title:
--   Definitions bundle OAIQ844VE018 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1027 declarations of OpenAI's Lean: 212 definitions, 17 inductive types or structures, 71 instances and 727 theorems. The definitions and types are `AlgebraicGeometry.Gm.ptEquiv`, `AlgebraicGeometry.IsAffineOpen.affineData`, `AlgebraicGeometry.PSpace.InChart`, `AlgebraicGeometry.PSpace.Incidence`, `AlgebraicGeometry.PSpace.Rep`, `AlgebraicGeometry.PSpace.normVec`, `AlgebraicGeometry.PSpace.relO1`, `AlgebraicGeometry.SFT.Cart.x`, `AlgebraicGeometry.SFT.Hom.x`, `AlgebraicGeometry.SFT.XHom`, `AlgebraicGeometry.SFT.XHom.comp`, `AlgebraicGeometry.SFT.XHom.ofId`, `AlgebraicGeometry.SFT.XHom.post`, `AlgebraicGeometry.SFT.XHom.pre`, `AlgebraicGeometry.SFT.ratPt`, `AlgebraicGeometry.SFT.sectionEquiv`, `AlgebraicGeometry.Scheme.AmpleUnit`, `AlgebraicGeometry.Scheme.Fn`, `AlgebraicGeometry.Scheme.Hom.DifferenceAt`, `AlgebraicGeometry.Scheme.Hom.Tangent`, `AlgebraicGeometry.Scheme.Hom.Tangent.dualPt`, `AlgebraicGeometry.Scheme.Hom.Tangent.raw`, `AlgebraicGeometry.Scheme.Hom.coordDir`, `AlgebraicGeometry.Scheme.Hom.dPt`, `AlgebraicGeometry.Scheme.Hom.relD`, `AlgebraicGeometry.Scheme.Hom.vertIncl`, `AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup.affineSpaceChart`, `AlgebraicGeometry.Scheme.pt.evalRes`, `AlgebraicGeometry.Scheme.pt.evalRes'`, `AlgebraicGeometry.Scheme.ptRes`, `AlgebraicGeometry.Scheme.res`, `AlgebraicGeometry.Witness`, `OAI.NumberTheory.Transcendence.Geom.gMap`, `OAI.NumberTheory.Transcendence.Geom.gOver`, `OAI.NumberTheory.Transcendence.Geom.gOverMulHom`, `OAI.NumberTheory.Transcendence.Geom.gOverPrelog`, `OAI.NumberTheory.Transcendence.Geom.gOverRingHom`, `OAI.NumberTheory.Transcendence.LineBundle.Covered`, `OAI.NumberTheory.Transcendence.LineBundle.GloballyGenerated`, `OAI.NumberTheory.Transcendence.LineBundle.IsAmple` and 189 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Deep_Comonad_Algebra`, `Transcendence_Deep_Comonad_Basic`, `Transcendence_Deep_Comonad_Finite`, `Transcendence_Deep_Comonad_Geom`, `Transcendence_Deep_PBC_Chow`, `Transcendence_Deep_ProjectiveLine_Gm`, `Transcendence_Deep_ProjectiveLine_Line`, `Transcendence_Geo_Blowup_AffineSpace`, `Transcendence_Geo_Blowup_Basic`, `Transcendence_Geo_Blowup_Construction`, `Transcendence_Geo_Blowup_Projection`, `Transcendence_Geo_Blowup_Projective`, `Transcendence_Geo_Blowup_Proper`, `Transcendence_Geo_Blowup_RelAmple`, `Transcendence_Geo_Ideal_Basic`, `Transcendence_Geo_Ideal_Colon`, `Transcendence_Geo_Ideal_FG`, `Transcendence_Geo_Ideal_Line`, `Transcendence_Geo_Ideal_Power`, `Transcendence_Geo_Ideal_Sp`, `Transcendence_Geo_Log_AssocSh`, `Transcendence_Geo_Log_LogSch`, `Transcendence_Geo_Log_PrelogSh`, `Transcendence_Geo_ModSh_Defs`, `Transcendence_Geo_ModSh_Map`, `Transcendence_Geo_ModSh_Sections`, `Transcendence_Geo_ModSh_Sub`, `Transcendence_Geo_ModSh_Top`, `Transcendence_Geo_PD_Smooth`, `Transcendence_Geo_Point_Cart`, `Transcendence_Geo_Point_Density`, `Transcendence_Geo_Point_Limits`, `Transcendence_Geo_Point_Local`, `Transcendence_Geo_Point_Residue`, `Transcendence_Geo_Point_SFT`, `Transcendence_Geo_Point_Section`, `Transcendence_Geo_Point_Sub`, `Transcendence_Geo_Point_Yoneda`, `Transcendence_Geo_Proj_Ample`, `Transcendence_Geo_Proj_AmplePowers`, `Transcendence_Geo_Proj_AmpleRel`, `Transcendence_Geo_Proj_BaseChange`, `Transcendence_Geo_Proj_Chart`, `Transcendence_Geo_Proj_Defs`, `Transcendence_Geo_Proj_Extension`, `Transcendence_Geo_Proj_Line`, `Transcendence_Geo_Proj_LineExtension`, `Transcendence_Geo_Proj_LineScheme`, `Transcendence_Geo_Proj_Projective`, `Transcendence_Geo_Proj_ProjectiveClopen`, `Transcendence_Geo_Proj_Segre`, `Transcendence_Geo_Proj_Tautological`, `Transcendence_Geo_Proj_Twist`, `Transcendence_Geo_Proj_TwistExtension`, `Transcendence_Geo_Proj_TwistQC`, `Transcendence_Geo_Proj_UnitOpen`, `Transcendence_Geo_Proj_Vector`, `Transcendence_Geo_Proj_VectorLine`, `Transcendence_Geo_Proj_VeryAmple`, `Transcendence_Geo_QC_AffineModel`, `Transcendence_Geo_QC_Defs`, `Transcendence_Geo_QC_Finite`, `Transcendence_Geo_QC_Free`, `Transcendence_Geo_QC_Scheme`, `Transcendence_Geo_Scheme_Sheaf`, `Transcendence_Geo_Scheme_Stalk`, `Transcendence_Geo_Smooth_Affine`, `Transcendence_Geo_Smooth_Basic`, `Transcendence_Geo_Smooth_Difference`, `Transcendence_Geo_Smooth_Lift`, `Transcendence_Geo_Smooth_NilLift`, `Transcendence_Geo_Smooth_RingBasic`, `Transcendence_Geo_Smooth_RingTangent`, `Transcendence_Geo_Smooth_Tangent`, `Transcendence_Geo_Smooth_TangentDefs`, `Transcendence_Geo_TopSite_Basic`, `Transcendence_Geo_TopSite_Local`, `Transcendence_Geo_TopSite_Reg`, `Transcendence_Geo_Topos_Quotient`, `Transcendence_PeriodRelations_CompactSupports_Compactification`, `Vojta_Geometry_Scheme_FunctionField`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE000` and `OAIQ844VE001` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE043`, `OAIQ844VE044`, `OAIQ844VE054`, `OAIQ844VE055` and `OAIQ844VE072`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Category.Grp.Basic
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
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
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
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dual.BaseChange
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
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_76.hex_27.Def_OAIQ844VE000
import Definitions.hex_08.hex_53.Def_OAIQ844VE001

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Comonad_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Geom.comp_id _root_.OAI.NumberTheory.Transcendence.Geom.id_comp _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.res_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.id_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkGlobal_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkSec_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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

namespace Site.G

structure Rep (A : S.pt → Type*) (p : S.pt) where
  chart : S.Obj
  family : S.Fam A chart
  pt : S.ptOver chart p

namespace Rep
variable {p : S.pt}

def Common (a b : Rep A p) : Prop :=
  ∃ (U : S.Obj) (x : S.ptOver U p) (i : U ⟶ a.chart) (j : U ⟶ b.chart),
    S.map i p x = a.pt ∧ S.map j p x = b.pt ∧
    ∀ q y, a.family q (S.map i q y) = b.family q (S.map j q y)

instance instSetoid : Setoid (Rep A p) where
  r := Common
  iseqv := by
    constructor
    · intro a
      exact ⟨a.chart, a.pt, 𝟙 _, 𝟙 _, S.map_id _ _, S.map_id _ _, fun _ _ => rfl⟩
    · rintro a b ⟨U, x, i, j, hi, hj, h⟩
      exact ⟨U, x, j, i, hj, hi, fun q y => (h q y).symm⟩
    · rintro a b c ⟨U, x, i, j, hi, hj, h⟩ ⟨V, y, k, l, hk, hl, h'⟩
      obtain ⟨W, z, f, g, hf, hg⟩ := S.refine_pair x y
      have eq : S.map (f ≫ j) p z = S.map (g ≫ k) p z := by simp [hf, hg, hj, hk]
      obtain ⟨T, t, e, he, heq⟩ := S.refine_eq _ _ _ eq
      refine ⟨T, t, e ≫ f ≫ i, e ≫ g ≫ l, by simp [he, hf, hi], by simp [he, hg, hl], ?_⟩
      intro q w
      simp only [map_comp]
      rw [h, ← h']
      simp only [← map_comp, Category.assoc, heq]

end Rep
end Site.G

namespace Site

/-- Germs of arbitrary sections at `p`. -/
def G (A : S.pt → Type v) (p : S.pt) : Type (max u v) :=
  Quotient (α := G.Rep A p) inferInstance

namespace G

variable {p : S.pt} {U V : S.Obj}
variable {B : S.pt → Type*} {C : S.pt → Type*} {D : S.pt → Type*}

def germ (s : S.Fam A U) (x : S.ptOver U p) : G A p :=
  Quotient.mk _ ⟨U, s, x⟩

@[elab_as_elim]
theorem inductionOn {P : G A p → Prop} (g : G A p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (x : S.ptOver U p), P (germ s x)) : P g :=
  Quotient.inductionOn g (fun ⟨_, s, x⟩ => of_germ _ s x)

theorem germ_eq_iff (s : S.Fam A U) (x : S.ptOver U p)
    (t : S.Fam A V) (y : S.ptOver V p) :
    germ s x = germ t y ↔ ∃ (W : S.Obj) (z : S.ptOver W p) (i : W ⟶ U) (j : W ⟶ V),
      S.map i p z = x ∧ S.map j p z = y ∧ ∀ q w, s q (S.map i q w) = t q (S.map j q w) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem germ_eq (s t : S.Fam A U) (x : S.ptOver U p) :
    germ s x = germ t x ↔ ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q w, s q (S.map i q w) = t q (S.map i q w) := by
  rw [germ_eq_iff]
  constructor
  · rintro ⟨W, z, i, j, hi, hj, h⟩
    obtain ⟨V, y, k, hk, e⟩ := S.refine_eq i j z (hi.trans hj.symm)
    refine ⟨V, y, k ≫ i, by rw [map_comp, hk, hi], ?_⟩
    intro q w
    rw [map_comp, h, ← map_comp, ← e, map_comp]
  · rintro ⟨V, y, i, hi, h⟩; exact ⟨V, y, i, i, hi, hi, h⟩

theorem germ_congr {s t : S.Fam A U} {x : S.ptOver U p}
    (h : ∀ q y, s q y = t q y) : germ s x = germ t x :=
  congrArg (germ · x) (funext fun q => funext (h q))

theorem germ_res (s : S.Fam A U) (f : V ⟶ U) (y : S.ptOver V p) :
    germ (A := A) (fun q w => s q (S.map f q w)) y = germ s (S.map f p y) :=
  (germ_eq_iff ..).2 ⟨V, y, 𝟙 _, f, S.map_id .., rfl, by simp⟩

/-- Lift a function on sections invariant under restriction. -/
def lift {α : Sort*} (f : ∀ {U}, S.Fam A U → S.ptOver U p → α)
    (h : ∀ {U V} (s : S.Fam A U) (i : V ⟶ U) (y : S.ptOver V p),
      f (fun q w => s q (S.map i q w)) y = f s (S.map i p y)) : G A p → α :=
  Quotient.lift (fun a => f a.family a.pt) (by
    rintro a b ⟨W, z, i, j, hi, hj, e⟩
    rw [← hi, ← hj, ← h, ← h]
    exact congrArg (f · z) (funext fun q => funext (e q)))

@[simp] theorem lift_germ {α : Sort*} (f : ∀ {U}, S.Fam A U → S.ptOver U p → α)
    (h : _) (s : S.Fam A U) (x : S.ptOver U p) :
    lift f h (germ s x) = f s x := rfl

@[elab_as_elim] theorem inductionOn₂ {P : G A p → G B p → Prop} (a : G A p) (b : G B p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U) (x : S.ptOver U p),
      P (germ s x) (germ t x)) : P a b := by
  induction a using inductionOn with | _ U s x =>
  induction b using inductionOn with | _ V t y =>
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [← germ_res s i z, ← germ_res t j z]
  exact of_germ ..

@[elab_as_elim] theorem inductionOn₃ {P : G A p → G B p → G C p → Prop}
    (a : G A p) (b : G B p) (c : G C p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U) (u : S.Fam C U)
      (x : S.ptOver U p), P (germ s x) (germ t x) (germ u x)) : P a b c := by
  induction a, b using inductionOn₂ with | _ U s t x =>
  induction c using inductionOn with | _ V u y =>
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [← germ_res s i z, ← germ_res t i z, ← germ_res u j z]
  exact of_germ ..

@[elab_as_elim] theorem inductionOn₄ {P : G A p → G B p → G C p → G D p → Prop}
    (a : G A p) (b : G B p) (c : G C p) (d : G D p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U)
      (u : S.Fam C U) (v : S.Fam D U) (x : S.ptOver U p),
      P (germ s x) (germ t x) (germ u x) (germ v x)) : P a b c d := by
  induction a, b using inductionOn₂ with | _ U s t x =>
  induction c, d using inductionOn₂ with | _ V u v y =>
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [← germ_res s i z, ← germ_res t i z, ← germ_res u j z, ← germ_res v j z]
  exact of_germ ..

/-- Functoriality on families. -/
def map (f : ∀ q, A q → B q) : G A p → G B p :=
  lift (fun s x => germ (fun q y => f q (s q y)) x)
    (fun s i x => germ_res (fun q y => f q (s q y)) i x)

@[simp] theorem map_germ (f : ∀ q, A q → B q) (s : S.Fam A U) (x : S.ptOver U p) :
    map f (germ s x) = germ (fun q y => f q (s q y)) x := rfl

@[simp] theorem map_id (a : G A p) : map (fun _ x => x) a = a := by
  induction a using inductionOn; rfl

theorem map_map (f : ∀ q, B q → C q) (g : ∀ q, A q → B q) (a : G A p) :
    map f (map g a) = map (fun q x => f q (g q x)) a := by
  induction a using inductionOn; rfl

def global (s : ∀ q, A q) (p : S.pt) : G A p :=
  germ (fun q _ => s q) (S.inhabited p).choose_spec.some

theorem global_eq_germ (s : ∀ q, A q) (x : S.ptOver U p) :
    global s p = germ (fun q _ => s q) x := by
  obtain ⟨_, _, _, _, hi, hj⟩ := S.refine_pair _ x
  exact (germ_eq_iff ..).2 ⟨_, _, _, _, hi, hj, fun _ _ => rfl⟩

@[simp] theorem map_global (f : ∀ q, A q → B q) (s : ∀ q, A q) (p : S.pt) :
    map f (global s p) = global (fun q => f q (s q)) p := rfl

def unpair : G (fun q => A q × B q) p → (G A p × G B p) :=
  fun g => (map (fun _ => Prod.fst) g, map (fun _ => Prod.snd) g)

/-- `G` preserves products. -/
def prodEquiv : G (fun q => A q × B q) p ≃ (G A p × G B p) :=
  Equiv.ofBijective unpair <| by
    constructor
    · intro a b
      induction a, b using inductionOn₂ with | _ U s t x =>
      intro h
      simp only [unpair, map_germ, Prod.mk.injEq] at h
      obtain ⟨V, y, i, hi, e⟩ := (germ_eq _ _ _).1 h.1
      rw [← hi, ← germ_res, ← germ_res]
      have h2 := h.2
      rw [← hi, ← germ_res, ← germ_res, germ_eq] at h2
      obtain ⟨W, z, j, hj, d⟩ := h2
      exact (germ_eq ..).2 ⟨W, z, j, hj, fun q w => Prod.ext (e q _) (d q w)⟩
    · rintro ⟨a, b⟩
      induction a, b using inductionOn₂ with | _ U s t x =>
      exact ⟨germ (fun q y => (s q y, t q y)) x, rfl⟩

def pair (a : G A p) (b : G B p) : G (fun q => A q × B q) p :=
  prodEquiv.symm (a, b)

@[simp] theorem pair_germ (s : S.Fam A U) (t : S.Fam B U) (x : S.ptOver U p) :
    pair (germ s x) (germ t x) = germ (fun q y => (s q y, t q y)) x :=
  prodEquiv.symm_apply_eq.mpr rfl

def map₂ (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) : G C p :=
  map (fun q x => f q x.1 x.2) (pair a b)

@[simp] theorem map₂_germ (f : ∀ q, A q → B q → C q) (s : S.Fam A U) (t : S.Fam B U)
    (x : S.ptOver U p) :
    map₂ f (germ s x) (germ t x) = germ (fun q y => f q (s q y) (t q y)) x := by
  rw [map₂, pair_germ, map_germ]

@[simp] theorem map₂_global (f : ∀ q, A q → B q → C q) (s : ∀ q, A q) (t : ∀ q, B q) :
    map₂ f (global s p) (global t p) = global (fun q => f q (s q) (t q)) p := by
  simp [global]

theorem map_map₂ (f : ∀ q, A q → B q → C q) (g : ∀ q, C q → D q)
    (a : G A p) (b : G B p) :
    map g (map₂ f a b) = map₂ (fun q x y => g q (f q x y)) a b := by
  induction a, b using inductionOn₂; simp

theorem map₂_map_left (f : ∀ q, C q → B q → D q) (g : ∀ q, A q → C q)
    (a : G A p) (b : G B p) :
    map₂ f (map g a) b = map₂ (fun q x y => f q (g q x) y) a b := by
  induction a, b using inductionOn₂; simp

theorem map₂_map_right (f : ∀ q, A q → C q → D q) (g : ∀ q, B q → C q)
    (a : G A p) (b : G B p) :
    map₂ f a (map g b) = map₂ (fun q x y => f q x (g q y)) a b := by
  induction a, b using inductionOn₂; simp

/-! ## Comonad -/

/-- Evaluation (counit). -/
def extract : G A p → A p :=
  lift (fun s x => s p x) (fun _ _ _ => rfl)

@[simp] theorem extract_germ (s : S.Fam A U) (x : S.ptOver U p) :
    (germ s x).extract = s p x := rfl

@[simp] theorem extract_global (s : ∀ q, A q) (p : S.pt) :
    (global s p).extract = s p := rfl

/-- Comultiplication. Applies germ formation to a representative. -/
def dup : G A p → G (G A) p :=
  lift (fun s x => germ (fun _ y => germ s y) x)
    (by
      intro _ _ s i x
      rw [← germ_res]
      exact germ_congr (fun _ y => germ_res s i y))

@[simp] theorem dup_germ (s : S.Fam A U) (x : S.ptOver U p) :
    (germ s x).dup = germ (fun _ y => germ s y) x := rfl

@[simp] theorem dup_global (s : ∀ q, A q) (p : S.pt) :
    (global s p).dup = global (global s) p := by
  obtain ⟨U, ⟨x⟩⟩ := S.inhabited p
  rw [global_eq_germ _ x, global_eq_germ (global s) x, dup_germ]
  exact germ_congr (fun _ y => (global_eq_germ _ y).symm)

@[simp] theorem extract_dup (a : G A p) : a.dup.extract = a := by
  induction a using inductionOn; rfl

@[simp] theorem map_extract_dup (a : G A p) :
    map (fun _ => extract) a.dup = a := by
  induction a using inductionOn; rfl

theorem dup_dup (a : G A p) : a.dup.dup = map (fun _ => dup) a.dup := by
  induction a using inductionOn; rfl

@[simp] theorem extract_map (f : ∀ q, A q → B q) (a : G A p) :
    (map f a).extract = f p a.extract := by
  induction a using inductionOn; rfl

theorem dup_map (f : ∀ q, A q → B q) (a : G A p) :
    (map f a).dup = map (fun _ => map f) a.dup := by
  induction a using inductionOn; rfl

@[simp] theorem extract_map₂ (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) :
    (map₂ f a b).extract = f p a.extract b.extract := by
  induction a, b using inductionOn₂; simp

theorem dup_map₂ (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) :
    (map₂ f a b).dup = map₂ (fun _ => map₂ f) a.dup b.dup := by
  induction a, b using inductionOn₂; simp

/-! ## Germs of predicates -/

/-- Germ of the predicate `P`. -/
def Pred (P : ∀ q, A q → Prop) (a : G A p) : Prop :=
  ∃ y : G (fun q => Subtype (P q)) p, a = map (fun _ => Subtype.val) y

variable {P : ∀ q, A q → Prop} {Q : ∀ q, B q → Prop} {R : ∀ q, C q → Prop}

theorem pred_germ {s : S.Fam A U} (x : S.ptOver U p)
    (h : ∀ q y, P q (s q y)) : Pred P (germ s x) :=
  ⟨germ (fun q y => ⟨s q y, h q y⟩) x, rfl⟩

theorem pred_global {s : ∀ q, A q} (p : S.pt) (h : ∀ q, P q (s q)) :
    Pred P (global s p) := pred_germ _ (fun q _ => h q)

theorem pred_germ_iff (s : S.Fam A U) (x : S.ptOver U p) :
    Pred P (germ s x) ↔ ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q z, P q (s q (S.map i q z)) := by
  constructor
  · rintro ⟨g, h⟩
    induction g using inductionOn with | _ W t w =>
    rw [map_germ, germ_eq_iff] at h
    obtain ⟨V, y, i, j, hi, _, e⟩ := h
    exact ⟨V, y, i, hi, fun q z => e q z ▸ (t q _).2⟩
  · rintro ⟨V, y, i, rfl, h⟩
    rw [← germ_res]
    exact pred_germ y h

@[elab_as_elim]
theorem Pred.inductionOn {F : ∀ a : G A p, Pred P a → Prop} (a : G A p) (h : Pred P a)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (x : S.ptOver U p)
      (h : ∀ q y, P q (s q y)), F (germ s x) (pred_germ _ h)) : F a h := by
  obtain ⟨g, rfl⟩ := h
  induction g using G.inductionOn with | _ U s x =>
  exact of_germ U _ x (fun q y => (s q y).2)

@[elab_as_elim]
theorem Pred.inductionOn₂ {F : ∀ a : G A p, Pred P a → ∀ b : G B p, Pred Q b → Prop}
    (a : G A p) (ha : Pred P a) (b : G B p) (hb : Pred Q b)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U) (x : S.ptOver U p)
      (h : ∀ q y, P q (s q y)) (h' : ∀ q y, Q q (t q y)),
      F (germ s x) (pred_germ _ h) (germ t x) (pred_germ _ h')) : F a ha b hb := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  induction a, b using G.inductionOn₂ with | _ U s t x =>
  exact of_germ U _ _ x (fun q y => (s q y).2) (fun q y => (t q y).2)

theorem Pred.mono {P' : ∀ q, A q → Prop} {a : G A p} (h : Pred P a)
    (f : ∀ q x, P q x → P' q x) : Pred P' a := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  exact pred_germ _ (fun q y => f _ _ (hs q y))

theorem Pred.map {a : G A p} (h : Pred P a) {f : ∀ q, A q → B q}
    (hf : ∀ q x, P q x → Q q (f q x)) : Pred Q (map f a) := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  rw [map_germ]
  exact pred_germ _ (fun q y => hf _ _ (hs q y))

theorem Pred.map₂ {a : G A p} (ha : Pred P a) {b : G B p} (hb : Pred Q b)
    {f : ∀ q, A q → B q → C q}
    (hf : ∀ q x y, P q x → Q q y → R q (f q x y)) : Pred R (map₂ f a b) := by
  induction a, ha, b, hb using Pred.inductionOn₂ with | _ _ _ _ _ hs ht =>
  rw [map₂_germ]
  exact pred_germ _ (fun q y => hf _ _ _ (hs q y) (ht q y))

theorem Pred.extract {a : G A p} (h : Pred P a) : P p a.extract := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  exact hs ..

theorem Pred.dup {a : G A p} (h : Pred P a) :
    Pred (fun _ => Pred P) a.dup := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  rw [dup_germ]
  exact pred_germ _ (fun _ _ => pred_germ _ hs)

theorem Pred.and {P' : ∀ q, A q → Prop} {a : G A p} (h : Pred P a) (h' : Pred P' a) :
    Pred (fun q x => P q x ∧ P' q x) a := by
  induction a, h using Pred.inductionOn with | _ U s x hs =>
  obtain ⟨V, y, i, hi, d⟩ := (pred_germ_iff ..).1 h'
  exact (pred_germ_iff ..).2 ⟨V, y, i, hi, fun q z => ⟨hs .., d q z⟩⟩

theorem pred_map_iff (f : ∀ q, A q → B q) (a : G A p) :
    Pred Q (map f a) ↔ Pred (fun q x => Q q (f q x)) a := by
  induction a using inductionOn
  rw [map_germ, pred_germ_iff, pred_germ_iff]

theorem pred_eq_iff (f g : ∀ q, A q → B q) (a : G A p) :
    Pred (fun q x => f q x = g q x) a ↔ map f a = map g a := by
  induction a using inductionOn
  rw [map_germ, map_germ, germ_eq, pred_germ_iff]

/-! ## Sheaves as coalgebras -/

structure IsCoaction (f : ∀ p, A p → G A p) : Prop where
  counit (p : S.pt) (a : A p) : (f p a).extract = a
  coassoc (p : S.pt) (a : A p) : (f p a).dup = map f (f p a)

theorem isCoaction_dup (A : S.pt → Type*) :
    IsCoaction (A := G A) (fun _ => dup) := ⟨fun _ => extract_dup, fun _ => dup_dup⟩

end G
end Site

open Site (G)

namespace Sheets

variable {B : S.pt → Type*} {C : S.pt → Type*}
variable {p : S.pt} {U V : S.Obj}

/-- Each stalk element determines a unique germ. -/
def coact (a : Sheets A) (p : S.pt) (v : A p) : G A p :=
  let h := a.exists_good v
  G.germ h.choose_spec.choose_spec.choose h.choose_spec.choose

theorem coact_repr (a : Sheets A) (p : S.pt) (v : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      a.coact p v = G.germ s x ∧ a.Good s ∧ s p x = v :=
  ⟨_, _, _, rfl, (a.exists_good v).choose_spec.choose_spec.choose_spec⟩

theorem coact_good (a : Sheets A) {s : S.Fam A U} (hs : a.Good s) (x : S.ptOver U p) :
    a.coact p (s p x) = G.germ s x := by
  obtain ⟨V, y, t, e, ht, h⟩ := a.coact_repr p (s p x)
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [e, ← G.germ_res t j z, ← G.germ_res s i z, G.germ_eq]
  exact a.local_eq (a.res j ht) (a.res i hs) z h

theorem good_iff_coact (a : Sheets A) (s : S.Fam A U) :
    a.Good s ↔ ∀ p x, a.coact p (s p x) = G.germ s x := by
  refine ⟨fun hs _ => a.coact_good hs, fun h => a.locality ?_⟩
  intro p x
  obtain ⟨V, y, t, e, ht, _⟩ := a.coact_repr p (s p x)
  rw [h, G.germ_eq_iff] at e
  obtain ⟨W, z, i, j, hi, _, hst⟩ := e
  exact ⟨W, z, i, hi, by simp_rw [hst]; exact a.res j ht⟩

@[simp] theorem extract_coact (a : Sheets A) (p : S.pt) (v : A p) :
    (a.coact p v).extract = v := by
  obtain ⟨_, _, _, e, _, h⟩ := a.coact_repr p v
  rw [e, G.extract_germ, h]

theorem dup_coact (a : Sheets A) (p : S.pt) (v : A p) :
    (a.coact p v).dup = G.map a.coact (a.coact p v) := by
  obtain ⟨U, x, s, e, hs, _⟩ := a.coact_repr p v
  simp [e, a.coact_good hs]

/-- A sheaf map is the same as a coalgebra homomorphism. -/
theorem map_iff_coact (a : Sheets A) (b : Sheets B) (f : ∀ p, A p → B p) :
    a.Map b f ↔ ∀ p v, b.coact p (f p v) = G.map f (a.coact p v) := by
  constructor
  · intro h p v
    obtain ⟨_, _, _, e, hs, rfl⟩ := a.coact_repr p v
    rw [e, G.map_germ]
    exact b.coact_good (h hs) _
  · intro h _ _ hs
    exact (b.good_iff_coact _).2 (by simp [h, a.coact_good hs])

theorem Map.coact {a : Sheets A} {b : Sheets B} {f : ∀ p, A p → B p}
    (h : a.Map b f) (p : S.pt) (v : A p) :
    b.coact p (f p v) = G.map f (a.coact p v) :=
  (a.map_iff_coact b f).1 h _ _

theorem map₂_iff_coact (a : Sheets A) (b : Sheets B) (c : Sheets C)
    (f : ∀ p, A p → B p → C p) :
    a.Map₂ b c f ↔ ∀ p u v, c.coact p (f p u v) = G.map₂ f (a.coact p u) (b.coact p v) := by
  constructor
  · intro h p u v
    obtain ⟨_, x, s, e, hs, rfl⟩ := a.coact_repr p u
    obtain ⟨_, y, t, d, ht, rfl⟩ := b.coact_repr p v
    obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
    rw [e, d, ← G.germ_res s i z, ← G.germ_res t j z, G.map₂_germ]
    exact c.coact_good (h (a.res i hs) (b.res j ht)) _
  · intro h _ _ _ hs ht
    exact (c.good_iff_coact _).2 (by simp [h, a.coact_good hs, b.coact_good ht])

theorem Map₂.coact {a : Sheets A} {b : Sheets B} {c : Sheets C}
    {f : ∀ p, A p → B p → C p} (h : a.Map₂ b c f) (p : S.pt) (u : A p) (v : B p) :
    c.coact p (f p u v) = G.map₂ f (a.coact p u) (b.coact p v) :=
  (a.map₂_iff_coact ..).1 h _ _ _

theorem global_iff_coact (a : Sheets A) (f : ∀ p, A p) :
    a.Global f ↔ ∀ p, a.coact p (f p) = G.global f p := by
  constructor
  · intro h p
    unfold G.global
    exact a.coact_good (h _) _
  · intro h U
    exact (a.good_iff_coact _).2 (fun _ x => (h _).trans (G.global_eq_germ f x))

theorem Global.coact {a : Sheets A} {f : ∀ p, A p} (h : a.Global f) (p : S.pt) :
    a.coact p (f p) = G.global f p := (a.global_iff_coact _).1 h p

/-- Construct a sheaf from a candidate coaction. -/
def ofCoact (f : ∀ p, A p → G A p)
    (hf : ∀ p (a : A p), ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      (∀ q y, f q (s q y) = G.germ s y) ∧ s p x = a) : Sheets A where
  Good s := ∀ p x, f p (s p x) = G.germ s x
  res i _ hs p x := (hs p _).trans (G.germ_res _ i x).symm
  locality := by
    intro _ _ h p x
    obtain ⟨_, y, i, rfl, e⟩ := h p x
    exact (e _ _).trans (G.germ_res _ i y)
  exists_good := hf _
  local_eq hs ht _ x h := (G.germ_eq ..).1 (by rw [← hs, ← ht, h])

@[simp] theorem coact_ofCoact (f : ∀ p, A p → G A p) (hf : _) :
    (ofCoact f hf).coact = f := by
  funext p v
  obtain ⟨_, _, _, e, hs, rfl⟩ := (ofCoact f hf).coact_repr p v
  exact e.trans (hs ..).symm

/-- Construct a sheaf from a coaction. -/
def ofCoalgebra (f : ∀ p, A p → G A p) (h : G.IsCoaction f) : Sheets A :=
  ofCoact f (by
    intro p v
    have e := h.coassoc p v
    have d := h.counit p v
    generalize f p v = g at d e
    induction g using G.inductionOn with | _ U s x =>
    rw [G.dup_germ, G.map_germ, G.germ_eq] at e
    obtain ⟨V, y, i, rfl, e⟩ := e
    exact ⟨V, y, fun q z => s q (S.map i q z), fun q z => by rw [G.germ_res, e], d⟩)

@[simp] theorem coact_ofCoalgebra (f : ∀ p, A p → G A p) (h : G.IsCoaction f) :
    (ofCoalgebra f h).coact = f := coact_ofCoact ..

end Sheets

/-! ## Coinduced sheaves -/

namespace Site.G
variable {B : S.pt → Type*} {C : S.pt → Type*}

/-- Coinduction from a family (product of skyscrapers). -/
def sheets (A : S.pt → Type*) : Sheets (G A) :=
  Sheets.ofCoalgebra _ (isCoaction_dup A)

@[simp] theorem coact_sheets (A : S.pt → Type*) :
    (sheets A).coact = fun _ => dup := Sheets.coact_ofCoalgebra _ _

theorem sheets_coact (a : Sheets A) :
    a.Map (sheets A) a.coact :=
  (a.map_iff_coact ..).2 (by rw [coact_sheets]; exact a.dup_coact)

theorem sheets_map (f : ∀ p, A p → B p) :
    (sheets A).Map (sheets B) (fun _ => map f) :=
  ((sheets A).map_iff_coact ..).2 (by simp [dup_map])

theorem sky_unique (a : Sheets A) (f : ∀ p, A p → G B p) (hf : a.Map (sheets B) f)
    (p : S.pt) (u : A p) :
    map (fun q v => (f q v).extract) (a.coact p u) = f p u := by
  rw [← map_map (fun _ => extract) f, ← hf.coact, coact_sheets, map_extract_dup]

/-- Adjunction of coinduction. -/
def skyEquiv (a : Sheets A) (B : S.pt → Type*) :
    a.Hom (sheets B) ≃ (∀ p, A p → B p) where
  toFun f p u := (f p u).extract
  invFun f := {
    app := fun p u => map f (a.coact p u)
    map := fun _ _ hs => sheets_map f (sheets_coact a hs) }
  left_inv f := Sheets.Hom.ext (funext fun p => funext fun u =>
    sky_unique a f.app f.map p u)
  right_inv f := funext fun p => funext fun u =>
    show (map f (a.coact p u)).extract = f p u by simp

@[simp] theorem skyEquiv_apply (a : Sheets A) (f : a.Hom (sheets B)) (p) (u) :
    skyEquiv a B f p u = (f p u).extract := rfl

end Site.G
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Comonad_Algebra
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Geom.comp_id _root_.OAI.NumberTheory.Transcendence.Geom.id_comp _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.res_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.id_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkGlobal_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkSec_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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
variable [∀ q, One (A q)]

@[to_additive] instance instOne : One (G A p) := ⟨global (fun _ => 1) p⟩

@[to_additive (attr := simp)] theorem global_one :
    global (A := A) (fun _ => 1) p = 1 := rfl

@[to_additive] theorem germ_one (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => 1) x = 1 := (global_eq_germ (fun _ => 1) x).symm

@[to_additive (attr := simp)] theorem extract_one : (1 : G A p).extract = 1 := rfl

@[to_additive (attr := simp)] theorem dup_one : (1 : G A p).dup = 1 :=
  dup_global (fun _ => 1) p

end

section
variable [∀ q, Mul (A q)]

@[to_additive] instance instMul : Mul (G A p) := ⟨map₂ (fun _ => (· * ·))⟩

@[to_additive] theorem global_mul (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q * t q) p = global s p * global t p :=
  (map₂_global (fun _ => (· * ·)) s t).symm

@[to_additive] theorem germ_mul (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y * t q y) x = germ s x * germ t x :=
  (map₂_germ (fun _ => (· * ·)) s t x).symm

@[to_additive (attr := simp)] theorem extract_mul (a : G A p) (b : G A p) :
    (a * b).extract = a.extract * b.extract :=
  extract_map₂ (fun _ => (· * ·)) a b

@[to_additive (attr := simp)] theorem dup_mul (a : G A p) (b : G A p) :
    (a * b).dup = a.dup * b.dup :=
  dup_map₂ (fun _ => (· * ·)) a b

end

section
variable [∀ q, Div (A q)]

@[to_additive] instance instDiv : Div (G A p) := ⟨map₂ (fun _ => (· / ·))⟩

@[to_additive] theorem global_div (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q / t q) p = global s p / global t p :=
  (map₂_global (fun _ => (· / ·)) s t).symm

@[to_additive] theorem germ_div (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y / t q y) x = germ s x / germ t x :=
  (map₂_germ (fun _ => (· / ·)) s t x).symm

@[to_additive (attr := simp)] theorem extract_div (a : G A p) (b : G A p) :
    (a / b).extract = a.extract / b.extract :=
  extract_map₂ (fun _ => (· / ·)) a b

@[to_additive (attr := simp)] theorem dup_div (a : G A p) (b : G A p) :
    (a / b).dup = a.dup / b.dup :=
  dup_map₂ (fun _ => (· / ·)) a b

end

section
variable [∀ q, SMul (R q) (A q)]

instance instSMul : SMul (G R p) (G A p) := ⟨map₂ (fun _ => (· • ·))⟩

@[simp] theorem extract_smul (a : G R p) (b : G A p) :
    (a • b).extract = a.extract • b.extract :=
  extract_map₂ (fun _ => (· • ·)) a b

@[simp] theorem dup_smul (a : G R p) (b : G A p) :
    (a • b).dup = a.dup • b.dup :=
  dup_map₂ (fun _ => (· • ·)) a b

end

section
variable [∀ q, Inv (A q)]

@[to_additive] instance instInv : Inv (G A p) := ⟨map (fun _ => (·⁻¹))⟩

@[to_additive] theorem global_inv (s : ∀ q, A q) (p : S.pt) :
    global (fun q => (s q)⁻¹) p = (global s p)⁻¹ := rfl

@[to_additive] theorem germ_inv (s : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => (s q y)⁻¹) x = (germ s x)⁻¹ := rfl

@[to_additive (attr := simp)] theorem extract_inv (a : G A p) :
    (a⁻¹).extract = (a.extract)⁻¹ :=
  extract_map (fun _ => (·⁻¹)) a

@[to_additive (attr := simp)] theorem dup_inv (a : G A p) :
    (a⁻¹).dup = (a.dup)⁻¹ :=
  dup_map (fun _ => (·⁻¹)) a

end

@[to_additive] instance instSemigroup [∀ q, Semigroup (A q)] : Semigroup (G A p) where
  mul_assoc a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, mul_assoc]

@[to_additive] instance instCommSemigroup [∀ q, CommSemigroup (A q)] : CommSemigroup (G A p) where
  mul_comm a b := by
    induction a, b using inductionOn₂
    rw [← germ_mul, ← germ_mul]
    exact germ_congr (fun _ _ => mul_comm ..)

section
variable [∀ q, NPow (A q)]

@[to_additive] instance instNPow : NPow (G A p) := ⟨fun n => map (fun _ => (· ^ n))⟩

@[to_additive] theorem global_npow (s : ∀ q, A q) (p : S.pt) (n : ℕ) :
    global (fun q => s q ^ n) p = global s p ^ n := rfl

@[to_additive] theorem germ_npow (s : S.Fam A U) (x : S.ptOver U p) (n : ℕ) :
    germ (fun q y => s q y ^ n) x = germ s x ^ n := rfl

@[to_additive (attr := simp)] theorem extract_npow (a : G A p) (n : ℕ) :
    (a ^ n).extract = a.extract ^ n :=
  extract_map (fun _ => (· ^ n)) a

@[to_additive (attr := simp)] theorem dup_npow (a : G A p) (n : ℕ) :
    (a ^ n).dup = a.dup ^ n :=
  dup_map (fun _ => (· ^ n)) a

end

section
variable [∀ q, ZPow (A q)]

@[to_additive] instance instZPow : ZPow (G A p) := ⟨fun n => map (fun _ => (· ^ n))⟩

@[to_additive] theorem global_zpow (s : ∀ q, A q) (p : S.pt) (n : ℤ) :
    global (fun q => s q ^ n) p = global s p ^ n := rfl

@[to_additive] theorem germ_zpow (s : S.Fam A U) (x : S.ptOver U p) (n : ℤ) :
    germ (fun q y => s q y ^ n) x = germ s x ^ n := rfl

@[to_additive (attr := simp)] theorem extract_zpow (a : G A p) (n : ℤ) :
    (a ^ n).extract = a.extract ^ n :=
  extract_map (fun _ => (· ^ n)) a

@[to_additive (attr := simp)] theorem dup_zpow (a : G A p) (n : ℤ) :
    (a ^ n).dup = a.dup ^ n :=
  dup_map (fun _ => (· ^ n)) a

end

@[to_additive] instance instMulOneClass [∀ q, MulOneClass (A q)] : MulOneClass (G A p) where
  one_mul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_mul]
    simp
  mul_one a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_mul]
    simp

@[to_additive] instance instMonoid [∀ q, Monoid (A q)] : Monoid (G A p) where
  npow_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_npow, ← germ_one x]
    simp
  npow_succ n a := by
    induction a using inductionOn
    simp [← germ_npow, ← germ_mul, pow_succ]

@[to_additive] instance instCommMonoid [∀ q, CommMonoid (A q)] : CommMonoid (G A p) where

@[to_additive] instance instDivInvMonoid [∀ q, DivInvMonoid (A q)] : DivInvMonoid (G A p) where
  div_eq_mul_inv a b := by
    induction a, b using inductionOn₂
    simp [← germ_div, ← germ_mul, ← germ_inv, div_eq_mul_inv]
  zpow_zero' a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zpow, ← germ_one x]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_zero' _)
  zpow_succ' n a := by
    induction a using inductionOn
    rw [← germ_zpow, ← germ_zpow, ← germ_mul]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_succ' ..)
  zpow_neg' n a := by
    induction a using inductionOn
    rw [← germ_zpow, ← germ_zpow, ← germ_inv]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_neg' ..)

@[to_additive] instance instGroup [∀ q, Group (A q)] : Group (G A p) where
  inv_mul_cancel a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_inv, ← germ_mul]
    simp

@[to_additive] instance instCommGroup [∀ q, CommGroup (A q)] : CommGroup (G A p) where

section
variable [∀ q, NatCast (A q)]

instance instNatCast : NatCast (G A p) := ⟨fun n => global (fun q => (n : A q)) p⟩

theorem global_natCast (n : ℕ) : global (A := A) (fun q => (n : A q)) p = n := rfl

@[simp] theorem extract_natCast (n : ℕ) : (n : G A p).extract = n := rfl

@[simp] theorem dup_natCast (n : ℕ) : (n : G A p).dup = n :=
  dup_global (fun q => (n : A q)) p

end

section
variable [∀ q, IntCast (A q)]

instance instIntCast : IntCast (G A p) := ⟨fun n => global (fun q => (n : A q)) p⟩

theorem global_intCast (n : ℤ) : global (A := A) (fun q => (n : A q)) p = n := rfl

@[simp] theorem extract_intCast (n : ℤ) : (n : G A p).extract = n := rfl

@[simp] theorem dup_intCast (n : ℤ) : (n : G A p).dup = n :=
  dup_global (fun q => (n : A q)) p

end

instance instAddMonoidWithOne [∀ q, AddMonoidWithOne (A q)] : AddMonoidWithOne (G A p) where
  natCast_zero := by
    change ((0 : ℕ) : G A p) = 0
    rw [← global_natCast]
    simp
  natCast_succ n := by
    change ((n+1 : ℕ) : G A p) = n + 1
    rw [← global_natCast, ← global_natCast, ← global_one, ← global_add]
    simp

instance instAddGroupWithOne [∀ q, AddGroupWithOne (A q)] : AddGroupWithOne (G A p) where
  intCast_ofNat n := by
    change ((n : ℤ) : G A p) = n
    rw [← global_intCast, ← global_natCast]
    simp
  intCast_negSucc n := by
    change ((Int.negSucc n : ℤ) : G A p) = -((n+1 : ℕ) : G A p)
    rw [← global_intCast, ← global_natCast, ← global_neg]
    simp

instance instDistrib [∀ q, Distrib (A q)] : Distrib (G A p) where
  left_distrib a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_add, left_distrib]
  right_distrib a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_add, right_distrib]

instance instMulZeroClass [∀ q, MulZeroClass (A q)] : MulZeroClass (G A p) where
  zero_mul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_mul]
    simp
  mul_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_mul]
    simp

instance instAddCommMonoidWithOne [∀ q, AddCommMonoidWithOne (A q)] : AddCommMonoidWithOne (G A p) where

instance instMulZeroOneClass [∀ q, MulZeroOneClass (A q)] : MulZeroOneClass (G A p) where

instance instMonoidWithZero [∀ q, MonoidWithZero (A q)] : MonoidWithZero (G A p) where

instance instNonUnitalNonAssocSemiring [∀ q, NonUnitalNonAssocSemiring (A q)] : NonUnitalNonAssocSemiring (G A p) where

instance instNonAssocSemiring [∀ q, NonAssocSemiring (A q)] : NonAssocSemiring (G A p) where

instance instNonUnitalSemiring [∀ q, NonUnitalSemiring (A q)] : NonUnitalSemiring (G A p) where

instance instSemiring [∀ q, Semiring (A q)] : Semiring (G A p) where

instance instRing [∀ q, Ring (A q)] : Ring (G A p) where

instance instCommRing [∀ q, CommRing (A q)] : CommRing (G A p) where


/-! ## Maps -/

section Monoid
variable [∀ q, MulOneClass (A q)] [∀ q, MulOneClass (B q)]

@[to_additive]
def germMulHom (x : S.ptOver U p) : S.Fam A U →* G A p where
  toFun s := germ s x
  map_one' := germ_one x
  map_mul' _ _ := germ_mul ..

@[to_additive (attr := simp)]
theorem germMulHom_apply (x : S.ptOver U p) (s : S.Fam A U) :
    germMulHom x s = germ s x := rfl

@[to_additive]
def extractMulHom : G A p →* A p where
  toFun := extract
  map_one' := extract_one
  map_mul' := extract_mul

@[to_additive (attr := simp)] theorem extractMulHom_apply (a : G A p) :
    extractMulHom a = a.extract := rfl

@[to_additive]
def dupMulHom : G A p →* G (G A) p where
  toFun := dup
  map_one' := dup_one
  map_mul' := dup_mul

@[to_additive (attr := simp)] theorem dupMulHom_apply (a : G A p) :
    dupMulHom a = a.dup := rfl

@[to_additive]
def mapMulHom (f : ∀ q, A q →* B q) : G A p →* G B p where
  toFun := map (fun q => f q)
  map_one' := by rw [← global_one, map_global]; simp
  map_mul' a b := by
    induction a, b using inductionOn₂
    simp [← germ_mul]

@[to_additive] theorem mapMulHom_apply (f : ∀ q, A q →* B q) (a : G A p) :
    mapMulHom f a = G.map (fun q => f q) a := rfl

@[to_additive (attr := simp)] theorem mapMulHom_germ (f : ∀ q, A q →* B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapMulHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl

end Monoid

section Ring
variable [∀ q, Semiring (A q)] [∀ q, Semiring (B q)]

def extractRingHom : G A p →+* A p where
  __ := extractMulHom
  __ := extractAddHom

@[simp] theorem extractRingHom_apply (a : G A p) :
    extractRingHom a = a.extract := rfl

def dupRingHom : G A p →+* G (G A) p where
  __ := dupMulHom
  __ := dupAddHom

@[simp] theorem dupRingHom_apply (a : G A p) :
    dupRingHom a = a.dup := rfl

def mapRingHom (f : ∀ q, A q →+* B q) : G A p →+* G B p where
  __ := mapMulHom (fun q => (f q).toMonoidHom)
  __ := mapAddHom (fun q => (f q).toAddMonoidHom)

theorem mapRingHom_apply (f : ∀ q, A q →+* B q) (a : G A p) :
    mapRingHom f a = G.map (fun q => f q) a := rfl

@[simp] theorem mapRingHom_germ (f : ∀ q, A q →+* B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapRingHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl

end Ring

/-- Module structure for constant scalars. -/
@[implicit_reducible]
def constModule (K : Type*) [Semiring K] [∀ q, AddCommMonoid (A q)] [∀ q, Module K (A q)] :
    Module K (G A p) where
  smul k := map (fun _ a => k • a)
  one_smul a := by change map _ _ = _; simp
  mul_smul k l a := by change map _ _ = map _ (map _ _); rw [map_map]; simp [mul_smul]
  smul_zero k := by change map _ _ = _; rw [← global_zero, map_global]; simp
  smul_add k a b := by
    change map _ _ = map _ _ + map _ _
    induction a, b using inductionOn₂
    simp [← germ_add, smul_add]
  add_smul k l a := by
    change map _ _ = map _ _ + map _ _
    induction a using inductionOn
    simp [← germ_add, add_smul]
  zero_smul a := by
    change map _ _ = _
    induction a using inductionOn with | _ U s x =>
    rw [map_germ, ← germ_zero x]
    simp

/-! ## Additive sheaves -/

end OAI.NumberTheory.Transcendence.Site.G

namespace OAI.NumberTheory.Transcendence.Sheets
open Site (G)
variable {S : Site} {A : S.pt → Type*} [∀ p, AddCommGroup (A p)]
variable (a : Sheets A)

section
variable [a.Additive]

@[simp] theorem coact_zero (p : S.pt) : a.coact p 0 = 0 :=
  (Additive.zero (a := a) inferInstance).coact p

@[simp] theorem coact_add (p : S.pt) (x y : A p) :
    a.coact p (x + y) = a.coact p x + a.coact p y :=
  (Additive.add (a := a) inferInstance).coact ..

@[simp] theorem coact_neg (p : S.pt) (x : A p) :
    a.coact p (-x) = -a.coact p x :=
  (Additive.neg (a := a) inferInstance).coact ..

def coactAddHom (p : S.pt) : A p →+ G A p where
  toFun := a.coact p
  map_zero' := a.coact_zero p
  map_add' := a.coact_add p

@[simp] theorem coactAddHom_apply (p : S.pt) (x : A p) : a.coactAddHom p x = a.coact p x := rfl

@[simp] theorem coact_sub (p : S.pt) (x y : A p) :
    a.coact p (x - y) = a.coact p x - a.coact p y :=
  map_sub (a.coactAddHom p) x y

end

end OAI.NumberTheory.Transcendence.Sheets
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Comonad_Geom
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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

/-- Pull a germ at `f p` back to a germ at `p`. -/
def gMap : G A (f p) → G (fun q => A (f q)) p :=
  G.lift (fun {U} s x => G.map (fun q => s (f q)) ((f.over U).coact p x)) (by
    intro _ _ _ i y
    rw [(f.map i).coact, G.map_map])

theorem gMap_germ (s : T.Fam A U) (x : T.ptOver U (f p)) :
    f.gMap (G.germ s x) = G.map (fun q => s (f q)) ((f.over U).coact p x) := rfl

theorem gMap_germ_good (s : T.Fam A U) {u : S.Fam (fun q => T.ptOver U (f q)) D}
    (hu : (f.over U).Good u) (x : S.ptOver D p) :
    f.gMap (G.germ s (u p x)) = G.germ (fun q y => s (f q) (u q y)) x := by
  rw [gMap_germ, (f.over U).coact_good hu, G.map_germ]

@[simp] theorem gMap_global (s : ∀ q, A q) :
    f.gMap (G.global s (f p)) = G.global (fun q => s (f q)) p := by
  obtain ⟨U, ⟨x⟩⟩ := T.inhabited (f p)
  obtain ⟨D, y, u, hu, rfl⟩ := (f.over U).exists_good x
  rw [G.global_eq_germ s (u p y), gMap_germ_good _ _ hu, ← G.global_eq_germ]

theorem gMap_map (g : ∀ q, A q → B q) (a : G A (f p)) :
    f.gMap (G.map g a) = G.map (fun q => g (f q)) (f.gMap a) := by
  induction a using G.inductionOn
  rw [G.map_germ, gMap_germ, gMap_germ, G.map_map]

theorem gMap_map₂ (g : ∀ q, A q → B q → C q) (a : G A (f p)) (b : G B (f p)) :
    f.gMap (G.map₂ g a b) = G.map₂ (fun q => g (f q)) (f.gMap a) (f.gMap b) := by
  induction a, b using G.inductionOn₂ with | _ U s t x =>
  obtain ⟨_, _, u, hu, rfl⟩ := (f.over U).exists_good x
  simp [f.gMap_germ_good _ hu]

@[simp] theorem extract_gMap (a : G A (f p)) : (f.gMap a).extract = a.extract := by
  induction a using G.inductionOn
  simp [gMap_germ]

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

@[to_additive (attr := simp)]
theorem gMap_one [∀ q, One (A q)] : f.gMap (p := p) (A := A) 1 = 1 :=
  f.gMap_global (fun _ => 1)

@[to_additive (attr := simp)]
theorem gMap_mul [∀ q, Mul (A q)] (a b : G A (f p)) :
    f.gMap (a*b) = f.gMap a * f.gMap b :=
  f.gMap_map₂ (fun _ => (· * ·)) a b

@[to_additive (attr := simp)]
theorem gMap_inv [∀ q, Inv (A q)] (a : G A (f p)) : f.gMap a⁻¹ = (f.gMap a)⁻¹ :=
  f.gMap_map (fun _ => Inv.inv) a

@[simp] theorem gMap_smul [∀ q, SMul (A q) (B q)] (a : G A (f p)) (b : G B (f p)) :
    f.gMap (a • b) = f.gMap a • f.gMap b :=
  f.gMap_map₂ (fun _ => (· • ·)) a b

/-! ## Germ maps over a geometric morphism -/

variable {X : S.pt → Type*} {Y : S.pt → Type*}

/-- First pull back along `f`, then apply `m` to each stalk. -/
def gOver (m : ∀ p, A (f p) → X p) (a : G A (f p)) : G X p :=
  G.map m (f.gMap a)

variable (m : ∀ p, A (f p) → X p)

@[simp] theorem gOver_global (s : ∀ q, A q) :
    f.gOver m (G.global s (f p)) = G.global (fun q => m q (s (f q))) p := by
  simp [gOver]

theorem map_gOver (n : ∀ q, X q → Y q) (a : G A (f p)) :
    G.map n (f.gOver m a) = f.gOver (fun q x => n q (m q x)) a :=
  G.map_map ..

theorem gOver_map (k : ∀ q, B q → A q) (a : G B (f p)) :
    f.gOver m (G.map k a) = f.gOver (fun q x => m q (k (f q) x)) a := by
  simp [gOver, gMap_map, G.map_map]

@[simp] theorem extract_gOver (a : G A (f p)) : (f.gOver m a).extract = m p a.extract := by
  simp [gOver]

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

theorem gOver_map₂ {Z : S.pt → Type*}
    (u : ∀ p, B (f p) → Y p) (v : ∀ p, C (f p) → Z p)
    (h : ∀ q, A q → B q → C q) (k : ∀ p, X p → Y p → Z p)
    (e : ∀ p x y, v p (h (f p) x y) = k p (m p x) (u p y))
    (a : G A (f p)) (b : G B (f p)) :
    f.gOver v (G.map₂ h a b) = G.map₂ k (f.gOver m a) (f.gOver u b) := by
  simp only [gOver, gMap_map₂, G.map_map₂, G.map₂_map_left, G.map₂_map_right, e]

@[to_additive]
def gOverMulHom [∀ q, MulOneClass (A q)] [∀ p, MulOneClass (X p)]
    (h : ∀ p, A (f p) →* X p) : G A (f p) →* G X p where
  toFun := f.gOver (fun p => h p)
  map_one' := by rw [← G.global_one, gOver_global]; simp
  map_mul' := f.gOver_map₂ (fun p => h p) (fun p => h p) (fun p => h p)
    (fun _ => (· * ·)) (fun _ => (· * ·)) (fun p x y => map_mul (h p) x y)

@[to_additive] theorem gOverMulHom_apply [∀ q, MulOneClass (A q)] [∀ p, MulOneClass (X p)]
    (h : ∀ p, A (f p) →* X p) (a : G A (f p)) :
    f.gOverMulHom h a = f.gOver (fun p => h p) a := rfl

def gOverRingHom [∀ q, Semiring (A q)] [∀ p, Semiring (X p)]
    (h : ∀ p, A (f p) →+* X p) : G A (f p) →+* G X p where
  __ := f.gOverMulHom (fun p => (h p).toMonoidHom)
  __ := f.gOverAddHom (fun p => (h p).toAddMonoidHom)

theorem gOverRingHom_apply [∀ q, Semiring (A q)] [∀ p, Semiring (X p)]
    (h : ∀ p, A (f p) →+* X p) (a : G A (f p)) :
    f.gOverRingHom h a = f.gOver (fun p => h p) a := rfl

end Geom

@[simp] theorem Sheets.coact_const (S : Site) {X : Type*} (p : S.pt) (x : X) :
    (Sheets.const S X).coact p x = G.global (fun _ => x) p :=
  (Sheets.global_const S x).coact p

@[simp] theorem Site.coact_chart (S : Site) {U : S.Obj} (p : S.pt) (x : S.ptOver U p) :
    (S.chart U).coact p x = G.germ (fun _ y => y) x :=
  (S.chart U).coact_good (S.chart_good_id U) x

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Comonad_Finite
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite products and predicates
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Site.G

variable {S : Site} {A : S.pt → Type*} {p : S.pt}
variable {ι : Type*} {P : ι → ∀ q, A q → Prop}

theorem pred_true (a : G A p) : Pred (fun _ _ => True) a := by
  induction a using inductionOn
  exact pred_germ _ (by simp)

theorem pred_forall_mem_iff {s : Set ι} (hs : s.Finite) (a : G A p) :
    Pred (fun q x => ∀ i ∈ s, P i q x) a ↔ ∀ i ∈ s, Pred (P i) a := by
  refine ⟨fun h i hi => h.mono (fun _ _ hh => hh _ hi), ?_⟩
  induction s, hs using Set.Finite.induction_on with
  | empty => simp [pred_true]
  | @insert i s _ _ ih =>
    simp
    exact fun hi hs => hi.and (ih hs)

theorem pred_forall_iff [Finite ι] (a : G A p) :
    Pred (fun q x => ∀ i, P i q x) a ↔ ∀ i, Pred (P i) a := by
  simpa using pred_forall_mem_iff (P := P) Set.finite_univ a

variable {B : ι → S.pt → Type*}

/-- Represent a finite family of germs at the same plot. -/
theorem exists_common {s : Set ι} (hs : s.Finite) (a : ∀ i, G (B i) p) :
    ∃ (U : S.Obj) (x : S.ptOver U p), ∀ i ∈ s, ∃ t, germ t x = a i := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨U, ⟨x⟩⟩ := S.inhabited p
    exact ⟨U, x, by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨U, x, h⟩ := ih
    obtain ⟨V, v, y, e⟩ : ∃ V v, ∃ (y : S.ptOver V p), germ v y = a i := by
      induction a i using inductionOn
      exact ⟨_, _, _, rfl⟩
    obtain ⟨W, w, f, g, rfl, rfl⟩ := S.refine_pair x y
    refine ⟨W, w, ?_⟩
    rintro j (rfl|hj)
    · exact ⟨_, (germ_res v g w).trans e⟩
    · obtain ⟨t, ht⟩ := h j hj
      exact ⟨_, (germ_res t f w).trans ht⟩

def split (a : G (fun q => ∀ i, B i q) p) (i : ι) : G (B i) p :=
  map (fun _ x => x i) a

variable [Finite ι]

@[elab_as_elim] theorem inductionOnPi {F : (∀ i, G (B i) p) → Prop}
    (a : ∀ i, G (B i) p)
    (of_germ : ∀ (U : S.Obj) (s : ∀ i, S.Fam (B i) U) (x : S.ptOver U p),
      F (fun i => germ (s i) x)) : F a := by
  obtain ⟨U, x, h⟩ := exists_common Set.finite_univ a
  obtain ⟨t, e⟩ := Classical.axiom_of_choice (fun i => h i (Set.mem_univ _))
  exact funext e ▸ of_germ U t x

def splitEquiv : G (fun q => ∀ i, B i q) p ≃ (∀ i, G (B i) p) :=
  Equiv.ofBijective split <| by
    constructor
    · intro a b e
      have h : Pred (fun q (x : (∀ i, B i q) × (∀ i, B i q)) => ∀ i, x.1 i = x.2 i) (pair a b) := by
        rw [pred_forall_iff]
        intro i
        rw [pred_eq_iff]
        induction a, b using inductionOn₂
        rw [pair_germ]
        exact congrFun e i
      have h' := h.mono (fun _ _ => funext)
      rw [pred_eq_iff] at h'
      induction a, b using inductionOn₂
      rw [pair_germ] at h'; exact h'
    · intro a
      induction a using inductionOnPi with | _ U s x =>
      exact ⟨germ (fun q y i => s i q y) x, rfl⟩

def bundle (a : ∀ i, G (B i) p) : G (fun q => ∀ i, B i q) p :=
  splitEquiv.symm a

@[simp] theorem split_bundle (a : ∀ i, G (B i) p) : split (bundle a) = a :=
  splitEquiv.apply_symm_apply ..

@[simp] theorem bundle_split (a : G (fun q => ∀ i, B i q) p) : bundle (split a) = a :=
  splitEquiv.symm_apply_apply ..

@[simp] theorem bundle_germ {U : S.Obj} (s : ∀ i, S.Fam (B i) U) (x : S.ptOver U p) :
    bundle (fun i => germ (s i) x) = germ (fun q y i => s i q y) x :=
  bundle_split (B := B) (germ (fun q y i => s i q y) x)

@[simp] theorem extract_bundle (a : ∀ i, G (B i) p) (i : ι) :
    (bundle a).extract i = (a i).extract := by
  induction a using inductionOnPi; simp

end OAI.NumberTheory.Transcendence.Site.G

namespace OAI.NumberTheory.Transcendence.Sheets
open Site (G)
open CategoryTheory

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {P Q : ∀ p, A p → Prop}

/-- A predicate on the stalks defines a subsheaf. -/
def Open (a : Sheets A) (P : ∀ p, A p → Prop) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s : S.Fam A U⦄, a.Good s → ∀ ⦃p : S.pt⦄ (x : S.ptOver U p),
    P p (s p x) → ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q z, P q (s q (S.map i q z))

theorem open_iff_coact (a : Sheets A) (P : ∀ p, A p → Prop) :
    a.Open P ↔ ∀ p x, P p x → G.Pred P (a.coact p x) := by
  constructor
  · intro h p x hx
    obtain ⟨_, y, s, e, hs, rfl⟩ := a.coact_repr p x
    rw [e, G.pred_germ_iff]
    exact h hs y hx
  · intro h _ _ hs _ x hx
    rw [← G.pred_germ_iff, ← a.coact_good hs]
    exact h _ _ hx

theorem Open.coact (h : a.Open P) {p : S.pt} {x : A p} (hx : P p x) :
    G.Pred P (a.coact p x) := (a.open_iff_coact _).1 h p x hx

theorem open_true (a : Sheets A) : a.Open (fun _ _ => True) :=
  (a.open_iff_coact _).2 (fun _ _ _ => G.pred_true _)

theorem Open.and (hp : a.Open P) (hq : a.Open Q) :
    a.Open (fun p x => P p x ∧ Q p x) :=
  (a.open_iff_coact _).2 (fun _ _ h => (hp.coact h.1).and (hq.coact h.2))

theorem Open.congr (hp : a.Open P) (e : ∀ p x, P p x ↔ Q p x) : a.Open Q :=
  show a.Open Q from (show P = Q from funext fun p => funext fun x => propext (e p x)) ▸ hp

theorem Open.preimage (hp : a.Open P) {f : ∀ p, B p → A p} (hf : b.Map a f) :
    b.Open (fun p x => P p (f p x)) := by
  intro _ _ hs _ x hx
  exact hp (hf hs) x hx

theorem Open.image (hp : a.Open P) {f : ∀ p, A p → B p} (hf : a.Map b f) :
    b.Open (fun p y => ∃ x, P p x ∧ f p x = y) := by
  rw [open_iff_coact]
  rintro p _ ⟨x, hx, rfl⟩
  rw [hf.coact]
  exact (hp.coact hx).map (fun _ u h => ⟨u, h, rfl⟩)

theorem Map.open_range {f : ∀ p, A p → B p} (hf : a.Map b f) :
    b.Open (fun p y => ∃ x, f p x = y) := by
  simpa using a.open_true.image hf

/-- Sheaf induced on a family by an injection with open range. -/
def induceOpen (a : Sheets A) (i : ∀ p, B p → A p)
    (hi : ∀ p, Function.Injective (i p))
    (ho : a.Open (fun p y => ∃ x, i p x = y)) : Sheets B where
  Good s := a.Good (fun p x => i p (s p x))
  res f _ hs := a.res f hs
  locality h := a.locality h
  exists_good := by
    intro p x
    obtain ⟨U, u, s, hs, e⟩ := a.exists_good (i p x)
    obtain ⟨V, v, j, rfl, h⟩ := ho hs u ⟨x, e.symm⟩
    obtain ⟨t, ht⟩ := Classical.axiom_of_choice (fun q => Classical.axiom_of_choice (h q))
    refine ⟨V, v, t, ?_, hi p ((ht ..).trans e)⟩
    exact (hs.res j).congr (fun q y => (ht q y).symm)
  local_eq hs ht p x h := by
    obtain ⟨V, v, j, e, f⟩ := a.local_eq hs ht x (congrArg (i p) h)
    exact ⟨V, v, j, e, fun q y => hi q (f q y)⟩

def Open.sub (hp : a.Open P) : Sheets (fun p => Subtype (P p)) :=
  a.induceOpen (fun _ => Subtype.val) (fun _ => Subtype.val_injective)
    (hp.congr (by simp))

theorem Open.map_val (hp : a.Open P) : hp.sub.Map a (fun _ => Subtype.val) :=
  fun _ _ h => h

end OAI.NumberTheory.Transcendence.Sheets
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Scheme_Stalk
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

lemma comp_mapOs' (x : X) (y : Y) (z : Z) (h : f x = y) (i : g y = z) :
    (f ≫ g).mapOs' x z ((congrArg g h).trans i) =
      (f.mapOs' x y h).comp (g.mapOs' y z i) := by
  subst y z; exact f.comp_mapOs g x

end Hom

variable (X)

variable {X} {x : X} {s t : X.Raw}

variable {U : Set X}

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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Local
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_rawOf _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul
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

lemma eval_def (x : X.pt A) (s : X.Raw) : x.eval s = x.evalOs (s x.support) := rfl

lemma eval_congr (x : X.pt A) {s t : X.Raw} (h : s x.support = t x.support) :
    x.eval s = x.eval t :=
  congrArg x.evalOs h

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

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.instIsOpenImmersionOfAffine _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

variable (f : X ⟶ S)

theorem IsProjective.isProper [IsProjective f] : IsProper f := by
  obtain ⟨ι, _, g, hg⟩ := IsProjective.embedding (f := f)
  rw [← prod.lift_fst f g]
  infer_instance

theorem IsProjective.isQuasiProjective [IsProjective f] : IsQuasiProjective f := by
  have := IsProjective.isProper f
  obtain ⟨ι, _, g, hg⟩ := IsProjective.embedding (f := f)
  exact ⟨⟨ι, ‹_›, g, inferInstance⟩, inferInstance⟩

theorem IsQuasiProjective.isSeparated [IsQuasiProjective f] : IsSeparated f := by
  obtain ⟨ι, _, g, hg⟩ := IsQuasiProjective.embedding (f := f)
  rw [← prod.lift_fst f g]
  infer_instance

theorem IsQuasiProjective.locallyOfFiniteType [IsQuasiProjective f] : LocallyOfFiniteType f := by
  obtain ⟨ι, _, g, hg⟩ := IsQuasiProjective.embedding (f := f)
  rw [← prod.lift_fst f g]
  infer_instance

theorem isProjective_iff :
    IsProjective f ↔ IsQuasiProjective f ∧ IsProper f := by
  constructor
  · intro h
    exact ⟨IsProjective.isQuasiProjective f, IsProjective.isProper f⟩
  · rintro ⟨h, _⟩
    obtain ⟨ι, _, g, hg⟩ := IsQuasiProjective.embedding (f := f)
    have : IsProper (prod.lift f g) :=
      (IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance)
    exact ⟨ι, ‹_›, g, ⟨⟨(prod.lift f g).isEmbedding, (prod.lift f g).isClosedMap.isClosed_range⟩⟩⟩

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Chart
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

/-- Identification with the standard open and ratio on `Proj ℤ[xᵢ]`, made
precise as equality of triples (scheme, open, section). -/
theorem chart_ratio_eq_proj :
    (⟨PSpace ι, chart i, ratio i j⟩ : Σ S : Scheme.{0}, Σ U : S.Opens, Γ(S, U)) =
    ⟨Proj 𝒜, Proj.basicOpen 𝒜 (_root_.MvPolynomial.X i), Proj.awayToSection 𝒜 _
      (HomogeneousLocalization.mk ⟨1, ⟨_root_.MvPolynomial.X j, isHomogeneous_X _ _⟩,
        ⟨_root_.MvPolynomial.X i, isHomogeneous_X _ _⟩, Submonoid.mem_powers _⟩)⟩ := by
  let t (S) (a : Atlas ι S) :=
    (⟨S, a.U i, a.r i j⟩ : Σ S : Scheme.{0}, Σ U : S.Opens, Γ(S, U))
  suffices ∀ (S : Scheme.{0}) (h : Proj 𝒜 = S),
      t S (h ▸ projAtlas) = t _ projAtlas from this _ (eq_proj ι).symm
  rintro _ rfl
  rfl

end AlgebraicGeometry.PSpace

namespace AlgebraicGeometry.PSpace

open MvPolynomial Limits

variable {T S : Scheme.{0}} {ι : Type} (i : ι)

section Relative
variable (S)

theorem exists_mem_relChart (x : ↥(S ⨯ PSpace ι)) : ∃ i, x ∈ relChart S i :=
  exists_mem_chart ((prod.snd : S ⨯ PSpace ι ⟶ _) x)

variable {S}

variable (S)

local notation "U" => relChart S i

theorem isAffineOpen_relChart [IsAffine S] : IsAffineOpen U :=
  IsAffine.of_isIso (relChartIso S i).hom

end Relative

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_ProjectiveLine_Line
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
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

lemma hom_ext {f g : X ⟶ ProjectiveLine S}
    (h : f ≫ π S = g ≫ π S)
    (h' : f ≫ prod.snd = g ≫ prod.snd) : f = g :=
  prod.hom_ext h h'

/-! ## Charts -/

variable {i j : Fin 2}

/-! ## Coordinates -/

/-! ## The affine line as a chart -/

/-! ## Constructor -/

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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Density
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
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

namespace IsSchemeTheoreticallyDominant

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

end IsSchemeTheoreticallyDominant

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_BaseChange
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.instIsOpenImmersionOfAffine _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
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

section BaseChange

variable {f : X ⟶ S} {f' : X' ⟶ S'} {a : X' ⟶ X} {b : S' ⟶ S}

lemma IsProjective.of_isPullback (sq : IsPullback a f' f b)
    (h : IsProjective f) : IsProjective f' where
  embedding := by
    obtain ⟨ι, _, g, hg⟩ := h.embedding
    exact ⟨ι, ‹_›, a ≫ g, MorphismProperty.of_isPullback
      (isPullback_prodLift_of_isPullback sq g) hg⟩

instance instIsProjectiveFstScheme [IsProjective f] : IsProjective (pullback.fst b f) :=
  IsProjective.of_isPullback (IsPullback.of_hasPullback b f).flip ‹IsProjective f›

end BaseChange

variable (f : X ⟶ Y) (g : Y ⟶ S)

lemma IsProjective.of_comp [IsSeparated g] [IsProjective (f ≫ g)] :
    IsProjective f := by
  obtain ⟨hq, hp⟩ := (isProjective_iff (f ≫ g)).mp inferInstance
  exact (isProjective_iff f).mpr
    ⟨IsQuasiProjective.of_comp f g, IsProper.of_comp f g⟩

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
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

end RingSh

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Sections
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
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

variable {R : RingSh S}

variable {U V : S.Obj} {E : S.pt → Type*} {e : Sheets E}
open CategoryTheory

namespace RingSh

variable (R)

/-- Evaluation on a chart. -/
abbrev germ (U : S.Obj) (p : S.pt) (x : S.ptOver U p) : R.Sec U →+* R p :=
  R.eval _ p x

end RingSh

namespace ModSh

variable (M : ModSh R)

abbrev germ (U : S.Obj) (p : S.pt) (x : S.ptOver U p) :
    M.Sec U →ₛₗ[R.germ U p x] M p :=
  M.eval _ p x

end ModSh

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
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Map
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_TopSite_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_TopSite_Reg
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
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

theorem Map₂.regOn (hg : a.Map₂ b d g) (hs : a.RegOn W s) (hr : b.RegOn W r) :
    d.RegOn W (fun y => g y (s y) (r y)) :=
  fun _ hx => hg.regAt (hs hx) (hr hx)

end

section Additive

variable [∀ x, AddCommGroup (A x)] [a.Additive]

theorem regOn_zero (a : TopSheets A) [a.Additive] (W : Set X) : a.RegOn W 0 :=
  (Additive.zero (a := a) inferInstance).regOn W

theorem RegAt.sub (hs : a.RegAt x s) (ht : a.RegAt x t) : a.RegAt x (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

def regAtAddSubgroup (a : TopSheets A) [a.Additive] (x : X) :
    AddSubgroup (∀ x, A x) where
  carrier := {s | a.RegAt x s}
  add_mem' := RegAt.add
  zero_mem' := a.regAt_zero x
  neg_mem' := RegAt.neg

theorem RegOn.add (hs : a.RegOn W s) (ht : a.RegOn W t) : a.RegOn W (s + t) :=
  (Additive.add (a := a) inferInstance).regOn hs ht

theorem RegOn.neg (hs : a.RegOn W s) : a.RegOn W (-s) :=
  (Additive.neg (a := a) inferInstance).regOn hs

theorem RegOn.sub (hs : a.RegOn W s) (ht : a.RegOn W t) : a.RegOn W (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

end Additive

end Sheets

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_TopSite_Local
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Top
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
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

variable [∀ x, CommRing (A x)]

def regAtSubring (a : TopSheets A) [a.Additive] [a.HasMul] (x : X) :
    Subring (∀ x, A x) where
  __ := a.regAtAddSubgroup x
  mul_mem' := RegAt.mul
  one_mem' := a.regAt_one x

variable [a.Additive] [a.HasMul]

lemma RegAt.pow (h : a.RegAt x s) (n : ℕ) : a.RegAt x (s ^ n) :=
  (a.regAtSubring x).pow_mem h n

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

end Sheets

variable {R : RingSh (TopSite X)}

namespace RingSh

variable (M : RingSh (TopSite X))

lemma exists_regAt (v : M x) : ∃ s, M.RegAt x s ∧ s x = v :=
  M.sheets.exists_regAt v

end RingSh

namespace ModSh

variable (M : ModSh R)

lemma regOn_zero (W : Set X) : M.RegOn W 0 := M.sheets.regOn_zero W

variable {M} {N : ModSh R} {s : M.Raw}

lemma Hom.regAt (f : M.Hom N) (h : M.RegAt x s) : N.RegAt x (f.rawMap s) :=
  f.good.regAt h

end ModSh

namespace ModSh

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}
  {f g : ∀ x, M x →ₗ[R x] N x} {s : M.Raw}

lemma Hom.homRegOn (f : M.Hom N) (W : Set X) : M.HomRegOn N W f :=
  fun _ _ _ h ↦ f.regAt h

lemma homRegOn_id (M : ModSh R) (W : Set X) :
    M.HomRegOn M W (fun _ ↦ .id) :=
  (Hom.id M).homRegOn W

lemma homRegOn_zero (M : ModSh R) (N : ModSh R) (W : Set X) :
    M.HomRegOn N W 0 :=
  (0 : M.Hom N).homRegOn W

namespace HomRegOn

variable (hf : M.HomRegOn N W f)
include hf

lemma regOn (hs : M.RegOn W s) : N.RegOn W (fun y ↦ f y (s y)) :=
  fun _ hy ↦ hf hy (hs hy)

lemma mono {W' : Set X} (h : W' ⊆ W) : M.HomRegOn N W' f :=
  fun _ hx _ h' ↦ hf (h hx) h'

lemma comp {g : ∀ x, P x →ₗ[R x] M x} (hg : P.HomRegOn M W g) :
    P.HomRegOn N W (fun x ↦ (f x).comp (g x)) :=
  fun _ hx _ h ↦ hf hx (hg hx h)

lemma congr (h : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, f y = g y) : M.HomRegOn N W g := by
  intro x hx s hs
  exact (hf hx hs).congr ((h x hx).mono fun y e ↦ DFunLike.congr_fun e (s y))

lemma congr_of_isOpen (ho : IsOpen W) (h : ∀ y ∈ W, f y = g y) : M.HomRegOn N W g :=
  hf.congr fun _ hx ↦ mem_of_superset (ho.mem_nhds hx) (fun _ hy ↦ h _ hy)

end HomRegOn
end ModSh

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Line
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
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

namespace LineBundle

variable {L M : LineBundle R} {s t : R.Raw} {u v : R.Rawˣ} {x : X} {U : Set X}

theorem RegAt.congr (h : L.RegAt x s) (e : ∀ᶠ y in 𝓝 x, s y = t y) :
    L.RegAt x t :=
  Sheets.RegAt.congr h e

theorem RegAt.exists_regOn (h : L.RegAt x s) :
    ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ L.RegOn U s :=
  Sheets.RegAt.exists_regOn h

theorem RegAt.sub (hs : L.RegAt x s) (ht : L.RegAt x t) : L.RegAt x (s - t) :=
  Sheets.RegAt.sub hs ht

end LineBundle

namespace LineBundle

variable {L M : LineBundle R} {s t : R.Raw} {u v : R.Rawˣ} {x : X} {U : Set X}

theorem toMod_mul : (L * M).toMod = M.toMod.twist L := rfl

theorem RegAt.pow (hs : L.RegAt x s) (n : ℕ) :
    (L ^ n).RegAt x (s ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact regAt_one R x
  | succ _ ih => rw [pow_succ, pow_succ]; exact ih.mul hs

theorem RegAt.of_mul (h : (L * M).RegAt x (s * t)) (hs : L.RegAt x s)
    (hu : IsUnit (s x)) : M.RegAt x t := by
  obtain ⟨a, ha, e⟩ := hs.exists_inv hu
  have := ha.mul h
  rw [inv_mul_cancel_left] at this
  exact this.congr (e.mono fun y hy => by
    rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, mul_comm _ (s y), hy, one_mul])

theorem RegAt.unitize (hs : L.RegAt x s) (h : IsUnit (s x)) :
    L.RegAt x ↑(unitize s) :=
  hs.congr ((hs.eventually_isUnit h).mono fun _ hy => (unitize_apply hy).symm)

theorem ext_unit (h : ∀ x, ∃ s, L.RegAt x s ∧ M.RegAt x s ∧ IsUnit (s x)) : L = M :=
  ext_frame fun x =>
    let ⟨_, h₁, h₂, h₃⟩ := h x
    ⟨_, h₁.unitize h₃, h₂.unitize h₃⟩

theorem RegOn.pow (hs : L.RegOn U s) (n : ℕ) :
    (L ^ n).RegOn U (s ^ n) :=
  fun _ hx => (hs hx).pow n

theorem Reg.sub (hs : L.Reg s) (ht : L.Reg t) :
    L.Reg (s - t) :=
  fun x => (hs x).sub (ht x)

theorem reg_one (R : RingSh (TopSite X)) :
    (1 : LineBundle R).Reg 1 :=
  fun x => regAt_one R x

theorem Reg.pow (hs : L.Reg s) (n : ℕ) :
    (L ^ n).Reg (s ^ n) :=
  fun x => (hs x).pow n

theorem RegOn.mono (hs : L.RegOn U s) {V} (i : V ⊆ U) : L.RegOn V s :=
  fun _ hx => hs (i hx)

namespace Isomorphic

theorem pow (h : L.Isomorphic M) (n : ℕ) : (L ^ n).Isomorphic (M ^ n) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u ^ n, by rw [map_pow, mul_pow]⟩

end Isomorphic

end LineBundle

end
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_UnitOpen
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.unitOpen_X _root_.AlgebraicGeometry.PSpace.unitOpen_relX _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul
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

lemma unitOpen_pow (s : X.Raw) {n : ℕ} (hn : n ≠ 0) :
    X.unitOpen (s ^ n) = X.unitOpen s := by
  ext x
  simp [mem_unitOpen, isUnit_pow_iff hn]

variable {X}

lemma RegOn.unitOpen_eq (hs : X.RegOn U s) :
    U ⊓ X.unitOpen s = X.basicOpen hs.sectionOf := by
  rw [unitOpen_congr (t := X.rawOf U hs.sectionOf)
    (fun x hx => by rw [X.rawOf_apply _ hx, hs.germOs_sectionOf]),
    unitOpen_rawOf, inf_eq_right.mpr (X.basicOpen_le _)]

namespace Hom

variable (f : X ⟶ Y)

lemma preimage_unitOpen_le (s : Y.Raw) :
    f ⁻¹ᵁ Y.unitOpen s ≤ X.unitOpen (f.rawMap s) :=
  le_unitOpen.mpr fun x hx => (f.isUnit_rawMap s x).mpr
    (isUnit_of_mem_unitOpen (f.mem_preimage.mp hx))

lemma preimage_unitOpen_of_open (s : Y.Raw) (ho : IsOpenMap f) :
    f ⁻¹ᵁ Y.unitOpen s = X.unitOpen (f.rawMap s) := by
  refine le_antisymm (f.preimage_unitOpen_le s) (fun x hx => ?_)
  rw [f.mem_preimage, mem_unitOpen]
  refine Eventually.filter_mono (ho.nhds_le x) (eventually_map.mpr ?_)
  exact (mem_unitOpen.mp hx).mono fun y => (f.isUnit_rawMap s y).mp

/-! Additional API for restriction along open immersions. -/

lemma rawMap_surjective_of_injective (hi : Function.Injective f)
    (hs : ∀ x, Function.Surjective (f.mapOs x)) :
    Function.Surjective f.rawMap := by
  intro t
  have (y : Y) : ∃ a, ∀ x e, f.mapOs' x y e a = t x := by
    by_cases h : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := h
      obtain ⟨a, ha⟩ := hs x (t x)
      exact ⟨a, fun z e => by obtain rfl := hi e; exact ha⟩
    · exact ⟨0, fun x e => (h ⟨x,e⟩).elim⟩
  choose s hs using this
  exact ⟨s, funext fun x => hs (f x) x rfl⟩

lemma rawMap_surjective [IsOpenImmersion f] : Function.Surjective f.rawMap :=
  f.rawMap_surjective_of_injective f.isOpenEmbedding.injective
    fun x => (f.bijective_mapOs x).surjective

lemma regAt_rawMap_iff_of_open
    (ho : IsOpenMap f) (hi : ∀ x, Function.Injective (f.mapOs x))
    (x : X) (s : Y.Raw) :
    X.RegAt x (f.rawMap s) ↔ Y.RegAt (f x) s := by
  refine ⟨?_, fun h => h.map f x⟩
  intro h
  obtain ⟨t, ht, e⟩ := Y.exists_regAt (s (f x))
  have := (ht.map f x).eventuallyEq h (congrArg (f.mapOs x) e)
  exact ht.congr (Eventually.filter_mono (ho.nhds_le x)
    (eventually_map.mpr (this.mono fun z hz => hi z hz)))

lemma regAt_rawMap_iff [IsOpenImmersion f] (x : X) (s : Y.Raw) :
    X.RegAt x (f.rawMap s) ↔ Y.RegAt (f x) s :=
  f.regAt_rawMap_iff_of_open f.isOpenEmbedding.isOpenMap
    (fun y => (f.bijective_mapOs y).injective) x s

end Hom

end

end AlgebraicGeometry.Scheme
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Scheme_Sheaf
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne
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

instance instModuleOsStalk (M : ModSh X.𝒪) (x : X) : Module (X.Os x) (M x) := M.instModule x


end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_LineScheme
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom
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

theorem RegAt.line {x : X} {s : X.Raw} (h : X.RegAt x s) : (1 : X.Line).RegAt x s :=
  h.to𝒪

theorem RegOn.line {U} {s : X.Raw} (h : X.RegOn U s) : (1 : X.Line).RegOn U s :=
  h.to𝒪

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle

section

variable {L M : X.Line} {s t : X.Raw} {u : X.Rawˣ} {x : X} {U : Set X}

theorem isomorphic_iff :
    L.Isomorphic M ↔ ∃ u, X.principalLine u * L = M :=
  Iff.rfl

theorem exists_frame' (L : X.Line) (x : X) :
    ∃ u : X.Rawˣ, L.RegAt x u.val :=
  L.exists_frame x

end

section

variable (f : X ⟶ Y) {L M : Y.Line} {s : Y.Raw} {U : Set Y}

theorem RegAt.pull (x : X) (h : L.RegAt (f x) s) :
    (f.lineMap L).RegAt x (f.rawMap s) :=
  f.map𝒪.regAt_lineMap h

variable [IsOpenImmersion f]

theorem regAt_pull_iff (x : X) :
    (f.lineMap L).RegAt x (f.rawMap s) ↔ L.RegAt (f x) s := by
  obtain ⟨u, hu⟩ : ∃ u : Y.Rawˣ, L.RegAt (f x) u.val := L.exists_frame (f x)
  have hv : (f.lineMap L).RegAt x (Units.map f.rawMap.toMonoidHom u).val := hu.pull f x
  rw [hv.frame_iff', hu.frame_iff', ← map_inv, ← f.regAt_rawMap_iff, map_mul]
  rfl

theorem reg_pull_iff :
    (f.lineMap L).Reg (f.rawMap s) ↔ L.RegOn (Set.range f) s := by
  simp [Reg, RegOn, regAt_pull_iff]

end

variable {L M : X.Line}

theorem reg_pull_ι {s : X.Raw} (U : X.Opens) :
    (U.ι.lineMap L).Reg (U.ι.rawMap s) ↔ L.RegOn U s := by
  rw [reg_pull_iff, U.range_ι]

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Tautological
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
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

namespace Generates

variable {v : σ → T.Raw}

theorem unique (h : L.Generates v) (hr : ∀ i, M.Reg (v i)) : L = M :=
  ext_unit fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit x
    ⟨v i, h.reg i x, hr i x, hi⟩

theorem cancel {a b : T.Raw} (h : L.Generates v) (e : ∀ i, a * v i = b * v i) :
    a = b := by
  funext x
  obtain ⟨i, hi⟩ := h.exists_isUnit x
  exact hi.mul_left_inj.mp (congrFun (e i) x)

end Generates
end
end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.PSpace

open LineBundle

variable {f g : T ⟶ PSpace ι}

namespace HasCoords

theorem line_eq (h : HasCoords f s) (hr : ∀ i, L.Reg (s i)) :
    h.line = L :=
  h.generates.unique hr

theorem lineMap_isomorphic (h : HasCoords f s) (hr : ∀ i, L.Reg (s i)) :
    (f.lineMap (O1 ι)).Isomorphic L :=
  ⟨h.unit, h.line_eq hr⟩

theorem mem_chart (h : HasCoords f s) (i : ι) (x : T) :
    f x ∈ chart i ↔ IsUnit (s i x) := by
  rw [← f.mem_preimage, h.preimage_chart, (h.generates.reg i).mem_unitOpen]

theorem eq_iff (hf : HasCoords f s) (hg : HasCoords g t) :
    f = g ↔ ∃ u : T.Rawˣ, ∀ i, u.val * s i = t i := by
  constructor
  · rintro rfl
    exact hf.exists_scale hg
  · rintro ⟨u, hu⟩
    exact (hf.scale_of u hu).unique hg

theorem eq_iff_cross (hf : HasCoords f s) (hg : HasCoords g t) :
    f = g ↔ ∀ i j, s i * t j = s j * t i := by
  constructor
  · rintro rfl
    exact hf.cross hg
  · intro h
    exact (hf.of_cross hg.exists_isUnit h).unique hg

end HasCoords

end AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.LineBundle.Generates

variable (h : L.Generates s)
include h

theorem hom_lineMap : (h.hom.lineMap (PSpace.O1 ι)).Isomorphic L :=
  h.hasCoords.lineMap_isomorphic h.reg

theorem preimage_chart (i : ι) :
    h.hom ⁻¹ᵁ PSpace.chart i = T.unitOpen (s i) :=
  h.hasCoords.preimage_chart i

end OAI.NumberTheory.Transcendence.LineBundle.Generates

namespace AlgebraicGeometry.PSpace

/-! ### Relative projective space -/

open Limits
variable (S : Scheme.{0})

/-- Relative O(1). -/
abbrev relO1 (ι : Type) : (S ⨯ PSpace ι).Line :=
  (prod.snd : S ⨯ PSpace ι ⟶ _).lineMap (O1 ι)

theorem reg_relX (i : ι) : (relO1 S ι).Reg (relX S i) :=
  (reg_X i).pull _

theorem isUnit_relX (i : ι) (x : ↥(S ⨯ PSpace ι)) :
    IsUnit (relX S i x) ↔ x ∈ relChart S i :=
  ((hasCoords_relX S).mem_chart i x).symm

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Segre
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

variable {ι κ : Type} {T : Scheme.{0}}

local notation "p" => (prod.fst : PSpace ι ⨯ PSpace κ ⟶ _)
local notation "q" => (prod.snd : PSpace ι ⨯ PSpace κ ⟶ _)

variable (ι κ)

variable {ι κ}

theorem hasCoords_comp_segre (f : T ⟶ PSpace ι ⨯ PSpace κ) :
    HasCoords (f ≫ segre ι κ)
      (fun ij => (f ≫ p).rawMap (X ij.1) * (f ≫ q).rawMap (X ij.2)) := by
  simpa only [map_mul, Scheme.Hom.comp_rawMap, RingHom.comp_apply]
    using (hasCoords_segre ι κ).comp f

lemma factor_eq {f g : T ⟶ PSpace ι} {b b' : κ → T.Raw}
    {L : T.Line} (hb : L.Generates b) (c : T.Raw)
    (e : ∀ i j, c * (g.rawMap (X i) * b' j) = f.rawMap (X i) * b j) :
    f = g := by
  apply ((hasCoords_pull_X f).eq_iff_cross (hasCoords_pull_X g)).mpr
  intro i i'
  apply hb.cancel
  intro j
  rw [mul_right_comm _ _ (b j), ← e, mul_right_comm (f.rawMap _) _ (b j), ← e]
  ac_rfl

theorem segre_mono (ι κ : Type) : Mono (segre ι κ) := by
  constructor
  intro T f g e
  obtain ⟨u, hu⟩ := ((hasCoords_comp_segre g).eq_iff (hasCoords_comp_segre f)).mp e.symm
  exact prod.hom_ext
    (factor_eq (b' := fun j => (g ≫ prod.snd).rawMap (X j))
      (generates_pull_X (f ≫ prod.snd)) u.val (fun i j => hu (i,j)))
    (factor_eq (b' := fun i => (g ≫ prod.fst).rawMap (X i))
      (generates_pull_X (f ≫ prod.fst)) u.val (fun j i => by
        rw [mul_comm ((g ≫ prod.snd).rawMap _), mul_comm ((f ≫ prod.snd).rawMap _)]
        exact hu (i,j)))

instance instIsClosedImmersionSegreOfFinite [Finite ι] [Finite κ] : IsClosedImmersion (segre ι κ) := by
  rw [IsClosedImmersion.iff_isProper_and_mono]
  refine ⟨?_, segre_mono ι κ⟩
  rw [← IsProper.comp_iff (g := terminal.from _),
    Subsingleton.elim (segre ι κ ≫ _) (p ≫ terminal.from _)]
  infer_instance

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Projective
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

theorem IsQuasiProjective.of_isImmersion [IsImmersion f] [QuasiCompact f] :
    IsQuasiProjective f where
  embedding := by
    obtain ⟨h, _⟩ := PSpace.exists_hom_chart (T := X) () (fun _ => 0)
    refine ⟨_, inferInstance, h, ?_⟩
    exact @IsImmersion.of_comp _ _ _ (prod.lift f h) prod.fst (by rw [prod.lift_fst]; infer_instance)
  quasiCompact := inferInstance

theorem IsProjective.of_isClosedImmersion [IsClosedImmersion f] : IsProjective f :=
  (isProjective_iff f).mpr ⟨IsQuasiProjective.of_isImmersion f, inferInstance⟩

instance instIsProjectiveFstSchemeOfFinite [Finite ι] : IsProjective (prod.fst : S ⨯ PSpace ι ⟶ _) :=
  ⟨ι, inferInstance, prod.snd, by
    rw [prod.lift_fst_snd]; infer_instance⟩

set_option backward.isDefEq.respectTransparency.types false in
instance IsQuasiProjective.comp [hf : IsQuasiProjective f] [hg : IsQuasiProjective g] :
    IsQuasiProjective (f ≫ g) where
  quasiCompact :=
    have := hf.quasiCompact
    have := hg.quasiCompact
    inferInstance
  embedding := by
    obtain ⟨ι, _, a, ha⟩ := hf.embedding
    obtain ⟨κ, _, b, hb⟩ := hg.embedding
    let e := prod.lift f a ≫ prod.map (prod.lift g b) (𝟙 _) ≫
      (Limits.prod.associator S (PSpace κ) (PSpace ι)).hom ≫ prod.map (𝟙 S) (PSpace.segre κ ι)
    have : IsImmersion (prod.map (prod.lift g b) (𝟙 (PSpace ι))) :=
      MorphismProperty.prod_map_mem @IsImmersion hb inferInstance
    have : IsImmersion (prod.map (𝟙 S) (PSpace.segre κ ι)) :=
      MorphismProperty.prod_map_mem @IsImmersion inferInstance inferInstance
    have he : e ≫ prod.fst = f ≫ g := by
      unfold e
      rw [Category.assoc, Category.assoc, Category.assoc, prod.map_fst, Category.comp_id,
        Limits.prod.associator_hom, prod.lift_fst, prod.map_fst_assoc, prod.lift_fst,
        prod.lift_fst_assoc]
    refine ⟨_, inferInstance, e ≫ prod.snd, ?_⟩
    rw [← he, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
    unfold e
    infer_instance

instance IsProjective.comp [hf : IsProjective f] [hg : IsProjective g] :
    IsProjective (f ≫ g) := by
  obtain ⟨_, _⟩ := (isProjective_iff f).mp hf
  obtain ⟨_, _⟩ := (isProjective_iff g).mp hg
  exact (isProjective_iff _).mpr ⟨inferInstance, inferInstance⟩

instance (priority := low) instIsProjectiveOfIsIsoScheme [IsIso f] : IsProjective f := .of_isClosedImmersion f

theorem IsQuasiProjective.comp_iff [IsQuasiProjective g] :
    IsQuasiProjective (f ≫ g) ↔ IsQuasiProjective f :=
  have := IsQuasiProjective.isSeparated g
  ⟨fun _ => .of_comp f g, fun _ => .comp f g⟩

theorem IsProjective.comp_iff [IsProjective g] :
    IsProjective (f ≫ g) ↔ IsProjective f :=
  have := IsProjective.isProper g
  ⟨fun _ => .of_comp f g, fun _ => .comp f g⟩

/-! ## Affine morphisms and affine space -/

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_PBC_Chow
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A Chow lemma

An elementary Chow lemma for proper schemes (irreducible, or lifting one point)
with projectivity using only products of projective lines. Used for reductions to
two types of maps in comparison questions.
-/

noncomputable section

namespace AlgebraicGeometry

open CategoryTheory Limits

variable {S X Y D T : Scheme.{0}}

namespace BoxProjective

theorem isProjective {f : X ⟶ Y} (h : BoxProjective f) : IsProjective f := by
  induction h with
  | closed => exact .of_isClosedImmersion _
  | line => infer_instance
  | comp => infer_instance

theorem isProper {f : X ⟶ Y} (h : BoxProjective f) : IsProper f :=
  h.isProjective.isProper _

section Chart

variable {J : Type}

open ProjectiveLine

lemma mark_lift (s : X ⟶ S) (p : J → (X ⟶ ProjectiveLine S))
    (hb : ∀ j, p j ≫ π S = s)
    (h : ∀ j, Lands (p j) 0) :
    ∃ m : X ⟶ 𝔸(J; S), m ≫ 𝔸(J; S) ↘ S = s ∧ ∀ j, m ≫ mark S j = p j := by
  refine ⟨AffineSpace.homOfVector s (fun j => (h j).coord), AffineSpace.homOfVector_over .., fun j => ?_⟩
  rw [mark, comp_mk, AffineSpace.homOfVector_over, AffineSpace.homOfVector_appTop_coord, ← hb j]
  exact (h j).mk_coord

/--
Suppose given a chart U in X/S with a closed embedding in affine space.
On Y over X, projective coordinates record this chart along the dense D.
Then Y→X is determined by these coordinates and base S whenever the
chart applies.
-/
lemma chart_ext [Finite J] (f : X ⟶ S) [IsSeparated f]
    {U : Scheme.{0}} (u : U ⟶ X) [IsOpenImmersion u]
    (e : U ⟶ 𝔸(J; S)) [IsClosedImmersion e] (ef : e ≫ 𝔸(J; S) ↘ S = u ≫ f)
    (d : D ⟶ Y) [IsSchemeTheoreticallyDominant d] [QuasiCompact d]
    (z : Y ⟶ X) (l : D ⟶ U) (hl : d ≫ z = l ≫ u)
    (p : J → (Y ⟶ ProjectiveLine S))
    (pb : ∀ j, p j ≫ π S = z ≫ f)
    (pl : ∀ j, d ≫ p j = l ≫ e ≫ mark S j)
    (a b : T ⟶ Y)
    (base : a ≫ z ≫ f = b ≫ z ≫ f)
    (eq : ∀ j, a ≫ p j = b ≫ p j)
    (c : T ⟶ U) (hc : a ≫ z = c ≫ u) :
    a ≫ z = b ≫ z := by
  -- Over U, coordinates agree
  have claim (j : J) : b ≫ p j = c ≫ e ≫ mark S j := by
    have := denseFactor d (pullback.fst z u) (pullback.lift _ _ hl) (pullback.lift_fst ..)
    have h : pullback.fst z u ≫ p j = pullback.snd z u ≫ e ≫ mark S j := by
      refine IsSchemeTheoreticallyDominant.ext (π S) ?_ (pullback.lift _ _ hl) ?_
      · rw [Category.assoc, pb, pullback.condition_assoc, Category.assoc, Category.assoc,
          mark, mk_π, ef]
      · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, pl]
    rw [← eq]
    simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using pullback.lift _ _ hc ≫= h

  -- Finite-coordinate locus, through which b factors
  let W : Y.Opens := ⨅ j, p j ⁻¹ᵁ chart S 0
  have lands (j : J) : Lands (W.ι ≫ p j) 0 := by
    intro x _
    have : W ≤ p j ⁻¹ᵁ chart S 0 := iInf_le _ j
    exact this x.2
  obtain ⟨m, mb, mp⟩ := mark_lift (W.ι ≫ z ≫ f) _ (fun j => by rw [Category.assoc, pb]) lands
  have factor {R : Scheme.{0}} (r : R ⟶ Y) (k : R ⟶ U)
      (h : ∀ j, r ≫ p j = k ≫ e ≫ mark S j)
      (hb : r ≫ z ≫ f = k ≫ u ≫ f) :
      ∃ r' : R ⟶ W, r' ≫ W.ι = r ∧ r' ≫ m = k ≫ e := by
    have hr : Set.range r ⊆ Set.range W.ι := by
      rw [W.range_ι, TopologicalSpace.Opens.coe_iInf]
      rintro _ ⟨x, rfl⟩
      apply Set.mem_iInter.mpr
      intro j
      change (r ≫ p j) x ∈ chart S 0
      rw [h]
      exact (mark_lands ..).mem _
    refine ⟨_, IsOpenImmersion.lift_fac _ _ hr, mark_ext ?_ fun j => ?_⟩
    · rw [Category.assoc, mb, IsOpenImmersion.lift_fac_assoc, hb, Category.assoc, ef]
    · rw [Category.assoc, mp, IsOpenImmersion.lift_fac_assoc, h, Category.assoc]
  obtain ⟨d', hd', hd⟩ := factor d l pl (by rw [← Category.assoc, hl, Category.assoc])
  obtain ⟨b', hb', hb⟩ := factor b c claim (by rw [← base, ← Category.assoc, hc, Category.assoc])

  -- W maps to U
  have := denseFactor d W.ι d' hd'
  obtain ⟨w, hw⟩ := IsSchemeTheoreticallyDominant.exists_lift d' m l e hd
  have hwz : W.ι ≫ z = w ≫ u := by
    refine IsSchemeTheoreticallyDominant.ext f ?_ d' ?_
    · rw [Category.assoc, ← mb, ← hw, Category.assoc, ef, Category.assoc]
    · have : l = d' ≫ w := by rw [← cancel_mono e, Category.assoc, hw, hd]
      rw [← Category.assoc, hd', hl, this, Category.assoc]
  have : c = b' ≫ w := by rw [← cancel_mono e, Category.assoc, hw, hb]
  rw [hc, this, Category.assoc, ← hwz, ← Category.assoc, hb']

end Chart

open ProjectiveLine

/-- Construction when d lands in all the members of a finite chart cover. -/
lemma build (f : X ⟶ S) [IsProper f] [IsAffine S]
    {ι : Type} [Finite ι] (U : ι → X.Opens) (aff : ∀ i, IsAffineOpen (U i))
    (cov : ∀ x : X, ∃ i, x ∈ U i)
    (d : D ⟶ X) [QuasiCompact d] (land : ∀ i, Set.range d ⊆ ↑(U i)) :
    ∃ (Y : Scheme.{0}) (z : Y ⟶ X) (g : D ⟶ Y), g ≫ z = d ∧ QuasiCompact g ∧
      IsSchemeTheoreticallyDominant g ∧ BoxProjective z ∧ BoxProjective (z ≫ f) := by
  have (i : ι) : IsAffine (U i) := aff i
  choose J fin e ef closedEmb using fun i => exists_isClosedImmersion_affineSpace ((U i).ι ≫ f)
  choose l hl using fun i => show ∃ l, l ≫ (U i).ι = d from
    ⟨_, IsOpenImmersion.lift_fac _ _ (by rw [Scheme.Opens.range_ι]; exact land i)⟩
  obtain ⟨B, m, p, hp, hB⟩ := box (fun ij : Σ i, J i =>
    l ij.1 ≫ e ij.1 ≫ mark S ij.2 ≫ prod.snd)
  have := (hB X).isProper
  have := (hB S).isProper
  let h := prod.lift d m
  have : QuasiCompact (h ≫ prod.fst) := by rw [prod.lift_fst]; infer_instance
  have := QuasiCompact.of_comp h prod.fst
  let z := h.imageι ≫ prod.fst
  have hz : h.toImage ≫ z = d := by rw [Scheme.Hom.toImage_imageι_assoc, prod.lift_fst]
  have bz : BoxProjective z := (.comp (.closed _) (hB X))
  refine ⟨_, z, h.toImage, hz, inferInstance, inferInstance, bz, ?_⟩
  have := bz.isProper
  let k := prod.lift (z ≫ f) (h.imageι ≫ prod.snd)
  have kf : k ≫ prod.fst = z ≫ f := prod.lift_fst ..
  have ks : k ≫ prod.snd = h.imageι ≫ prod.snd := prod.lift_snd ..
  have : IsProper (k ≫ prod.fst) := by rw [kf]; infer_instance
  suffices Mono k by
    have : IsClosedImmersion k := (IsClosedImmersion.iff_isProper_and_mono k).mpr
      ⟨IsProper.of_comp k prod.fst, this⟩
    rw [← kf]
    exact (.comp (.closed _) (hB S))
  constructor
  intro T a b eq
  rw [← cancel_mono h.imageι]
  refine prod.hom_ext ?_ ?_
  swap
  · rw [Category.assoc, Category.assoc, ← ks, ← Category.assoc, eq, Category.assoc]
  rw [Category.assoc, Category.assoc]
  change a ≫ z = b ≫ z
  refine Scheme.hom_ext_of_forall _ _ fun t => ?_
  obtain ⟨i, hi⟩ := cov ((a ≫ z) t)
  refine ⟨(a ≫ z) ⁻¹ᵁ U i, hi, ?_⟩
  let marks (j : J i) : h.image ⟶ ProjectiveLine S :=
    k ≫ prod.map (𝟙 _) (p ⟨i, j⟩)
  have mb (j : J i) : marks j ≫ π S = z ≫ f := by
    rw [π, Category.assoc, prod.map_fst, Category.comp_id, kf]
  rw [← Category.assoc _ a z, ← Category.assoc _ b]
  refine chart_ext f (U i).ι (e i) (ef i) h.toImage z (l i)
    (hz.trans (hl i).symm) marks mb ?_ _ _ ?_ ?_ ((a ≫ z) ∣_ U i) ?_
  · intro j
    refine ProjectiveLine.hom_ext ?_ ?_
    · rw [Category.assoc, mb, ← Category.assoc, hz, Category.assoc, Category.assoc,
        mark, mk_π, ef, ← Category.assoc, hl]
    · rw [Category.assoc, Category.assoc, prod.map_snd, ← Category.assoc k, ks,
        Category.assoc, Scheme.Hom.toImage_imageι_assoc, prod.lift_snd_assoc,
        Category.assoc, Category.assoc]
      exact hp ⟨i, j⟩
  · rw [← kf, Category.assoc, ← Category.assoc a k, eq, Category.assoc, Category.assoc]
  · intro j
    dsimp only [marks]
    rw [Category.assoc, ← Category.assoc a k, eq, Category.assoc, Category.assoc]
  · rw [morphismRestrict_ι, Category.assoc]

/--
A Chow lemma. Over an affine base, an irreducible proper scheme has a projective
modification, projective in the special way here, both absolutely (over the base)
and relatively. The isomorphism is over a dense open and the resulting open in Y
is schematically dense as well.
-/
theorem chow (f : X ⟶ S) [IsProper f] [IsAffine S] [IrreducibleSpace X] :
    ∃ (Y : Scheme.{0}) (z : Y ⟶ X) (V : X.Opens) (g : (V : Scheme) ⟶ Y),
      IsAffineOpen V ∧ Dense (V : Set X) ∧ IsPullback g (𝟙 _) z V.ι ∧
      QuasiCompact g ∧ IsSchemeTheoreticallyDominant g ∧
      Surjective z ∧ BoxProjective z ∧ BoxProjective (z ≫ f) := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated f
  choose W aff mem _ using fun x : X =>
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (W x : Set X)) (fun x => (W x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem x⟩)
  let U (i : s) := W i
  have cov (x : X) : ∃ i, x ∈ U i := by
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩
  have h : genericPoint X ∈ ((⨅ i, U i : X.Opens) : Set X) := by
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr fun i =>
      (genericPoint_specializes i.val).mem_open (U i).isOpen (mem _)
  obtain ⟨V, hV, hv, hVU⟩ := exists_isAffineOpen_mem_and_subset h
  have : IsAffine V := hV
  obtain ⟨Y, z, g, hg, qc, sch, bz, bz'⟩ := build f U (fun i => aff _) cov V.ι (fun i => by
    rw [V.range_ι]
    exact hVU.trans (show (⨅ i, U i) ≤ U i from iInf_le _ i))
  have := bz.isProper
  have dense := V.isOpen.dense ⟨_, hv⟩
  have : IsDominant (g ≫ z) := by
    rw [hg, isDominant_iff, DenseRange, V.range_ι]
    exact dense
  have := IsDominant.of_comp g z
  refine ⟨Y, z, V, g, hV, dense, ?_, qc, sch, ?_, bz, bz'⟩
  · refine IsSchemeTheoreticallyDominant.isPullback_of_lift_closed _ _ _ _ (by simpa) ?_
    refine @IsClosedImmersion.of_comp _ _ _ _ (pullback.snd _ _) ?_ inferInstance
    rw [pullback.lift_snd]
    infer_instance
  · exact surjective_of_isDominant_of_isClosed_range z z.isClosedMap.isClosed_range

end BoxProjective

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_SFT
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Cart
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Yoneda
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Working via points

Yoneda for affine tests (`Scheme.Hom.ofPt`) and accompanying API, including
pullbacks and detection of mono/iso, and relative versions (`SFT.Hom.ofPt`).
-/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe v u
variable {X Y Z S P : Scheme.{u}}
variable {R T : Type u} [CommRing R] [CommRing T]

namespace Scheme

lemma pt.ext_local {x y : X.pt R}
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (f : R →+* A), x.map f = y.map f) :
    x = y := by
  apply pt.ext
  apply Hom.ext_local_pt
  intro A _ _ z
  obtain ⟨f, rfl⟩ := Sp.ptEquiv.symm.surjective z
  exact h f

end Scheme

end AlgebraicGeometry

open AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_ProjectiveLine_Gm
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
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

namespace Gm

instance instIsAffineX : IsAffine (Gm R).X :=
  inferInstanceAs (IsAffine (Sp (LaurentPolynomial R)))

instance instSmoothπ : Smooth (Gm R).π := smooth_sp R

instance instIsOpenImmersionHomToA1 : IsOpenImmersion (toA1 R).hom :=
  inferInstanceAs (IsOpenImmersion (openEmbedding R))

lemma hom_ext {f g : Y ⟶ (Gm R).X}
    (h₁ : f ≫ (Gm R).π = g ≫ (Gm R).π)
    (h₂ : f.unitMap (coord R) = g.unitMap (coord R)) :
    f = g := by
  rw [← cancel_mono (toA1 R).hom]
  apply A1.hom_ext
  · simp [h₁]
  · rw [Scheme.Hom.comp_appTop_apply, Scheme.Hom.comp_appTop_apply, toA1_coord]
    exact congrArg Units.val h₂

end Gm

/-! ### Global units on affine schemes -/

namespace Scheme.pt

lemma evalUnit_def (x : Y.pt A) (u : (Γ(Y, ⊤))ˣ) :
    x.evalUnit u = Sp.globalUnit.symm (x.hom.unitMap u) := rfl

lemma globalUnit_evalUnit (x : Y.pt A) (u : (Γ(Y, ⊤))ˣ) :
    Sp.globalUnit (x.evalUnit u) = x.hom.unitMap u := by
  rw [evalUnit_def, MulEquiv.apply_symm_apply]

end Scheme.pt

/-! ### Points -/

variable {s t : (Sp R).pt A}

namespace Gm

lemma pt_ext {x y : (Gm R).X.pt A}
    (h₁ : (Gm R).π.pt x = (Gm R).π.pt y)
    (h₂ : x.evalUnit (coord R) = y.evalUnit (coord R)) : x = y := by
  apply Scheme.pt.ext
  apply hom_ext (congrArg Scheme.pt.hom h₁)
  rw [← Scheme.pt.globalUnit_evalUnit, ← Scheme.pt.globalUnit_evalUnit, h₂]

/-- Relative points of `Gm` via coordinates. -/
def ptEquiv (s : (Sp R).pt A) : (Gm R).pt s ≃ Aˣ where
  toFun x := x.val.evalUnit (coord R)
  invFun a := ⟨⟨lift s.hom (Sp.globalUnit a)⟩, Scheme.pt.ext (lift_π _ _)⟩
  right_inv a := by
    change Sp.globalUnit.symm ((lift _ _).unitMap (coord R)) = a
    simp
  left_inv x := by
    apply Subtype.ext
    refine pt_ext (Eq.trans (Scheme.pt.ext (lift_π _ _)) x.property.symm) ?_
    change Sp.globalUnit.symm ((lift _ _).unitMap (coord R)) = _
    simp

@[simp] lemma ptEquiv_cast (x : (Gm R).pt s) (e : s = t) :
    ptEquiv t (x.cast e) = ptEquiv s x := rfl

@[simp] lemma ptEquiv_map (x : (Gm R).pt s) (f : A →+* B) :
    ptEquiv (s.map f) (x.map f) = Units.map f.toMonoidHom (ptEquiv s x) :=
  x.val.evalUnit_map _ _

end Gm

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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_FG
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul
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

lemma FGAt.mul (h : FGAt x I) (h' : FGAt x J) : FGAt x (fun y ↦ I y * J y) := by
  obtain ⟨W,hx,K,L,hK,h,hL,h'⟩ := h.exists₂ h'
  refine ⟨W,hx,K * L,hK.mul hL, fun y hy ↦ ?_⟩
  rw [Ideal.map_mul, h y hy, h' y hy]

lemma FGAt.pow (h : FGAt x I) (n : ℕ) : FGAt x (fun y ↦ I y ^ n) := by
  induction n with
  | zero => simpa using fgAt_top x
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

end FGAt

section FG

variable {I J : X.IdealSheafData}

lemma FG.fg_stalk (h : I.FG) (x : X) : (I.stalk x).FG :=
  (h.fgAt x).fg

end FG

open scoped nonZeroDivisors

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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

namespace IsBlowup

lemma unique (h : I.IsBlowup p) {f : Z ⟶ X} (hf : (I.comap f).IsCartier)
    {g g' : Z ⟶ Y} (hg : g ≫ p = f) (hg' : g' ≫ p = f) : g = g' :=
  (h.universal f hf).unique hg hg'

lemma baseChange (h : I.IsBlowup p) {g : Z ⟶ X} {i : W ⟶ Y} {q : W ⟶ Z}
    (sq : IsPullback i q p g) (he : ((I.comap g).comap q).IsCartier) :
    (I.comap g).IsBlowup q where
  isCartier := he
  universal f hf := by
    rw [← comap_comp] at hf
    refine ⟨sq.lift (h.lift _ hf) f (h.lift_fac ..), sq.lift_snd .., fun a ha ↦ ?_⟩
    change a ≫ q = f at ha
    refine sq.hom_ext ?_ (ha.trans (sq.lift_snd ..).symm)
    rw [sq.lift_fst]
    exact h.unique hf (by rw [Category.assoc, sq.w, ← Category.assoc, ha]) (h.lift_fac ..)

lemma baseChangeFlat (h : I.IsBlowup p) {g : Z ⟶ X} {i : W ⟶ Y} {q : W ⟶ Z}
    (sq : IsPullback i q p g) [Flat g] : (I.comap g).IsBlowup q := by
  have : Flat i := MorphismProperty.of_isPullback sq.flip inferInstance
  apply h.baseChange sq
  rw [← comap_comp, ← sq.w, comap_comp]
  exact h.isCartier.comap i

end IsBlowup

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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Sp
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Construction
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RingBasic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

end RingHom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Basic
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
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

lemma Chart.comp (hf : f.Chart x z) (hg : g.Chart (f x) t) :
    (f ≫ g).Chart x (Sum.elim (f.mapOs x ∘ t) z) :=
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

set_option backward.isDefEq.respectTransparency.types false in
lemma EtaleAt.eventually (h : f.EtaleAt x) : ∀ᶠ y in 𝓝 x, f.EtaleAt y := by
  obtain ⟨U, hx, hU⟩ := h.smoothAt.nhds
  have atU := ((U.ι.etaleAt ⟨x, hx⟩).comp h).formal.formallyUnramified
  obtain ⟨V, hV, op, hxV⟩ := mem_nhds_iff.mp (eventually_formallyUnramified_mapOs atU)
  apply mem_of_superset ((U.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds ⟨⟨x, hx⟩, hxV, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact EtaleAt.of_open (etaleAt_iff.mpr ⟨Hom.smoothAt _ y, hV hy⟩)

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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Lift
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

variable {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {i : X' ⟶ X}
  {j : S' ⟶ S} {x' : X'}

omit [IsLocalRing A] in
lemma pt_sq (sq : IsPullback i f' f j) (a : X'.pt A) :
    f.pt (i.pt a) = j.pt (f'.pt a) := by
  rw [← pt_comp, ← pt_comp, sq.w]

omit [IsLocalRing A] in
lemma pt_sq_exists (sq : IsPullback i f' f j) {a : X.pt A} {r : S'.pt A}
    (he : f.pt a = j.pt r) : ∃ b, i.pt b = a ∧ f'.pt b = r :=
  ⟨⟨sq.lift a.hom r.hom (congrArg Scheme.pt.hom he)⟩,
    Scheme.pt.ext (sq.lift_fst ..), Scheme.pt.ext (sq.lift_snd ..)⟩

omit [IsLocalRing A] in
lemma pt_sq_ext (sq : IsPullback i f' f j) {a b : X'.pt A}
    (he : i.pt a = i.pt b) (he' : f'.pt a = f'.pt b) : a = b :=
  Scheme.pt.ext (sq.hom_ext (congrArg Scheme.pt.hom he) (congrArg Scheme.pt.hom he'))

lemma extend_raw (w : ι → X.Os x) :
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Affine
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul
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

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_AffineSpace
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Line
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Projection
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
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

lemma Incidence.lineMap_isomorphic (h : Incidence f s)
    {L M : T.Line} {e : T.Raw} (he : L.Reg e)
    (hr : ∀ x, e x ∈ (T.Os x)⁰)
    (hs : ∀ i, (L * M).Reg (s i))
    (heq : ∀ x, Ideal.span (Set.range fun i ↦ s i x) = Ideal.span {e x}) :
    (f.lineMap (O1 ι)).Isomorphic M := by
  obtain ⟨t,ht,et⟩ := generates_of_span he hr hs heq
  exact ((h.of_scale hr et).hasCoords ht.exists_isUnit).lineMap_isomorphic ht.reg

end PSpace

namespace Scheme.IdealSheafData

lemma stalk_comap_span {I : T.IdealSheafData} {s : ι → T.Raw}
    (h : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (p : T' ⟶ T) (y : T') :
    (I.comap p).stalk y = Ideal.span (Set.range fun i ↦ p.rawMap (s i) y) := by
  rw [stalk_comap, h, Ideal.map_span, ← Set.range_comp]
  rfl

namespace IsBlowup

variable {p : T' ⟶ T} {I : T.IdealSheafData} {s : ι → T.Raw}

lemma exists_incidence (h : I.IsBlowup p) {L : T.Line}
    (hs : ∀ i, L.Reg (s i)) (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) :
    ∃! g, PSpace.Incidence g (fun i ↦ p.rawMap (s i)) :=
  PSpace.exists_incidence h.isCartier (fun i ↦ (hs i).pull p) (stalk_comap_span he p)

open AffineSpace

end IsBlowup

end Scheme.IdealSheafData

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Colon
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Proper
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsProjective.comp _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.instIsProjectiveFstScheme _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsProjectiveOfIsIsoScheme _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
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

namespace Scheme.IdealSheafData.IsBlowup

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {I : X.IdealSheafData}
  {L : X.Line} {s : ι → X.Raw} {g : Y ⟶ PSpace ι}

lemma iso_image (h : I.IsBlowup p)
    (hs : ∀ i, L.Reg (s i))
    (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (hg : PSpace.Incidence g (fun i ↦ p.rawMap (s i)))
    (j : T ⟶ X ⨯ PSpace ι) [Mono j] (q : Y ⟶ T)
    (hq : q.ker = ⊥) (e : q ≫ j = prod.lift p g) :
    IsIso q := by
  let r := j ≫ prod.fst
  let t := j ≫ prod.snd
  have er : q ≫ r = p := by unfold r; rw [← Category.assoc, e, prod.lift_fst]
  have et : q ≫ t = g := by unfold t; rw [← Category.assoc, e, prod.lift_snd]
  have hi : PSpace.Incidence t (fun i ↦ r.rawMap (s i)) := by
    refine .of_ker q hq (fun i ↦ (hs i).pull r) ?_
    simp only [et, ← RingHom.comp_apply, ← Hom.comp_rawMap, er]
    exact hg
  have hc := hi.isCartier (fun i ↦ (hs i).pull r) (stalk_comap_span he r)
    q hq (by rw [← comap_comp, er]; exact h.isCartier)

  obtain ⟨a,ea,-⟩ := h.universal r hc
  change a ≫ p = r at ea
  have ag := hg.comp a
  simp only [← RingHom.comp_apply, ← Hom.comp_rawMap, ea] at ag
  have ea' : a ≫ g = t :=
    ag.unique hi (fun x ↦ (stalk_comap_span he r x) ▸ hc.principal x)
  refine ⟨a, h.unique h.isCartier (by rw [Category.assoc, ea]; exact er)
    (Category.id_comp _), ?_⟩
  rw [← cancel_mono j, Category.assoc, e, Category.id_comp]
  exact prod.hom_ext (by rw [Category.assoc, prod.lift_fst]; exact ea)
    (by rw [Category.assoc, prod.lift_snd]; exact ea')

theorem isClosedImmersion_incidence (h : I.IsBlowup p)
    (hs : ∀ i, L.Reg (s i))
    (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (hg : PSpace.Incidence g (fun i ↦ p.rawMap (s i))) :
    IsClosedImmersion (prod.lift p g) := by
  have := iso_image h hs he hg (prod.lift p g).imageι _ (ker_toImage _) (Hom.toImage_imageι _)
  rw [← (prod.lift p g).toImage_imageι]
  infer_instance

lemma isProjective_of_span [Finite ι] (h : I.IsBlowup p)
    (hs : ∀ i, L.Reg (s i))
    (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) :
    IsProjective p := by
  obtain ⟨g,hg,-⟩ := h.exists_incidence hs he
  exact ⟨ι,‹_›,g,h.isClosedImmersion_incidence hs he hg⟩

lemma _root_.AlgebraicGeometry.Scheme.IdealSheafData.FG.exists_span_raw
    [IsAffine X] (hf : I.FG) :
    ∃ (n : ℕ) (s : Fin n → X.Raw), (∀ i, (1 : X.Line).Reg (s i)) ∧
      (∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) := by
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  obtain ⟨n,z,e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (hf U)
  change Ideal.span (Set.range z) = I.ideal U at e
  refine ⟨n,fun i ↦ X.rawOf ⊤ (z i),
    fun i x ↦ (X.regOn_rawOf ⊤ (z i) x trivial).line, fun x ↦ ?_⟩
  rw [← map_germOs_ideal I U x trivial, ← e, Ideal.map_span, ← Set.range_comp]
  simp only [X.rawOf_apply _ (show x ∈ (⊤ : X.Opens) from trivial)]
  rfl

lemma isProjective_of_isAffine [IsAffine X] (h : I.IsBlowup p) (hf : I.FG) :
    IsProjective p := by
  obtain ⟨_,_,hs,e⟩ := hf.exists_span_raw
  exact h.isProjective_of_span hs e

theorem proper (h : I.IsBlowup p) (hf : I.FG) : IsProper p := by
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) X.affineCover).mpr
    (fun i ↦ ?_)
  have := (h.baseChangeFlat (.of_hasPullback p (X.affineCover.f i))).isProjective_of_isAffine
    (hf.comap _)
  exact IsProjective.isProper (pullback.snd p (X.affineCover.f i))

end Scheme.IdealSheafData.IsBlowup

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Ample
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsQuasiProjective.comp _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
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

/-- Very ample (strong sense, immersion into finite trivial projective space). -/
def IsVeryAmple (L : X.Line) (f : X ⟶ S) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ PSpace ι),
    IsImmersion (prod.lift f g) ∧ (g.lineMap (PSpace.O1 ι)).Isomorphic L

def GloballyGenerated (L : X.Line) : Prop :=
  ∀ x : X, ∃ s : X.Raw, L.Reg s ∧ IsUnit (s x)

variable {L M : X.Line} {ι : Type}

theorem Reg.isAffineHom {s : X.Raw} (h : L.Reg s) :
    IsAffineHom (X.unitOpen s).ι := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨W, hw, hu⟩ := hu.exists_regOn
  obtain ⟨V, ha, hv, hw⟩ := exists_isAffineOpen_mem_and_subset (X := X) hw
  refine ⟨V, hv, ha, ?_⟩
  have hr := (hu.mono hw).frame_iff'.mp (h.regOn _)
  have he := hr.unitOpen_eq
  rw [Scheme.unitOpen_mul, Scheme.unitOpen_coe_unit, top_inf_eq] at he
  rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (X.unitOpen s).ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm, he]
  exact ha.basicOpen _

theorem Reg.isAffineOpen_inf {s : X.Raw} (h : L.Reg s) {U : X.Opens}
    (ha : IsAffineOpen U) : IsAffineOpen (U ⊓ X.unitOpen s) := by
  have := h.isAffineHom
  have := ha.preimage (X.unitOpen s).ι
  rwa [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (X.unitOpen s).ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm] at this

theorem IsAmple.of_isomorphic (h : L.IsAmple) (e : L.Isomorphic M) : M.IsAmple where
  compactSpace := h.compactSpace
  exists_affine x := by
    obtain ⟨n, hn, s, hs, hx, ha⟩ := h.exists_affine x
    obtain ⟨u, hu⟩ := isomorphic_iff.mp (e.pow n)
    refine ⟨n, hn, ?_⟩
    rw [← hu]
    exact ⟨u.val * s, reg_principalLine_mul.mpr hs,
      (Pi.isUnit_iff.mp u.isUnit x).mul hx, by simpa⟩

theorem GloballyGenerated.pull (h : L.GloballyGenerated) (f : Y ⟶ X) :
    (f.lineMap L).GloballyGenerated :=
  fun y =>
    let ⟨_, hs, hu⟩ := h (f y)
    ⟨_, hs.pull f, hu.map (f.mapOs y)⟩

theorem IsAmple.pull_affine (h : L.IsAmple) (f : Y ⟶ X) [IsAffineHom f] :
    (f.lineMap L).IsAmple where
  compactSpace :=
    have := h.compactSpace
    QuasiCompact.compactSpace_of_compactSpace f
  exists_affine y := by
    obtain ⟨n, hn, s, hs, hu, ha⟩ := h.exists_affine (f y)
    refine ⟨n, hn, f.rawMap s, ?_, hu.map (f.mapOs y), ?_⟩
    · rw [← map_pow]
      exact hs.pull f
    · rw [← hs.preimage_unitOpen]
      exact ha.preimage f

theorem IsAmple.pow (h : L.IsAmple) {m : ℕ} (hm : 0 < m) :
    (L ^ m).IsAmple where
  compactSpace := h.compactSpace
  exists_affine x := by
    obtain ⟨n, hn, s, hs, hu, ha⟩ := h.exists_affine x
    refine ⟨n, hn, s ^ m, ?_, hu.pow _, ?_⟩
    · rw [pow_right_comm]
      exact hs.pow m
    · rwa [X.unitOpen_pow s hm.ne']

theorem isAmple_pow_iff {m : ℕ} (hm : 0 < m) :
    (L ^ m).IsAmple ↔ L.IsAmple := by
  refine ⟨fun h => ⟨h.compactSpace, fun x => ?_⟩, fun h => h.pow hm⟩
  obtain ⟨n, hn, s, hs, hu, ha⟩ := h.exists_affine x
  exact ⟨m*n, Nat.mul_pos hm hn, s, by rwa [pow_mul], hu, ha⟩

theorem exists_generates_of_forall [CompactSpace X] (P : X.Raw → Prop)
    (h : ∀ x : X, ∃ s : X.Raw, L.Reg s ∧ IsUnit (s x) ∧ P s) :
    ∃ (σ : Type) (_ : Finite σ) (s : σ → X.Raw),
      L.Generates s ∧ ∀ i, P (s i) := by
  choose s hs hu hp using h
  obtain ⟨t, ht⟩ := finite_cover (fun x => X.unitOpen (s x))
    (fun x => (hs x).mem_unitOpen.mpr (hu x))
  refine ⟨t, inferInstance, fun i => s i, ⟨fun i => hs i, fun x => ?_⟩, fun i => hp i⟩
  obtain ⟨i, hi⟩ := ht x
  exact ⟨i, Scheme.isUnit_of_mem_unitOpen hi⟩

theorem exists_generates_pow_of_forall [CompactSpace X] (P : X.Opens → Prop)
    (h : ∀ x : X, ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw,
      (L ^ n).Reg s ∧ IsUnit (s x) ∧ P (X.unitOpen s)) :
    ∃ n : ℕ, 0 < n ∧ ∃ (σ : Type) (_ : Finite σ) (s : σ → X.Raw),
      (L ^ n).Generates s ∧ ∀ i, P (X.unitOpen (s i)) := by
  choose d hd s hs hu hp using h
  obtain ⟨t, ht⟩ := finite_cover (fun x => X.unitOpen (s x))
    (fun x => (hs x).mem_unitOpen.mpr (hu x))
  let n := ∏ i ∈ t, d i
  have hn : 0 < n := Finset.prod_pos fun i _ => hd i
  refine ⟨n, hn, exists_generates_of_forall (fun s => P (X.unitOpen s)) fun x => ?_⟩
  obtain ⟨i, hi⟩ := ht x
  obtain ⟨k, hk⟩ : d i ∣ n := Finset.dvd_prod_of_mem d i.property
  have : k ≠ 0 := fun e => hn.ne' (by rw [hk, e, mul_zero])
  exact ⟨s i ^ k, by rw [hk, pow_mul]; exact (hs i).pow k,
    (Scheme.isUnit_of_mem_unitOpen hi).pow k,
    by rw [X.unitOpen_pow _ this]; exact hp i⟩

theorem IsAmple.exists_generates (h : L.IsAmple) :
    ∃ n : ℕ, 0 < n ∧ ∃ (σ : Type) (_ : Finite σ) (s : σ → X.Raw),
      (L ^ n).Generates s ∧ ∀ i, IsAffineOpen (X.unitOpen (s i)) :=
  have := h.compactSpace
  exists_generates_pow_of_forall IsAffineOpen h.exists_affine

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.PSpace

variable (ι : Type) [Finite ι]

instance compactSpace_absolute : CompactSpace (PSpace ι) :=
  QuasiCompact.compactSpace_of_compactSpace (terminal.from _)

instance isSeparated_absolute : (PSpace ι).IsSeparated := ⟨inferInstance⟩

theorem isAmple_O1 : (O1 ι).IsAmple where
  compactSpace := inferInstance
  exists_affine x := by
    obtain ⟨i, hi⟩ := (generates_X ι).exists_isUnit x
    exact ⟨1, Nat.one_pos, X i, by rw [pow_one]; exact reg_X i, hi,
      by rw [unitOpen_X]; exact isAffineOpen_chart i⟩

end AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L : X.Line} {ι : Type}

theorem Generates.isAffineHom_iff {s : ι → X.Raw} (h : L.Generates s) :
    IsAffineHom h.hom ↔ ∀ i, IsAffineOpen (X.unitOpen (s i)) := by
  simp_rw [← h.preimage_chart]
  constructor
  · exact fun _ i => (PSpace.isAffineOpen_chart i).preimage _
  · exact fun ha => isAffineHom_of_forall_exists_isAffineOpen _ fun x =>
      let ⟨i, hi⟩ := PSpace.exists_mem_chart x
      ⟨_, hi, PSpace.isAffineOpen_chart i, ha i⟩

theorem isAmple_iff_affine :
    L.IsAmple ↔ ∃ n : ℕ, 0 < n ∧ ∃ (σ : Type) (_ : Finite σ) (g : X ⟶ PSpace σ),
      IsAffineHom g ∧ (g.lineMap (PSpace.O1 σ)).Isomorphic (L ^ n) := by
  constructor
  · intro h
    obtain ⟨n, hn, σ, _, _, h, ha⟩ := h.exists_generates
    exact ⟨n, hn, σ, ‹_›, h.hom, h.isAffineHom_iff.mpr ha, h.hom_lineMap⟩
  · rintro ⟨_, hn, σ, _, g, _, e⟩
    exact (isAmple_pow_iff hn).mp (((PSpace.isAmple_O1 σ).pull_affine g).of_isomorphic e)

theorem IsAmple.isSeparated (h : L.IsAmple) : X.IsSeparated := by
  obtain ⟨_, _, _, _, g, _, _⟩ := isAmple_iff_affine.mp h
  constructor
  rw [← terminal.comp_from g]
  infer_instance

variable {f : X ⟶ S}

theorem IsVeryAmple.exists_closed [IsProper f] (h : L.IsVeryAmple f) :
    ∃ (σ : Type) (_ : Finite σ) (g : X ⟶ PSpace σ),
      IsClosedImmersion (prod.lift f g) ∧ (g.lineMap (PSpace.O1 σ)).Isomorphic L := by
  obtain ⟨_, hσ, g, _, e⟩ := h
  have : IsProper (prod.lift f g) :=
    (IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance)
  exact ⟨_, hσ, g, ⟨⟨(prod.lift f g).isEmbedding,
    (prod.lift f g).isClosedMap.isClosed_range⟩⟩, e⟩

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry

theorem IsQuasiProjective.exists_isVeryAmple (f : X ⟶ S) [h : IsQuasiProjective f] :
    ∃ L : X.Line, L.IsVeryAmple f :=
  let ⟨_, hσ, _, hi⟩ := h.embedding
  ⟨_, _, hσ, _, hi, .refl _⟩

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_RelAmple
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.PSpace.segre_preimage_chart _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # On the blowup, minus exceptional is relatively ample -/

section
noncomputable section

open CategoryTheory Limits OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {I : X.IdealSheafData}
  {M : Y.Line} {e : Y.Raw}

lemma isVeryAmple [IsAffine X] (h : I.IsBlowup p) (hf : I.FG)
    (hm : M.Reg e) (he : ∀ y, (I.comap p).stalk y = Ideal.span {e y}) :
    M⁻¹.IsVeryAmple p := by
  obtain ⟨n,s,hs,hI⟩ := hf.exists_span_raw
  obtain ⟨g,hg,-⟩ := h.exists_incidence hs hI
  have := h.isClosedImmersion_incidence hs hI hg
  exact ⟨Fin n,inferInstance,g,inferInstance,hg.lineMap_isomorphic hm
    (fun y ↦ (h.isCartier.principal y).of_le_span (he y).le)
    (fun i ↦ by simpa using (hs i).pull p)
    (fun y ↦ (stalk_comap_span hI p y).symm.trans (he y))⟩

lemma isAmple [IsAffine X] (h : I.IsBlowup p) (hf : I.FG)
    (hm : M.Reg e) (he : ∀ y, (I.comap p).stalk y = Ideal.span {e y}) :
    M⁻¹.IsAmple := by
  have := h.proper hf
  obtain ⟨ι,_,g,hg,hl⟩ := (h.isVeryAmple hf hm he).exists_closed
  have : IsAffineHom (prod.snd : X ⨯ PSpace ι ⟶ _) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasBinaryProduct' _ _) inferInstance
  have : IsAffineHom g := by rw [← prod.lift_snd p g]; infer_instance
  exact ((PSpace.isAmple_O1 ι).pull_affine g).of_isomorphic hl

lemma isAmple_baseChange (h : I.IsBlowup p) (hf : I.FG)
    (hm : M.Reg e) (he : ∀ y, (I.comap p).stalk y = Ideal.span {e y})
    {A B : Scheme.{0}} [IsAffine A] {p' : B ⟶ A}
    {g : A ⟶ X} {i : B ⟶ Y} (sq : IsPullback i p' p g) [Flat g] :
    (i.lineMap M⁻¹).IsAmple := by
  rw [map_inv]
  refine (h.baseChangeFlat sq).isAmple (hf.comap _) (hm.pull i) (fun b ↦ ?_)
  rw [← comap_comp, ← sq.w, comap_comp, stalk_comap, he,
    Ideal.map_span, Set.image_singleton]
  rfl

lemma isAmple_restrict (h : I.IsBlowup p) (hf : I.FG)
    (hm : M.Reg e) (he : ∀ y, (I.comap p).stalk y = Ideal.span {e y})
    {U : X.Opens} (hu : IsAffineOpen U) :
    ((p ⁻¹ᵁ U).ι.lineMap M⁻¹).IsAmple := by
  have : IsAffine U.toScheme := hu
  exact h.isAmple_baseChange hf hm he (isPullback_morphismRestrict p U).flip

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Power
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Support yields power inclusions -/

section
noncomputable section

open Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData

section

variable {X : Scheme} {I J : X.IdealSheafData}

lemma FG.exists_pow_le_on (hf : I.FG) (h : J.support ≤ I.support)
    {s : Set X} (hc : IsCompact s) :
    ∃ n : ℕ, ∀ x ∈ s, (I.stalk x)^n ≤ J.stalk x := by
  refine compact_directed hc _ (Monotone.directed_le ?_) ?_
  · intro m n hmn y hy
    exact (Ideal.pow_le_pow_right hmn).trans hy
  · intro x _
    rw [le_support_iff_le_vanishingIdeal, vanishingIdeal_support] at h
    have hx := stalk_mono h x
    rw [stalk_radical] at hx
    obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hx (hf.fg_stalk x)
    exact ⟨n, ((hf.fgAt x).pow n).eventually_le (J.qcAt_stalk x) hn⟩

lemma FG.exists_pow_le [CompactSpace X] (hf : I.FG) (h : J.support ≤ I.support) :
    ∃ n : ℕ, I^n ≤ J := by
  simpa [le_iff_stalk] using hf.exists_pow_le_on h isCompact_univ

end

open OAI.NumberTheory.Transcendence LineBundle

variable {X : Scheme.{0}} {I : X.IdealSheafData} {L M : X.Line} {s t : X.Raw}

lemma exists_pow_mem_line [CompactSpace X] (hs : L.Reg s)
    (hv : ∀ x ∈ I.support, ¬ IsUnit (s x)) :
    ∃ n : ℕ, ∀ x, s x ^ n ∈ I.stalk x := by
  obtain ⟨J,e⟩ := exists_ideal_line hs
  have h : I.support ≤ J.support := fun x hx ↦ by
    rw [mem_support_iff_stalk_ne_top, e, Ne, Ideal.span_singleton_eq_top]
    exact hv x hx
  obtain ⟨n,hn⟩ := (fg_line hs e).exists_pow_le h
  rw [le_iff_stalk] at hn
  simp only [stalk_pow, e, Ideal.span_singleton_pow] at hn
  exact ⟨n, fun x ↦ hn x (Ideal.subset_span (Set.mem_singleton _))⟩

open scoped nonZeroDivisors

/-- A unit locus remains such after subtracting a divisor avoiding it,
at least if one first passes to a high multiple. -/
lemma eventually_exists_subtract [CompactSpace X] (hs : L.Reg s)
    (ht : M.Reg t) (hr : ∀ x, t x ∈ (X.Os x)⁰)
    (hv : ∀ x, IsUnit (s x) → IsUnit (t x)) :
    ∀ᶠ n : ℕ in atTop, ∃ u : X.Raw, (M⁻¹ * L ^ n).Reg u ∧
      t * u = s ^ n ∧ ∀ x, IsUnit (u x) ↔ IsUnit (s x) := by
  obtain ⟨J,e⟩ := exists_ideal_line ht
  obtain ⟨m,hm⟩ := exists_pow_mem_line (I := J) hs (fun x hx ↦ by
    rw [mem_support_iff_stalk_ne_top, e, Ne, Ideal.span_singleton_eq_top] at hx
    exact mt (hv x) hx)

  simp only [e, Ideal.mem_span_singleton] at hm
  choose v ev using hm
  have eq : t * v = s ^ m := funext fun x ↦ (ev x).symm
  filter_upwards [eventually_gt_atTop m] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn.le
  have eu : t * (v * s ^ k) = s ^ (m+k) := by rw [← mul_assoc, eq, pow_add]
  refine ⟨_,ht.div hr ?_,eu,fun x ↦ ⟨fun h ↦ ?_,fun h ↦ ?_⟩⟩
  · rw [eu,mul_inv_cancel_left]
    exact hs.pow _
  · have : IsUnit (s x ^ k) := isUnit_of_mul_isUnit_right h
    obtain _|k := k
    · omega
    rw [pow_succ] at this
    exact isUnit_of_mul_isUnit_right this
  · apply isUnit_of_mul_isUnit_right (x := t x)
    rw [← Pi.mul_apply, eu, Pi.pow_apply]
    exact h.pow _

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Extension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Twist
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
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

theorem RegOn.twist_iff (h : L.RegOn U u) :
    (M.twist L).RegOn U m ↔ M.RegOn U ((u⁻¹).val • m) :=
  ⟨fun hm _ hx => (h hx).twist_iff.mp (hm hx),
   fun hm _ hx => (h hx).twist_iff.mpr (hm hx)⟩

theorem RegAt.tw_iff (h : L.RegAt x u) :
    M.TwRegAt L x m ↔ M.RegAt x ((u⁻¹).val • m) := h.twist_iff

theorem RegOn.tw_iff (h : L.RegOn U u) :
    M.TwRegOn L U m ↔ M.RegOn U ((u⁻¹).val • m) := h.twist_iff

theorem RegAt.smul_twist (hs : L.RegAt x s) (hm : M.RegAt x m) :
    M.TwRegAt L x (s • m) := by
  obtain ⟨_, hu⟩ := L.exists_frame x
  rw [hu.tw_iff, ← mul_smul]
  exact (hu.frame_iff.mp hs).smul hm

theorem RegOn.smul_twist (hs : L.RegOn U s) (hm : M.RegOn U m) :
    M.TwRegOn L U (s • m) :=
  fun _ hx => (hs hx).smul_twist (hm hx)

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

theorem twist_one_regOn :
    (M.twist 1).RegOn U m ↔ M.RegOn U m :=
  ⟨fun h _ hx => twist_one_regAt.mp (h hx), fun h _ hx => twist_one_regAt.mpr (h hx)⟩

@[simp] theorem twRegAt_one : M.TwRegAt 1 x m ↔ M.RegAt x m := twist_one_regAt
@[simp] theorem twRegOn_one : M.TwRegOn 1 U m ↔ M.RegOn U m := twist_one_regOn

theorem twist_twist_regAt :
    ((M.twist K).twist L).RegAt x m ↔ M.TwRegAt (L * K) x m := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  obtain ⟨v, hv⟩ := K.exists_frame x
  have h : (L * K).RegAt x ↑(u * v) := hu.mul hv
  rw [hu.twist_iff, hv.twist_iff, h.tw_iff, mul_inv_rev, Units.val_mul, mul_smul]

theorem twist_twist_regOn :
    ((M.twist K).twist L).RegOn U m ↔ M.TwRegOn (L * K) U m :=
  ⟨fun h _ hx => twist_twist_regAt.mp (h hx), fun h _ hx => twist_twist_regAt.mpr (h hx)⟩

theorem TwRegAt.smul {s : R.Raw} (h : M.TwRegAt K x m) (hs : L.RegAt x s) :
    M.TwRegAt (L * K) x (s • m) :=
  twist_twist_regAt.mp (hs.smul_twist h)

theorem TwRegOn.smul {s : R.Raw} (h : M.TwRegOn K U m) (hs : L.RegOn U s) :
    M.TwRegOn (L * K) U (s • m) :=
  twist_twist_regOn.mp (hs.smul_twist h)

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
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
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

lemma regAt_zero {x : X} : RegAt R ι x 0 :=
  ⟨fun _ ↦ R.regAt_zero x, ∅, by simp⟩

variable {R ι}

lemma RegAt.add {x : X} {s t : ∀ y, ι →₀ R y}
    (hs : RegAt R ι x s) (ht : RegAt R ι x t) :
    RegAt R ι x (s + t) := by
  classical
  obtain ⟨hs₁, I, hI⟩ := hs
  obtain ⟨ht₁, J, hJ⟩ := ht
  refine ⟨fun i ↦ (hs₁ i).add (ht₁ i), I ∪ J, ?_⟩
  filter_upwards [hI, hJ] with y hI' hJ'
    using Finsupp.support_add.trans (Finset.union_subset_union hI' hJ')

lemma regAt_single {x : X} {a : R.Raw} (ha : R.RegAt x a) (i : ι) :
    RegAt R ι x (fun y ↦ Finsupp.single i (a y)) := by
  classical
  refine ⟨fun j ↦ ?_, {i}, Eventually.of_forall fun _ ↦ Finsupp.support_single_subset⟩
  by_cases h : i = j
  · simpa [h]
  · simpa [Finsupp.single_apply, h] using! R.regAt_zero x

lemma RegAt.eventually_support {x : X} {s : ∀ y, ι →₀ R y} (hs : RegAt R ι x s) :
    ∀ᶠ y in 𝓝 x, (s y).support ⊆ (s x).support := by
  obtain ⟨hs, I, hI⟩ := hs
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, s x i = 0 → s y i = 0 :=
    (eventually_all_finset _).mpr fun i _ ↦ eventually_all.mpr fun e ↦
      (hs i).eventuallyEq (R.regAt_zero x) e
  filter_upwards [hI, h] with y hI' h'
  intro i hi
  exact Finsupp.mem_support_iff.mpr (mt (h' i (hI' hi)) (Finsupp.mem_support_iff.mp hi))

variable (R ι)

def germs : ModSh.GermData R (fun y ↦ ι →₀ R y) where
  RegAt := RegAt R ι
  zero := regAt_zero R ι
  add := RegAt.add
  neg := by
    rintro x s ⟨hs, I, hI⟩
    exact ⟨fun i ↦ (hs i).neg, I, by simpa using hI⟩
  smul := by
    rintro x a s ha ⟨hs, I, hI⟩
    exact ⟨fun i ↦ ha.smul (hs i), I, hI.mono fun _ h ↦ Finsupp.support_smul.trans h⟩
  congr := by
    rintro x s t ⟨hs, I, hI⟩ e
    exact ⟨fun i ↦ (hs i).congr (e.mono fun _ e' ↦ DFunLike.congr_fun e' i),
      I, (e.and hI).mono fun _ h ↦ h.1 ▸ h.2⟩
  eventually := by
    rintro x s ⟨hs, I, hI⟩
    have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, R.RegAt y (fun z ↦ s z i) :=
      (eventually_all_finset _).mpr fun i _ ↦ (hs i).eventually
    filter_upwards [eventually_eventually_nhds.mpr hI, h] with y hI' h'
    refine ⟨fun i ↦ ?_, I, hI'⟩
    by_cases hi : i ∈ I
    · exact h' i hi
    exact (R.regAt_zero y).congr (hI'.mono fun z hz ↦
      (Finsupp.notMem_support_iff.mp (mt (@hz i) hi)).symm)
  exists_regAt {x} v := by
    induction v using Finsupp.induction with
    | zero => exact ⟨_, regAt_zero R ι, rfl⟩
    | single_add i a v _ _ ih =>
      obtain ⟨s, hs, rfl⟩ := ih
      obtain ⟨b, hb, rfl⟩ := R.exists_regAt a
      exact ⟨_, (regAt_single hb i).add hs, rfl⟩
  local_eq {x s t} hs ht e := by
    have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ (s x).support, s y i = t y i :=
      (eventually_all_finset _).mpr fun i _ ↦
        (hs.1 i).eventuallyEq (ht.1 i) (DFunLike.congr_fun e i)
    filter_upwards [hs.eventually_support, ht.eventually_support, h] with y hs' ht' h'
    rw [← e] at ht'
    ext i
    by_cases hi : i ∈ (s x).support
    · exact h' i hi
    exact (Finsupp.notMem_support_iff.mp (mt (@hs' i) hi)).trans
      (Finsupp.notMem_support_iff.mp (mt (@ht' i) hi)).symm

end Free

/-- The free sheaf on the index set `ι`, with stalks modeled by `Finsupp`. -/
abbrev free : ModSh R :=
  -- Reducible stalk (so the Finsupp coercion, operations, etc., work smoothly).
  { (Free.germs R ι).modSh with
    stalk := fun x ↦ ι →₀ R x
    instAddCommGroup := fun _ ↦ inferInstance
    instModule := fun _ ↦ inferInstance }

variable {R ι}

lemma free_regAt_iff {x : X} {s : ∀ y, ι →₀ R y} :
    (R.free ι).RegAt x s ↔
      (∀ i, R.RegAt x (fun y ↦ s y i)) ∧
        ∃ I : Finset ι, ∀ᶠ y in 𝓝 x, (s y).support ⊆ I :=
  (Free.germs R ι).regAt_modSh

end RingSh

namespace ModSh

variable {R : RingSh.{0,u} (TopSite X)} (M : ModSh.{0,u,v} R)

/-- Regularity of a morphism on a neighborhood of `x`. -/
def HomRegAt (N : ModSh R) (x : X) (f : ∀ y, M y →ₗ[R y] N y) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ ⦃s⦄, M.RegAt y s → N.RegAt y (fun z ↦ f z (s z))

/-- Generated on `U` with generator index set `ι`. -/
def GenOn (U : Set X) (ι : Type*) : Prop :=
  ∃ g : ∀ y, (ι →₀ R y) →ₗ[R y] M y,
    (R.free ι).HomRegOn M U g ∧
    ∀ y ∈ U, Surjective (g y)

/-- Presented on `U` with generators `ι` and relations `κ`. -/
def PresOn (U : Set X) (ι κ : Type*) : Prop :=
  ∃ (g : ∀ y, (ι →₀ R y) →ₗ[R y] M y)
    (f : ∀ y, (κ →₀ R y) →ₗ[R y] (ι →₀ R y)),
    (R.free ι).HomRegOn M U g ∧
    (R.free κ).HomRegOn (R.free ι) U f ∧
    (∀ y ∈ U, Surjective (g y)) ∧
    (∀ y ∈ U, Function.Exact (f y) (g y))

/-- Free on `U` with basis indexed by `ι`. -/
def FreeOn (U : Set X) (ι : Type*) : Prop :=
  ∃ g : ∀ y, (ι →₀ R y) →ₗ[R y] M y,
    (R.free ι).HomRegOn M U g ∧
    ∀ y ∈ U, Bijective (g y)

def GenAt (x : X) (ι : Type*) : Prop := ∃ U ∈ 𝓝 x, M.GenOn U ι

def PresAt (x : X) (ι κ : Type*) : Prop := ∃ U ∈ 𝓝 x, M.PresOn U ι κ

/-- Free on a neighborhood. -/
def FreeAt (x : X) (ι : Type*) : Prop := ∃ U ∈ 𝓝 x, M.FreeOn U ι

def QCAt (x : X) : Prop := ∃ ι κ : Type (max u v), M.PresAt x ι κ

def FPAt (x : X) : Prop := ∃ ι κ : Type, Finite ι ∧ Finite κ ∧ M.PresAt x ι κ

def VBAt (x : X) : Prop := ∃ ι : Type, Finite ι ∧ M.FreeAt x ι

/-- Quasi-coherent, i.e. locally presented. The bound on the index universes
imposes no restriction (see the resizing lemma). -/
def QC : Prop := ∀ x, M.QCAt x

/-- Of finite presentation. -/
def FP : Prop := ∀ x, M.FPAt x

/-- Vector bundle (finite locally free). -/
def VB : Prop := ∀ x, M.VBAt x

/-- Denominator-clearing condition for `t`. This will apply to regular `t`,
QC `M`, and `U` a qcqs open of a scheme. -/
structure Extends (U : Set X) (t : R.Raw) : Prop where
  kill {s} : M.RegOn U s → (∀ x ∈ U, IsUnit (t x) → s x = 0) →
    ∃ n : ℕ, ∀ x ∈ U, (t x) ^ n • s x = 0
  extend {s} : M.RegOn {x ∈ U | IsUnit (t x)} s →
    ∃ (n : ℕ) (r : M.Raw), M.RegOn U r ∧
      ∀ x ∈ U, IsUnit (t x) → r x = (t x) ^ n • s x

/-! ## Local morphism API -/

variable {M} {x : X} {U V : Set X}

section

variable {N P : ModSh R} {f g : ∀ y, M y →ₗ[R y] N y} {s : M.Raw} {a : R.Raw}

namespace HomRegAt

variable (hf : M.HomRegAt N x f)
include hf

lemma homRegOn : ∃ U ∈ 𝓝 x, M.HomRegOn N U f :=
  ⟨_, hf, fun _ hy ↦ hy⟩

end HomRegAt

lemma HomRegOn.of_comp_surjective {g : ∀ y, N y →ₗ[R y] P y}
    (hf : M.HomRegOn N U f)
    (hs : ∀ x ∈ U, Surjective (f x))
    (hc : M.HomRegOn P U (fun y ↦ (g y).comp (f y))) :
    N.HomRegOn P U g := by
  intro x hx t ht
  obtain ⟨m, hm⟩ := hs x hx (t x)
  obtain ⟨s, hs', rfl⟩ := M.exists_regAt m
  exact (hc hx hs').congr (((hf hx hs').eventuallyEq ht hm).mono
    fun y hy ↦ congrArg (g y) hy)

lemma HomRegOn.exists_inverse (hf : M.HomRegOn N U f) (hU : IsOpen U)
    (hb : ∀ y ∈ U, Bijective (f y)) :
    ∃ g : ∀ y, N y →ₗ[R y] M y, N.HomRegOn M U g ∧
      ∀ y ∈ U, LeftInverse (g y) (f y) ∧ RightInverse (g y) (f y) := by
  have h (y : X) (hy : y ∈ U) :
      ∃ g : N y →ₗ[R y] M y, LeftInverse g (f y) ∧ RightInverse g (f y) := by
    let e := LinearEquiv.ofBijective (f y) (hb y hy)
    exact ⟨e.symm.toLinearMap, e.left_inv, e.right_inv⟩
  choose! g hg using h
  refine ⟨g, hf.of_comp_surjective (fun y hy ↦ (hb y hy).2) ?_, hg⟩
  exact (M.homRegOn_id U).congr_of_isOpen hU fun y hy ↦
    LinearMap.ext fun _ ↦ ((hg y hy).1 _).symm

end

/-! ## Basic locality lemmas -/

variable {ι κ : Type*}

lemma GenOn.mono (h : M.GenOn U ι) (h' : V ⊆ U) : M.GenOn V ι := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨g, hg.mono h', fun y hy ↦ hs y (h' hy)⟩

lemma PresOn.mono (h : M.PresOn U ι κ) (h' : V ⊆ U) : M.PresOn V ι κ := by
  obtain ⟨g, f, hg, hf, hs, he⟩ := h
  exact ⟨g, f, hg.mono h', hf.mono h', fun y hy ↦ hs y (h' hy), fun y hy ↦ he y (h' hy)⟩

lemma FreeOn.mono (h : M.FreeOn U ι) (h' : V ⊆ U) : M.FreeOn V ι := by
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨g, hg.mono h', fun y hy ↦ hb y (h' hy)⟩

lemma FreeOn.presOn (h : M.FreeOn U ι) (κ : Type*) : M.PresOn U ι κ := by
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨g, 0, hg, homRegOn_zero .., fun y hy ↦ (hb y hy).2,
    fun y hy ↦ (LinearMap.exact_zero_iff_injective ..).mpr (hb y hy).1⟩

lemma FreeAt.presAt (h : M.FreeAt x ι) (κ : Type*) : M.PresAt x ι κ := by
  obtain ⟨U, hx, h⟩ := h
  exact ⟨U, hx, h.presOn κ⟩

lemma VBAt.fpAt (h : M.VBAt x) : M.FPAt x := by
  obtain ⟨ι, hι, h⟩ := h
  exact ⟨ι, ι, hι, hι, h.presAt ι⟩

lemma VB.fp (h : M.VB) : M.FP := fun x ↦ (h x).fpAt

end ModSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_TwistExtension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extension after twisting

A module satisfying the extension property (`ModSh.Extends`) on sufficiently
small compact opens has the same extension property for twists on qcqs opens.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
variable {L : LineBundle R} {M : ModSh R} {U : Set X} {s : R.Raw}

theorem extends_twist_kill {a : R.Raw}
    (he : M.Extends U a) {u : R.Rawˣ} (hu : L.RegOn U u)
    {m : M.Raw} (hm : M.TwRegOn L U m)
    (hz : ∀ x ∈ U, IsUnit (a x) → m x = 0) :
    ∃ n : ℕ, ∀ x ∈ U, (a x) ^ n • m x = 0 := by
  obtain ⟨n, hn⟩ := he.kill (hu.tw_iff.mp hm)
    (fun x hx h => by rw [Pi.smul_apply', hz x hx h, smul_zero])
  refine ⟨n, fun x hx => ?_⟩
  apply (LineBundle.isUnit_apply (u⁻¹) x).smul_left_cancel.mp
  rw [smul_comm, smul_zero]
  exact hn x hx

theorem Extends.twist {a : R.Raw} (he : M.Extends U a)
    {u : R.Rawˣ} (hu : L.RegOn U u) : (M.twist L).Extends U a where
  kill := extends_twist_kill he hu
  extend := by
    intro m hm
    obtain ⟨n, w, hw, e⟩ := he.extend
      ((hu.mono (V := {x ∈ U | IsUnit (a x)}) (fun _ h => h.1)).tw_iff.mp hm)
    refine ⟨n, _, hu.smul_twist hw, fun x hx h => ?_⟩
    apply (LineBundle.isUnit_apply (u⁻¹) x).smul_left_cancel.mp
    have he : (u⁻¹).val • u.val • w = w := by rw [← mul_smul, Units.inv_mul, one_smul]
    rw [show (u⁻¹).val x • (u.val • w) x = w x from congrFun he x, smul_comm]
    exact e x hx h

def TwistExtends (M : ModSh R) (L : LineBundle R) (U : Set X) (s : R.Raw) :=
  TwistExtension (A := M) (fun k => (M.twist (L ^ k)).sheets)
    (fun n x m => (s x) ^ n • m) U {x | IsUnit (s x)}

theorem twistExtends_aux {a : R.Raw} (he : M.Extends U a)
    {u : R.Rawˣ} (hu : L.RegOn U u) :
    M.TwistExtends L U (u.val * a) := by
  have hi (x : X) : IsUnit ((u.val * a) x) ↔ IsUnit (a x) := by
    rw [Pi.mul_apply, IsUnit.mul_iff]
    exact and_iff_right (LineBundle.isUnit_apply u x)
  have huk (k : ℕ) : (L ^ k).RegOn U ↑(u ^ k) := by
    rw [Units.val_pow_eq_pow_val]; exact hu.pow k
  constructor
  · intro k m m' hm hm' hz
    obtain ⟨n, hn⟩ := (he.twist (huk k)).kill (hm.sub hm')
      (fun x hx h => sub_eq_zero.mpr (hz x ⟨hx, (hi x).mpr h⟩))
    exact ⟨n, fun x hx => by
      rw [← sub_eq_zero, ← smul_sub, Pi.mul_apply, mul_pow, mul_smul]
      have e : (a x) ^ n • (m x - m' x) = 0 := hn x hx
      rw [e, smul_zero]⟩
  · intro k m hm
    obtain ⟨n, w, hw, e⟩ := (he.twist (huk k)).extend
      (hm.mono (fun x hx => ⟨hx.1, (hi x).mpr hx.2⟩))
    change M.TwRegOn (L ^ k) U w at hw
    refine ⟨n, u.val ^ n • w, ?_, fun x hx => ?_⟩
    · change M.TwRegOn _ _ _
      rw [pow_add]
      exact hw.smul (hu.pow n)
    · rw [Pi.smul_apply', e x hx.1 ((hi x).mp hx.2), Pi.pow_apply, Pi.mul_apply,
        mul_pow, mul_smul]

theorem twistExtends_of_loc (ho : IsOpen U) (hc : IsCompact U)
    (hq : IsQuasiSeparated U) (hs : L.RegOn U s)
    (hl : ∀ W : Set X, IsOpen W → W ⊆ U →
      ∀ x ∈ W, ∃ V : Set X, IsOpen V ∧ IsCompact V ∧ V ⊆ W ∧ x ∈ V ∧
        ∀ a : R.Raw, R.RegOn V a → M.Extends V a) :
    M.TwistExtends L U s := by
  apply TwistExtension.of_loc ho hc hq
  · intro _ _ _ _
    rw [pow_add, mul_smul]
  · intro n k x hx m hm
    change M.TwRegAt (L ^ k) x m at hm
    change M.TwRegAt (L ^ (n + k)) x (s ^ n • m)
    rw [pow_add]
    exact hm.smul ((hs hx).pow n)
  · intro W o i x hx
    obtain ⟨u, hu⟩ := L.exists_frame x
    obtain ⟨W', hx', hu⟩ := hu.exists_regOn
    obtain ⟨V, vo, vc, vi, vx, ve⟩ := hl (W ∩ W') (o.inter W'.isOpen)
      (Set.inter_subset_left.trans i) x ⟨hx, hx'⟩
    have vi' := vi.trans Set.inter_subset_left
    refine ⟨V, vo, vc, vi', vx, ?_⟩
    change M.TwistExtends L V s
    have hu' := hu.mono (vi.trans Set.inter_subset_right)
    rw [← u.mul_inv_cancel_left s]
    exact twistExtends_aux (ve _ (fun _ hy => (hu' hy).frame_iff.mp
      (hs (i (vi' hy))))) hu'

theorem TwistExtends.extend (h : M.TwistExtends L U s)
    {m : M.Raw} (hm : M.RegOn {x ∈ U | IsUnit (s x)} m) :
    ∃ (n : ℕ) (w : M.Raw), M.TwRegOn (L ^ n) U w ∧
      ∀ x ∈ U, IsUnit (s x) → w x = (s x) ^ n • m x := by
  have hm' : M.TwRegOn (L ^ 0) {x ∈ U | IsUnit (s x)} m := by
    rwa [pow_zero, twRegOn_one]
  obtain ⟨n, w, hw, e⟩ := h.surj hm'
  exact ⟨n, w, hw, fun x hx hu => e x ⟨hx, hu⟩⟩

end OAI.NumberTheory.Transcendence.ModSh
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_Free
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Free sheaf API

Maps from a free sheaf are regular iff their columns are regular.
We include a criterion for testing properties of germs on generators.
Then basic generator/presentation methods including changing universes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

universe u v

variable {X : Type} [TopologicalSpace X]
variable {R : RingSh.{0,u} (TopSite X)} {M : ModSh.{0,u,v} R} {N : ModSh R}
variable {x : X} {U : Set X} {ι κ ι' κ' : Type*}

namespace ModSh

/-- Induct on a regular germ in a span. The predicate is on raw sections;
it can depend on regularity by using a conclusion of the form `RegAt ... → ...`. -/
lemma regAt_span_induction (P : M.Raw → Prop) {s : M.Raw} (hs : M.RegAt x s)
    {S : Set (M x)} (h : s x ∈ Submodule.span (R x) S)
    (mem : ∀ m ∈ S, ∃ t, M.RegAt x t ∧ t x = m ∧ P t)
    (congr : ∀ s t, M.RegAt x s → (∀ᶠ y in 𝓝 x, s y = t y) → P s → P t)
    (zero : P 0)
    (add : ∀ s t, M.RegAt x s → M.RegAt x t → P s → P t → P (s + t))
    (smul : ∀ a s, R.RegAt x a → M.RegAt x s → P s → P (a • s)) :
    P s := by
  have hex (m : M x) (hm : m ∈ Submodule.span (R x) S) :
      ∃ t, M.RegAt x t ∧ t x = m ∧ P t := by
    induction hm using Submodule.span_induction with
    | mem m hm => exact mem m hm
    | zero => exact ⟨0, M.regAt_zero x, rfl, zero⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨s, hs, rfl, ps⟩ := ih
      obtain ⟨t, ht, rfl, pt⟩ := jh
      exact ⟨s + t, hs.add ht, rfl, add s t hs ht ps pt⟩
    | smul a _ _ ih =>
      obtain ⟨s, hs, rfl, ps⟩ := ih
      obtain ⟨t, ht, rfl⟩ := R.exists_regAt a
      exact ⟨t • s, ht.smul hs, rfl, smul t s ht hs ps⟩
  obtain ⟨t, ht, e, pt⟩ := hex _ h
  exact congr t s ht (ht.eventuallyEq hs e) pt

lemma regAt_apply_of_span {f : ∀ y, M y →ₗ[R y] N y} {S : Set (M x)}
    {s : M.Raw} (hs : M.RegAt x s) (h : s x ∈ Submodule.span (R x) S)
    (hf : ∀ m ∈ S, ∃ t, M.RegAt x t ∧ t x = m ∧ N.RegAt x (fun y ↦ f y (t y))) :
    N.RegAt x (fun y ↦ f y (s y)) := by
  refine regAt_span_induction (fun s ↦ N.RegAt x (fun y ↦ f y (s y))) hs h hf
    (fun _ _ _ e ht ↦ ht.congr (e.mono fun y hy ↦ congrArg (f y) hy)) ?_
    (fun s t _ _ hs ht ↦ ?_) (fun a s ha _ hs ↦ ?_)
  · simpa using! N.regAt_zero x
  · simpa using! hs.add ht
  · simpa using! ha.smul hs

lemma homRegOn_of_span {f : ∀ y, M y →ₗ[R y] N y} {s : ι → M.Raw}
    (hs : ∀ i, M.RegOn U (s i))
    (hg : ∀ x ∈ U, Submodule.span (R x) (Set.range (fun i ↦ s i x)) = ⊤)
    (hf : ∀ i, N.RegOn U (fun y ↦ f y (s i y))) :
    M.HomRegOn N U f := by
  intro x hx _ ht
  refine regAt_apply_of_span ht ((hg x hx).ge Submodule.mem_top) ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨_, hs i hx, rfl, hf i hx⟩

end ModSh

namespace RingSh

lemma free_regAt_single {a : R.Raw} (ha : R.RegAt x a) (i : ι) :
    (R.free ι).RegAt x (fun y ↦ Finsupp.single i (a y)) :=
  free_regAt_iff.mpr (Free.regAt_single ha i)

variable (R) in
lemma free_regAt_single_one (x : X) (i : ι) :
    (R.free ι).RegAt x (fun _ ↦ Finsupp.single i 1) :=
  free_regAt_single (R.regAt_one x) i

variable (R) in
lemma free_regOn_single_one (U : Set X) (i : ι) :
    (R.free ι).RegOn U (fun _ ↦ Finsupp.single i 1) :=
  fun x _ ↦ R.free_regAt_single_one x i

lemma free_eventually_support {s : ∀ y, ι →₀ R y} (hs : (R.free ι).RegAt x s) :
    ∀ᶠ y in 𝓝 x, (s y).support ⊆ (s x).support :=
  Free.RegAt.eventually_support (free_regAt_iff.mp hs)

end RingSh

open QC

namespace ModSh

section

variable {f : ∀ y, (ι →₀ R y) →ₗ[R y] M y}

lemma HomRegOn.column (hf : (R.free ι).HomRegOn M U f) (i : ι) :
    M.RegOn U (fun y ↦ f y (Finsupp.single i 1)) :=
  hf.regOn (R.free_regOn_single_one U i)

lemma homRegOn_from_free_iff :
    (R.free ι).HomRegOn M U f ↔
      ∀ i, M.RegOn U (fun y ↦ f y (Finsupp.single i 1)) :=
  ⟨HomRegOn.column,
    homRegOn_of_span (R.free_regOn_single_one U) (fun _ _ ↦ span_generators)⟩

lemma homRegOn_linearCombination {s : ∀ y, ι → M y}
    (hs : ∀ i, M.RegOn U (fun y ↦ s y i)) :
    (R.free ι).HomRegOn M U (fun y ↦ Finsupp.linearCombination (R y) (s y)) :=
  homRegOn_from_free_iff.mpr fun i ↦ by simpa using hs i

end

lemma GenOn.of_surjective (h : M.GenOn U ι) {f : ∀ y, M y →ₗ[R y] N y}
    (hf : M.HomRegOn N U f) (hs : ∀ x ∈ U, Surjective (f x)) :
    N.GenOn U ι := by
  obtain ⟨g, hg, hg'⟩ := h
  exact ⟨_, hf.comp hg, fun x hx ↦ (hs x hx).comp (hg' x hx)⟩

end ModSh

/-! ## Changing generator and relation sets -/

namespace ModSh

lemma homRegOn_lmapDomain (e : ι → κ) :
    (R.free ι).HomRegOn (R.free κ) U (fun y ↦ Finsupp.lmapDomain (R y) (R y) e) := by
  refine homRegOn_from_free_iff.mpr fun i ↦ ?_
  simpa using R.free_regOn_single_one U (e i)

/-- Remove duplicate columns of a presentation matrix. -/
lemma HomRegOn.dedup {f : ∀ y, (ι →₀ R y) →ₗ[R y] M y}
    (hf : (R.free ι).HomRegOn M U f) :
    ∃ (ι' : Type (max u v)) (e : ι → ι') (f' : ∀ y, (ι' →₀ R y) →ₗ[R y] M y),
      Surjective e ∧ (R.free ι').HomRegOn M U f' ∧
      ∀ y, f y = (f' y).comp (Finsupp.lmapDomain (R y) (R y) e) := by
  let s : ι → M.Raw := fun i y ↦ f y (Finsupp.single i 1)
  let ι' := ULift.{u} (Set.range s)
  let e : ι → ι' := fun i ↦ ⟨⟨s i, i, rfl⟩⟩
  refine ⟨ι', e, fun y ↦ Finsupp.linearCombination (R y) (fun i ↦ i.down.val y), ?_,
    homRegOn_linearCombination ?_, fun y ↦ free_ext fun i ↦ ?_⟩
  · rintro ⟨_, i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨_, i, rfl⟩
    exact hf.column i
  · simp [e, s]

lemma PresOn.resize (h : M.PresOn U ι κ) :
    ∃ ι' κ' : Type (max u v), M.PresOn U ι' κ' := by
  obtain ⟨g, f, hg, hf, hs, he⟩ := h
  obtain ⟨ι', p, g', hp, hg', eg⟩ := hg.dedup
  obtain ⟨κ', q, f', hq, hf', ef⟩ := ((homRegOn_lmapDomain p).comp hf).dedup
  refine ⟨ι', κ', g', f', hg', hf', fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have h := hs y hy
    rw [eg] at h
    exact Surjective.of_comp h
  · have h := he y hy
    rw [eg] at h
    apply (surjective_lmapDomain (R y) hq).comp_exact_iff_exact.mp
    rw [← ef]
    rw [LinearMap.coe_comp]
    exact exact_post_of_exact_pre (surjective_lmapDomain (R y) hp) h

lemma PresAt.qcAt (h : M.PresAt x ι κ) : M.QCAt x := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨ι', κ', h'⟩ := hU.resize
  exact ⟨ι', κ', U, hx, h'⟩

lemma FPAt.qcAt (h : M.FPAt x) : M.QCAt x := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact h.qcAt

lemma FP.qc (h : M.FP) : M.QC := fun x ↦ (h x).qcAt
lemma VB.qc (h : M.VB) : M.QC := h.fp.qc

lemma homRegOn_domLCongr (e : ι ≃ κ) :
    (R.free ι).HomRegOn (R.free κ) U (fun _ ↦ (Finsupp.domLCongr e).toLinearMap) := by
  refine homRegOn_from_free_iff.mpr fun i ↦ ?_
  simpa using R.free_regOn_single_one U (e i)

lemma FreeOn.reindex (h : M.FreeOn U ι) (e : ι ≃ ι') : M.FreeOn U ι' := by
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨_, hg.comp (homRegOn_domLCongr e.symm),
    fun y hy ↦ (hb y hy).comp (Finsupp.domLCongr e.symm).bijective⟩

lemma FreeAt.vbAt [Finite ι] (h : M.FreeAt x ι) : M.VBAt x := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨Fin n, inferInstance, U, hx, hU.reindex e⟩

/-! ## Transport -/

section

variable {f : ∀ y, M y →ₗ[R y] N y}

lemma FreeOn.of_bijective (h : M.FreeOn U ι) (hf : M.HomRegOn N U f)
    (hb : ∀ y ∈ U, Bijective (f y)) :
    N.FreeOn U ι := by
  obtain ⟨g, hg, hb'⟩ := h
  exact ⟨_, hf.comp hg, fun y hy ↦ (hb y hy).comp (hb' y hy)⟩

lemma GenAt.of_surjective (h : M.GenAt x ι) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Surjective (f y)) :
    N.GenAt x ι := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨V, hx', hf'⟩ := hf.homRegOn
  exact ⟨_, inter_mem (inter_mem hx hx') hb,
    (hU.mono fun _ h ↦ h.1.1).of_surjective (hf'.mono fun _ h ↦ h.1.2) (fun _ h ↦ h.2)⟩

lemma FreeAt.of_bijective (h : M.FreeAt x ι) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Bijective (f y)) :
    N.FreeAt x ι := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨V, hx', hf'⟩ := hf.homRegOn
  exact ⟨_, inter_mem (inter_mem hx hx') hb,
    (hU.mono fun _ h ↦ h.1.1).of_bijective (hf'.mono fun _ h ↦ h.1.2) (fun _ h ↦ h.2)⟩

end

/-! ## Examples -/

lemma homRegOn_lapply (i : ι) :
    (R.free ι).HomRegOn R.self U (fun _ ↦ Finsupp.lapply i) :=
  fun _ _ _ h ↦ (RingSh.free_regAt_iff.mp h).1 i

end ModSh

namespace RingSh

variable (R)

lemma freeOn_self (U : Set X) : R.self.FreeOn U Unit :=
  ⟨_, ModSh.homRegOn_lapply (), fun _ _ ↦ (Finsupp.uniqueAddEquiv ()).bijective⟩

variable (ι)

lemma freeOn_free (U : Set X) : (R.free ι).FreeOn U ι :=
  ⟨_, ModSh.homRegOn_id .., fun _ _ ↦ bijective_id⟩

end RingSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_TwistQC
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Twists are locally trivial

`LineBundle` captures exactly the sheaves of modules locally free of rank one.
Twisting preserves important local properties of modules.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter Topology Function

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
variable {x : X} {M : ModSh R} {ι κ : Type*}

namespace LineBundle

theorem RegAt.smul_homRegAt {L : LineBundle R} {s : R.Raw} (hs : L.RegAt x s)
    (M : ModSh R) :
    M.HomRegAt (M.twist L) x (fun y => s y • (LinearMap.id : M y →ₗ[R y] M y)) :=
  hs.eventually.mono fun _ h _ => h.smul_twist

end LineBundle

namespace ModSh

theorem twist_locally_iso (M : ModSh R) (L : LineBundle R) (x : X) :
    ∃ f, M.HomRegAt (M.twist L) x f ∧ ∀ y, Bijective (f y) :=
  let ⟨_, h⟩ := L.exists_frame x
  ⟨_, h.smul_homRegAt M, fun y => (LineBundle.isUnit_apply _ y).smul_bijective⟩

theorem GenAt.twist (h : M.GenAt x ι) (L : LineBundle R) :
    (M.twist L).GenAt x ι :=
  let ⟨_, hf, hb⟩ := M.twist_locally_iso L x
  h.of_surjective hf (Eventually.of_forall fun y => (hb y).2)

theorem FreeAt.twist (h : M.FreeAt x ι) (L : LineBundle R) :
    (M.twist L).FreeAt x ι :=
  let ⟨_, hf, hb⟩ := M.twist_locally_iso L x
  h.of_bijective hf (Eventually.of_forall hb)

end ModSh

namespace LineBundle

theorem freeAt (L : LineBundle R) (x : X) : L.toMod.FreeAt x Unit := by
  rw [← mul_one L, toMod_mul, toMod_one]
  exact ModSh.FreeAt.twist ⟨_, univ_mem, R.freeOn_self _⟩ L

theorem vb (L : LineBundle R) : L.toMod.VB :=
  fun x => (L.freeAt x).vbAt

theorem qc (L : LineBundle R) : L.toMod.QC := L.vb.qc

end LineBundle

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_Quotient
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Geom.comp_id _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.Geom.id_comp _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Sub
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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

theorem coact_smul (M : ModSh R) (p : S.pt) (a : R p) (x : M p) :
    M.sheets.coact p (a • x) = R.sheets.coact p a • M.sheets.coact p x :=
  (inferInstance : R.sheets.HasSMul M.sheets).smul.coact p a x

/-- A subsheaf of modules. -/
@[ext]
structure Sub (M : ModSh R) where
  stalk (p : S.pt) : Submodule (R p) (M p)
  isOpen : M.sheets.Open (fun p x => x ∈ stalk p)

namespace Sub

instance instCoeFunForallSubmoduleStalkStalk : CoeFun M.Sub (fun _ => ∀ p, Submodule (R p) (M p)) := ⟨stalk⟩

@[implicit_reducible]
def modAux (P : M.Sub) : ModSh R where
  stalk p := P p
  sheets := P.isOpen.sub
  good_zero := M.good_zero
  good_add := M.good_add
  good_neg := M.good_neg
  good_smul := M.good_smul

abbrev mod (P : M.Sub) : ModSh R :=
  { P.modAux with
    stalk := fun p => P p
    instAddCommGroup := fun _ => inferInstance
    instModule := fun _ => inferInstance }

def subtype (P : M.Sub) : P.mod.Hom M where
  stalk p := (P p).subtype
  good := P.isOpen.map_val

@[simp] theorem subtype_stalk (P : M.Sub) (p : S.pt) :
    P.subtype p = (P p).subtype := rfl

instance instPartialOrder : PartialOrder M.Sub := PartialOrder.lift stalk (fun _ _ => Sub.ext)

/-- The maximal subsheaf with stalks contained in the given submodules. -/
def core (A : ∀ p, Submodule (R p) (M p)) : M.Sub where
  stalk p := {
    carrier := {x | G.Pred (fun q y => y ∈ A q) (M.sheets.coact p x)}
    zero_mem' := by
      simp only [Set.mem_ofPred_eq, Sheets.coact_zero]
      exact G.pred_global p (fun q => (A q).zero_mem)
    add_mem' := by
      simp only [Set.mem_ofPred_eq, Sheets.coact_add]
      intro x y hx hy
      exact hx.map₂ hy (fun q _ _ => (A q).add_mem)
    smul_mem' := by
      simp only [Set.mem_ofPred_eq, coact_smul]
      intro a x hx
      exact (G.pred_true _).map₂ hx (fun q b _ _ => (A q).smul_mem b)
  }
  isOpen := by
    rw [Sheets.open_iff_coact]
    intro p x hx
    have h := G.Pred.dup hx
    rw [Sheets.dup_coact, G.pred_map_iff] at h
    exact h

theorem mem_core (A : ∀ p, Submodule (R p) (M p)) (p : S.pt) (x : M p) :
    x ∈ core A p ↔ G.Pred (fun q y => y ∈ A q) (M.sheets.coact p x) := Iff.rfl

theorem core_le (A : ∀ p, Submodule (R p) (M p)) : (core A).stalk ≤ A :=
  fun p x hx => by simpa using ((mem_core A p x).mp hx).extract

theorem gc_stalk_core : GaloisConnection (stalk (M := M)) core := fun P A =>
  ⟨fun h _ _ hx => (P.isOpen.coact hx).mono (fun q _ g => h q g),
    fun h => le_trans (show P.stalk ≤ _ from h) (core_le A)⟩

theorem open_of_le_core (A : ∀ p, Submodule (R p) (M p)) (h : A ≤ (core A).stalk) :
    M.sheets.Open (fun p x => x ∈ A p) :=
  (M.sheets.open_iff_coact _).mpr (fun p _ g => h p g)

def gciStalkCore : GaloisCoinsertion (stalk (M := M)) core where
  choice A h := ⟨A, open_of_le_core A h⟩
  gc := gc_stalk_core
  u_l_le _ := core_le _
  choice_eq A h := Sub.ext (le_antisymm h (core_le A))

instance instCompleteLattice : CompleteLattice M.Sub :=
  { gciStalkCore.liftCompleteLattice with
    top := ⟨⊤, M.sheets.open_true⟩
    le_top _ _ := le_top
    inf := fun P Q => ⟨P.stalk ⊓ Q.stalk, P.isOpen.and Q.isOpen⟩
    inf_le_left _ _ _ := inf_le_left
    inf_le_right _ _ _ := inf_le_right
    le_inf _ _ _ h g p := le_inf (h p) (g p) }

@[simp] theorem core_stalk (P : M.Sub) : core P.stalk = P := gciStalkCore.u_l_eq P

@[simp] theorem le_core_iff (P : M.Sub) (A : ∀ p, Submodule (R p) (M p)) :
    P ≤ core A ↔ P.stalk ≤ A := (gc_stalk_core P A).symm

@[simp] theorem top_stalk (p : S.pt) : (⊤ : M.Sub) p = ⊤ := rfl
@[simp] theorem bot_stalk (p : S.pt) : (⊥ : M.Sub) p = ⊥ := rfl

@[simp] theorem inf_stalk (P Q : M.Sub) (p : S.pt) : (P ⊓ Q) p = P p ⊓ Q p := rfl

@[simp] theorem sup_stalk (P Q : M.Sub) (p : S.pt) : (P ⊔ Q) p = P p ⊔ Q p := rfl

@[simp] theorem iSup_stalk {ι : Sort*} (F : ι → M.Sub) (p : S.pt) :
    (⨆ i, F i) p = ⨆ i, F i p := by
  rw [gc_stalk_core.l_iSup, iSup_apply]

/-- Span of an open set of generators. -/
def span (s : ∀ p, Set (M p)) (hs : M.sheets.Open (fun p x => x ∈ s p)) : M.Sub where
  stalk p := Submodule.span _ (s p)
  isOpen := by
    refine open_of_le_core _ (fun p => Submodule.span_le.mpr fun x hx => ?_)
    exact (hs.coact hx).mono (fun _ _ h => Submodule.subset_span h)

@[simp] theorem span_stalk (s : ∀ p, Set (M p)) (hs) (p : S.pt) :
    span s hs p = Submodule.span _ (s p) := rfl

def map (f : M.Hom N) (P : M.Sub) : N.Sub where
  stalk p := (P p).map (f p)
  isOpen := P.isOpen.image f.good

def comap (f : M.Hom N) (Q : N.Sub) : M.Sub where
  stalk p := (Q p).comap (f p)
  isOpen := Q.isOpen.preimage f.good

@[simp] theorem map_stalk (f : M.Hom N) (P : M.Sub) (p : S.pt) :
    P.map f p = (P p).map (f p) := rfl

@[simp] theorem comap_stalk (f : M.Hom N) (Q : N.Sub) (p : S.pt) :
    Q.comap f p = (Q p).comap (f p) := rfl

def inclusion {P Q : M.Sub} (h : P ≤ Q) : P.mod.Hom Q.mod where
  stalk p := Submodule.inclusion (h p)
  good _ _ hs := hs

@[simp] theorem inclusion_stalk {P Q : M.Sub} (h : P ≤ Q) (p : S.pt) :
    inclusion h p = Submodule.inclusion (h p) := rfl

end Sub

namespace Hom

def ker (f : M.Hom N) : M.Sub := Sub.comap f ⊥

@[simp] theorem ker_stalk (f : M.Hom N) (p : S.pt) :
    f.ker p = LinearMap.ker (f p) := rfl

def range (f : M.Hom N) : N.Sub where
  stalk p := LinearMap.range (f p)
  isOpen := f.good.open_range

@[simp] theorem range_stalk (f : M.Hom N) (p : S.pt) :
    f.range p = LinearMap.range (f p) := rfl

def codRestrict (f : M.Hom N) (Q : N.Sub) (h : ∀ p x, f p x ∈ Q p) :
    M.Hom Q.mod where
  stalk p := (f p).codRestrict _ (h p)
  good _ _ hs := f.good hs

@[simp] theorem codRestrict_stalk (f : M.Hom N) (Q : N.Sub) (h) (p : S.pt) :
    f.codRestrict Q h p = (f p).codRestrict _ (h p) := rfl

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
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_Finite
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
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

namespace RingSh

/-- A section on a compact set has uniformly finite support. -/
lemma free_support_finite (hU : IsCompact U) {s : (R.free ι).Raw}
    (hs : (R.free ι).RegOn U s) :
    ∃ I : Finset ι, ∀ x ∈ U, (s x).support ⊆ I := by
  classical
  obtain ⟨T, _, hT⟩ := hU.elim_nhds_subcover
    (fun x ↦ {y | (s y).support ⊆ (s x).support})
    (fun _ hx ↦ free_eventually_support (hs hx))
  refine ⟨T.biUnion fun x ↦ (s x).support, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, e⟩ := Set.mem_iUnion₂.mp (hT hx)
  exact fun i hi ↦ Finset.mem_biUnion.mpr ⟨y, hy, e hi⟩

variable (R ι)

/-- Canonical map from the free module on sections to sections of the
free sheaf. -/
def freeSec (V : Opens X) :
    (ι →₀ R.Sec V) →ₗ[R.Sec V] (R.free ι).Sec V :=
  Finsupp.linearCombination (R.Sec V) fun i ↦ (R.free_regOn_single_one V i).sec

variable {R ι} {V : Opens X}

lemma freeSec_app (v : ι →₀ R.Sec V) (x : X) (hx) (i : ι) :
    R.freeSec ι V v x hx i = v i x hx := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add j a v _ _ ih =>
    have hj : R.freeSec ι V (Finsupp.single j a) x hx i = Finsupp.single j a i x hx := by
      by_cases h : j = i <;> simp [freeSec, h]
    simp [hj, ih]

variable (R ι)

lemma injective_freeSec (V : Opens X) : Injective (R.freeSec ι V) := by
  intro v w e
  ext i x hx
  rw [← freeSec_app v, ← freeSec_app w, e]

lemma bijective_freeSec (hV : IsCompact (V : Set X) ∨ Finite ι) :
    Bijective (R.freeSec ι V) := by
  refine ⟨R.injective_freeSec ι V, fun s ↦ ?_⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset ι, ∀ x ∈ V, (s.extend x).support ⊆ I := by
    rcases hV with hV | hι
    · exact free_support_finite hV s.regOn_extend
    · let := Fintype.ofFinite ι
      exact ⟨Finset.univ, fun _ _ ↦ Finset.subset_univ _⟩
  let c (i : ι) : R.Sec V := (ModSh.homRegOn_lapply i).sec s
  have hc (i : ι) : c i ≠ 0 → i ∈ I := by
    contrapose!
    intro hi
    ext x hx
    have hx' := hI x hx.down
    rw [s.extend_of_mem hx.down] at hx'
    exact Finsupp.notMem_support_iff.mp (mt (@hx' i) hi)
  refine ⟨Finsupp.onFinset I c hc, ?_⟩
  ext x hx i
  rw [freeSec_app]
  rfl

variable {R ι}

lemma freeSec_apply (v : ι →₀ R.Sec V) (x : X) (hx) :
    R.freeSec ι V v x hx = Finsupp.mapRange (R.germ V x hx) (map_zero _) v :=
  Finsupp.ext (freeSec_app v x hx)

end RingSh

namespace ModSh

variable {V : Opens X}

lemma HomRegOn.injective_sec {f : ∀ x, M x →ₗ[R x] N x}
    (hf : M.HomRegOn N V f) (hi : ∀ x ∈ V, Injective (f x)) :
    Injective hf.sec := by
  intro s t e
  ext x hx
  exact hi x hx.down (congrArg (fun v : N.Sec V ↦ v x hx) e)

lemma HomRegOn.bijective_sec {f : ∀ x, M x →ₗ[R x] N x}
    (hf : M.HomRegOn N V f) (hb : ∀ x ∈ V, Bijective (f x)) :
    Bijective hf.sec := by
  obtain ⟨g, hg, he⟩ := hf.exists_inverse V.isOpen hb
  refine ⟨hf.injective_sec (fun x hx ↦ (hb x hx).1), fun t ↦ ⟨hg.sec t, ?_⟩⟩
  ext x hx
  exact (he x hx.down).2 _

lemma FreeOn.isBC_germ (h : M.FreeOn V ι) (hV : IsCompact (V : Set X) ∨ Finite ι)
    (hx : (TopSite X).ptOver V x) :
    IsBC (R.germ V x hx) (M.germ V x hx) := by
  obtain ⟨f, hf, hb⟩ := h
  have hl := IsBC.of_bijective (hf.sec.comp (R.freeSec ι V)) surjective_id
    ((hf.bijective_sec hb).comp (R.bijective_freeSec ι hV))
  have hr := IsBC.of_bijective (f x) surjective_id (hb x hx.down)
  apply hl.of_comp
  exact (hr.comp (IsBC.finsupp (R.germ V x hx) ι)).congr (by simp) fun v ↦
    congrArg (f x) (R.freeSec_apply v x hx).symm

end ModSh

/-! ## Pullback -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_AffineModel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero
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

lemma denominator (hs : t.RegOn (basic p a) s) :
    ∃ (n : ℕ) (d : D), ∀ x ∈ basic p a, a ^ n • s x = i x d := by
  let I : Ideal A :=
    { carrier := {b | ∃ d, ∀ x ∈ basic p a, b • s x = i x d}
      zero_mem' := ⟨0, fun _ _ ↦ by rw [zero_smul, map_zero]⟩
      add_mem' := by
        rintro _ _ ⟨d, hd⟩ ⟨e, he⟩
        exact ⟨d + e, fun x hx ↦ by rw [add_smul, hd x hx, he x hx, map_add]⟩
      smul_mem' := by
        rintro b _ ⟨d, hd⟩
        exact ⟨b • d, fun x hx ↦ by rw [smul_eq_mul, mul_smul, hd x hx, map_smul]⟩ }
  refine exists_pow_mem (I := I) p (fun x hx ↦ ?_)
  obtain ⟨c, d, hxc, e⟩ := h.local_fraction (hs hx)
  obtain ⟨n, hn⟩ := h.kill_section (s := fun y ↦ c • s y - i y d)
    (fun y hy ↦ (h.regAt_smul c (hs hy)).sub (h.regAt d y))
    (fun y _ hy ↦ sub_eq_zero.mpr (e y hy))
  refine ⟨c ^ (n + 1), ⟨c ^ n • d, fun y hy ↦ ?_⟩, basic_le_pow p c _ hxc⟩
  rw [pow_succ, mul_smul, map_smul, ← sub_eq_zero, ← smul_sub]
  exact hn y hy

lemma global_injective {c d : D} (e : ∀ x, i x c = i x d) : c = d := by
  obtain ⟨_, hd⟩ := h.kill (a := 1) (c - d) (fun x _ ↦ by rw [map_sub, e, sub_self])
  simpa [sub_eq_zero] using hd

lemma global_surjective (hs : t.RegOn Set.univ s) : ∃ d, ∀ x, i x d = s x := by
  obtain ⟨_, d, hd⟩ := h.denominator (a := 1) (by rwa [basic_one] : t.RegOn _ s)
  rw [basic_one] at hd
  exact ⟨d, fun x ↦ by simpa using (hd x trivial).symm⟩

end AffineModel
end QC

/-! ## Models of sheaves on ringed spaces -/

universe u v w
variable {X : Type} [TopologicalSpace X]
variable {R : RingSh.{0,u} (TopSite X)}
variable {A D : Type*} [CommRing A] [AddCommGroup D] [Module A D]

namespace ModSh

/-- A module `D` "models" a sheaf `M` over `U` if the stalks are obtained
by scalar extension along the maps `A → R x`, compatibly with the
given map from `D` into sections. No affineness assumption here.
This is convenient also when `A` is the coefficient ring of an affine chart,
but syntactically distinct from `R.Sec U`. -/
structure Models (M : ModSh R) (U : Opens X) (σ : A →+* R.Sec U)
    (f : D →ₛₗ[σ] M.Sec U) : Prop where
  bc (x : X) (hx : (TopSite X).ptOver U x) :
    IsBC ((R.germ U x hx).comp σ) (fun d ↦ f d x hx)

/-- The special case where `D` consists exactly of sections. -/
def SecModels (M : ModSh R) (U : Opens X) : Prop :=
  M.Models U (RingHom.id _) LinearMap.id

variable {M N : ModSh R} {U : Opens X} {x : X} {ι κ : Type*}

lemma secModels_iff :
    M.SecModels U ↔ ∀ y hy, IsBC (R.germ U y hy) (M.germ U y hy) :=
  ⟨fun h ↦ h.bc, fun h ↦ ⟨h⟩⟩

lemma FreeOn.secModels (h : M.FreeOn U ι) (hU : IsCompact (U : Set X) ∨ Finite ι) :
    M.SecModels U :=
  secModels_iff.mpr fun _ hx ↦ h.isBC_germ hU hx

namespace Models

open OAI.NumberTheory.Transcendence.QC

variable {σ : A →+* R.Sec U} {f : D →ₛₗ[σ] M.Sec U}
variable (h : M.Models U σ f)
include h

lemma secModels (hbc : IsBC σ f) : M.SecModels U :=
  secModels_iff.mpr fun _ hx ↦ hbc.of_comp _ (h.bc _ hx)

end Models

/-- A cokernel of a morphism on section-modeled sheaves is modeled by the
cokernel on sections (even without acyclicity, though then the resulting
module might not be the module of all sections). -/
lemma models_coker {P : ModSh R} (hM : M.SecModels U) (hN : N.SecModels U)
    {f : ∀ x, M x →ₗ[R x] N x} {g : ∀ x, N x →ₗ[R x] P x}
    (hf : M.HomRegOn N U f) (hg : N.HomRegOn P U g)
    (he : ∀ x ∈ U, Exact (f x) (g x)) (hs : ∀ x ∈ U, Surjective (g x)) :
    ∃ q : (N.Sec U ⧸ LinearMap.range hf.sec) →ₗ[R.Sec U] P.Sec U,
      P.Models U (RingHom.id _) q ∧ ∀ s, q (Submodule.Quotient.mk s) = hg.sec s := by
  have hzero : LinearMap.range hf.sec ≤ LinearMap.ker hg.sec := by
    rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker]
    ext x hx
    exact (he x hx.down).apply_apply_eq_zero _
  let q := (LinearMap.range hf.sec).liftQ hg.sec hzero
  refine ⟨q, ⟨fun x hx ↦ ?_⟩, fun _ ↦ rfl⟩
  exact IsBC.of_right_exact hf.sec (LinearMap.range hf.sec).mkQ (f x) (g x)
    (M.germ U x hx) (N.germ U x hx) ((P.germ U x hx).comp q) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hf.sec.exact_map_mkQ_range (Submodule.mkQ_surjective _) (he x hx.down) (hs x hx.down)
    (hM.bc x hx) (hN.bc x hx)

lemma PresOn.exists_models {I : Type v} (h : M.PresOn U I κ)
    (hU : IsCompact (U : Set X) ∨ Finite I ∧ Finite κ) :
    ∃ (E : Type (max u v)) (_ : AddCommGroup E) (_ : Module (R.Sec U) E)
      (q : E →ₗ[R.Sec U] M.Sec U),
      M.Models U (RingHom.id _) q := by
  obtain ⟨g, f, hg, hf, hs, he⟩ := h
  obtain ⟨q, hq, _⟩ := models_coker
    ((R.freeOn_free κ U).secModels (hU.imp_right And.right))
    ((R.freeOn_free I U).secModels (hU.imp_right And.left)) hf hg he hs
  exact ⟨_, _, _, q, hq⟩

end ModSh


/-! ## Affine opens of a ringed space -/

namespace RingSh

/-- Data exhibiting an open as the spectrum of its ring of sections. -/
structure AffineData (R : RingSh (TopSite X)) (U : Opens X) where
  toSpec : U ≃ₜ PrimeSpectrum (R.Sec U)
  loc (x : U) :
    letI := (R.germ U x ⟨x.property⟩).toAlgebra
    IsLocalization.AtPrime (R x) (toSpec x).asIdeal

namespace AffineData

variable {U : Opens X} (w : R.AffineData U)
include w

lemma compact : IsCompact (U : Set X) :=
  isCompact_iff_compactSpace.mpr (Homeomorph.compactSpace w.toSpec.symm)

lemma mem_basic_iff (x : U) (a : R.Sec U) :
    x ∈ QC.basic w.toSpec a ↔ IsUnit (a x ⟨x.property⟩) := by
  let := (R.germ U x ⟨x.property⟩).toAlgebra
  have : IsLocalization.AtPrime (R x) (w.toSpec x).asIdeal := w.loc x
  exact (QC.mem_basic ..).trans
    (IsLocalization.AtPrime.isUnit_to_map_iff (R x) (w.toSpec x).asIdeal a).symm

end AffineData
end RingSh

namespace ModSh

variable {U : Opens X}

/-- Local scalar instance on stalks over a single open. -/
abbrev germModule (M : ModSh R) (U : Opens X) (x : U) : Module (R.Sec U) (M x) :=
  Module.compHom _ (R.germ U x ⟨x.property⟩)

variable {E : Type*} [AddCommGroup E] [Module (R.Sec U) E]
variable {M : ModSh R}

/-- Germ cast as a linear map using the local scalar instance. -/
def germLinear (M : ModSh R) (U : Opens X) (x : U) :
    letI := M.germModule U x
    M.Sec U →ₗ[R.Sec U] M x :=
  letI := M.germModule U x
  { toFun := fun s ↦ s x ⟨x.property⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

lemma isBC_germ_iff (w : R.AffineData U) (x : U) :
    letI := M.germModule U x
    ∀ f : E →ₗ[R.Sec U] M x,
      IsBC (R.germ U x ⟨x.property⟩) f ↔
      IsLocalizedModule (w.toSpec x).asIdeal.primeCompl f := by
  let := M.germModule U x
  let := (R.germ U x ⟨x.property⟩).toAlgebra
  have : IsScalarTower (R.Sec U) (R x) (M x) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsLocalization.AtPrime (R x) (w.toSpec x).asIdeal := w.loc x
  exact fun f ↦ (IsBC.iff_isBaseChange f).trans
    (isLocalizedModule_iff_isBaseChange _ (R x) f).symm

variable {f : E →ₗ[R.Sec U] M.Sec U}

lemma Models.affineModel (h : M.Models U (RingHom.id _) f) (w : R.AffineData U) :
    letI := M.germModule U
    OAI.NumberTheory.Transcendence.QC.AffineModel w.toSpec (M.sheets.onSet U)
      (fun x ↦ (M.germLinear U x).comp f) := by
  let := M.germModule U
  refine ⟨?_, fun d ↦ (Sheets.good_iff_global_onSet.mp (f d).good).regAt, fun x ↦
    (isBC_germ_iff w x _).mp (h.bc x ⟨x.property⟩)⟩
  intro x s a hs
  exact ((TopSite.subtype U).pull_map₂
    (Sheets.HasSMul.smul (a := R.sheets) (b := M.sheets))).regAt
    ((Sheets.good_iff_global_onSet.mp a.good).regAt x) hs

lemma Models.bijective (h : M.Models U (RingHom.id _) f) (w : R.AffineData U) :
    Bijective f := by
  let := M.germModule U
  constructor
  · intro c d e
    exact (h.affineModel w).global_injective fun x ↦
      congrArg (fun s : M.Sec U ↦ s x ⟨x.property⟩) e
  · intro s
    obtain ⟨d, hd⟩ := (h.affineModel w).global_surjective
      ((Sheets.good_iff_global_onSet.mp s.good).regOn Set.univ)
    refine ⟨d, ?_⟩
    ext x hx
    exact hd ⟨x, hx.down⟩

lemma PresOn.secModels {I J : Type*} (h : M.PresOn U I J) (w : R.AffineData U) :
    M.SecModels U := by
  obtain ⟨_, _, _, g, hg⟩ := h.exists_models (.inl w.compact)
  exact hg.secModels (IsBC.of_bijective g surjective_id (hg.bijective w))

lemma SecModels.extends_on (h : M.SecModels U) (w : R.AffineData U)
    {a : R.Raw} (ha : R.RegOn U a) :
    M.Extends U a := by
  let := M.germModule U
  have H := h.affineModel w
  constructor
  · intro s hs hz
    obtain ⟨n, hn⟩ := H.kill (a := ha.sec) hs.sec
      (fun x hx ↦ hz x x.property ((w.mem_basic_iff ..).mp hx))
    refine ⟨n, fun x hx ↦ ?_⟩
    have hp : (ha.sec ^ n) x ⟨hx⟩ = a x ^ n := map_pow (R.germ U x ⟨hx⟩) _ _
    rw [← hp]
    exact congrArg (fun t : M.Sec U ↦ t x ⟨hx⟩) hn
  · intro s hs
    have hs' : (M.sheets.onSet U).RegOn (OAI.NumberTheory.Transcendence.QC.basic w.toSpec ha.sec)
        (fun x ↦ s x) :=
      fun x hx ↦ (hs ⟨x.property, (w.mem_basic_iff ..).mp hx⟩).pull
        (x := x) (s := s) (TopSite.val (U : Set X))
    obtain ⟨n, r, hr⟩ := H.denominator hs'
    refine ⟨n, _, r.regOn_extend, fun x hx hx' ↦ ?_⟩
    have hp : (ha.sec ^ n) x ⟨hx⟩ = a x ^ n := map_pow (R.germ U x ⟨hx⟩) _ _
    rw [r.extend_of_mem hx, ← hp]
    exact (hr ⟨x, hx⟩ ((w.mem_basic_iff ..).mpr hx')).symm

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_Scheme
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne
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

namespace OAI.NumberTheory.Transcendence
namespace ModSh

section twist

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)} {M : ModSh R}

lemma extends_iff_twistExtension {U : Set X} {a : R.Raw} :
    M.Extends U a ↔ TwistExtension (fun _ ↦ M.sheets)
      (fun n x s ↦ (a x) ^ n • s) U {x | IsUnit (a x)} := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro _ s t hs ht e
      obtain ⟨n, hn⟩ := h.kill (hs.sub ht)
        (fun x hx hx' ↦ sub_eq_zero.mpr (e x ⟨hx, hx'⟩))
      refine ⟨n, fun x hx ↦ ?_⟩
      rw [← sub_eq_zero, ← smul_sub]
      exact hn x hx
    · intro _ s hs
      obtain ⟨n, t, ht, e⟩ := h.extend hs
      exact ⟨n, t, ht, fun x hx ↦ e x hx.1 hx.2⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro s hs e
      obtain ⟨n, hn⟩ := h.inj (k := 0) hs (M.regOn_zero U) fun x hx ↦ e x hx.1 hx.2
      exact ⟨n, fun x hx ↦ (hn x hx).trans (smul_zero _)⟩
    · intro s hs
      obtain ⟨n, t, ht, e⟩ := h.surj (k := 0) hs
      exact ⟨n, t, ht, fun x hx hx' ↦ e x ⟨hx, hx'⟩⟩

lemma extends_of_local {U : Set X}
    (ho : IsOpen U) (hc : IsCompact U) (hs : IsQuasiSeparated U)
    {a : R.Raw} (ha : R.RegOn U a)
    (loc : ∀ x ∈ U, ∀ W ∈ 𝓝 x, ∃ V : Opens X, IsCompact (V : Set X) ∧
      x ∈ V ∧ ↑V ⊆ W ∧ M.Extends V a) :
    M.Extends U a := by
  refine extends_iff_twistExtension.mpr <| TwistExtension.of_loc ho hc hs ?_
    (fun n _ _ hx _ ht ↦ ((ha hx).pow n).smul ht) ?_
  · intros; rw [pow_add, mul_smul]
  · intro W hW hWU x hx
    obtain ⟨V, hV, hx', hVW, h⟩ := loc x (hWU hx) W (hW.mem_nhds hx)
    exact ⟨V, V.isOpen, hV, hVW, hx', extends_iff_twistExtension.mp h⟩

end twist

open AlgebraicGeometry
variable {X : Scheme.{0}} {M : ModSh X.𝒪} {x : X}

/-- Clear denominators for a quasi-coherent sheaf over a qcqs open. -/
lemma extends_of_qcAt {U : Set X}
    (ho : IsOpen U) (hc : IsCompact U) (hs : IsQuasiSeparated U)
    (hq : ∀ x ∈ U, M.QCAt x)
    {a : X.𝒪.Raw} (ha : X.𝒪.RegOn U a) :
    M.Extends U a := by
  refine extends_of_local ho hc hs ha (fun x hx W hW ↦ ?_)
  obtain ⟨_, _, _, hN, hp⟩ := hq x hx
  obtain ⟨V, hV, hx', hle⟩ := exists_affine (inter_mem (inter_mem hW hN) (ho.mem_nhds hx))
  have hm := (hp.mono (fun _ hy ↦ (hle hy).1.2)).secModels hV.affineData
  exact ⟨V, hV.isCompact, hx', fun _ hy ↦ (hle hy).1.1,
    hm.extends_on hV.affineData (fun _ hy ↦ ha (hle hy).2)⟩

end ModSh

/-! ## Uniqueness and functoriality of models -/

open AlgebraicGeometry CategoryTheory
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_LineExtension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Twisted extension for quasi-coherent modules

On a qcqs scheme, a section over D(s) extends after multiplying by a
sufficiently high power of s and twisting accordingly. Also: suitable
extensions of line-bundle sections preserve the unit open.
-/

section

open AlgebraicGeometry Filter

namespace OAI.NumberTheory.Transcendence

variable {X : Scheme.{0}} {L K : X.Line} {s : X.Raw} {M : ModSh X.𝒪}

namespace ModSh

theorem twistExtends_of_qcAt {U : Set X}
    (ho : IsOpen U) (hc : IsCompact U) (hq : IsQuasiSeparated U)
    (h : ∀ x ∈ U, M.QCAt x) (hs : L.RegOn U s) :
    M.TwistExtends L U s := by
  refine twistExtends_of_loc ho hc hq hs fun W o i x hx => ?_
  obtain ⟨V, ha, hv, j⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨W, o⟩) hx
  exact ⟨V, V.isOpen, ha.isCompact, j, hv, fun _ =>
    extends_of_qcAt V.isOpen ha.isCompact ha.isQuasiSeparated
      (fun _ hy => h _ (i (j hy)))⟩

variable [CompactSpace X] [QuasiSeparatedSpace X]

theorem QC.twistExtends (h : M.QC) (hs : L.Reg s) :
    M.TwistExtends L Set.univ s :=
  twistExtends_of_qcAt isOpen_univ isCompact_univ isQuasiSeparated_univ
    (fun x _ => h x) (hs.regOn _)

theorem QC.eventually_extend (h : M.QC) (hs : L.Reg s)
    {m : M.Raw} (hm : M.RegOn (X.unitOpen s) m) :
    ∀ᶠ n : ℕ in atTop, ∃ w : M.Raw, M.TwRegOn (L ^ n) Set.univ w ∧
      ∀ x ∈ X.unitOpen s, w x = (s x)^n • m x := by
  obtain ⟨k, w, hw, e⟩ := (h.twistExtends hs).extend
    (hm.mono (fun _ hx => hs.mem_unitOpen.mpr hx.2))
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨s^j • w, ?_, fun x hx => ?_⟩
  · rw [pow_add]
    exact hw.smul ((hs.regOn _).pow j)
  · rw [Pi.smul_apply', e x trivial (hs.mem_unitOpen.mp hx), Pi.pow_apply, pow_add, mul_smul]

end ModSh

namespace LineBundle

variable [CompactSpace X] [QuasiSeparatedSpace X]

theorem Reg.extend_simple {t : X.Raw} (hs : L.Reg s)
    (ht : K.RegOn (X.unitOpen s) t) :
    ∀ᶠ n : ℕ in atTop, ∃ w : X.Raw, (L^n * K).Reg w ∧
      ∀ x ∈ X.unitOpen s, w x = (s x)^n * t x :=
  (K.qc.eventually_extend hs ht).mono fun _ ⟨_, h, e⟩ => ⟨_, fun _ => h trivial, e⟩

/-- Extend preserving unit open (multiply by s once more). -/
theorem Reg.eventually_extend {t : X.Raw} (hs : L.Reg s)
    (ht : K.RegOn (X.unitOpen s) t) :
    ∀ᶠ n : ℕ in atTop, ∃ w : X.Raw, (L^n * K).Reg w ∧
      (∀ x ∈ X.unitOpen s, w x = (s x)^n * t x) ∧
      X.unitOpen w = X.unitOpen s ⊓ X.unitOpen t := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hs.extend_simple ht)
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  obtain _ | n := n
  · omega
  obtain ⟨w, hw, e⟩ := hk n (by omega)
  refine ⟨s * w, ?_, fun x hx => ?_, ?_⟩
  · rw [pow_succ', mul_assoc]
    exact hs.mul hw
  · rw [Pi.mul_apply, e x hx, pow_succ', mul_assoc]
  · rw [Scheme.unitOpen_mul]
    ext x
    refine and_congr_right fun hx => ?_
    change x ∈ X.unitOpen w ↔ x ∈ X.unitOpen t
    rw [hw.mem_unitOpen, (ht hx).mem_unitOpen, e x hx, IsUnit.mul_iff]
    exact and_iff_right ((hs.mem_unitOpen.mp hx).pow n)

theorem Reg.eventually_extend_func {t : X.Raw} (hs : L.Reg s)
    (ht : X.RegOn (X.unitOpen s) t) :
    ∀ᶠ n : ℕ in atTop, ∃ w : X.Raw, (L^n).Reg w ∧
      (∀ x ∈ X.unitOpen s, w x = (s x)^n * t x) ∧
      X.unitOpen w = X.unitOpen s ⊓ X.unitOpen t := by
  simpa only [mul_one] using hs.eventually_extend ht.line

end LineBundle

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_VeryAmple
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

theorem IsImmersion.of_forall_exists_mem {X Y : Scheme} (f : X ⟶ Y)
    (h : ∀ x : X, ∃ V : Y.Opens, f x ∈ V ∧ IsImmersion (f ∣_ V)) :
    IsImmersion f := by
  choose V hv hi using h
  let W := ⨆ x, V x
  have hW : ⊤ ≤ f ⁻¹ᵁ W := fun x _ => (le_iSup V x) (hv x)
  let g := W.liftHom f hW
  have e : g ≫ W.ι = f := W.liftHom_ι f hW
  have : IsImmersion g := by
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    intro y
    obtain ⟨x, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp y.property
    have h : IsImmersion (g ∣_ W.ι ⁻¹ᵁ V x ≫ W.ι ∣_ V x) := by
      rw [← morphismRestrict_comp]
      change IsImmersion ((g ≫ W.ι) ∣_ V x)
      rw [e]
      exact hi x
    exact ⟨_, hx, IsImmersion.of_comp _ (W.ι ∣_ V x)⟩
  rw [← e]
  infer_instance

variable {X Y S : Scheme.{0}}

theorem PSpace.HasCoords.isClosedImmersion_restrict {ι : Type} {g : X ⟶ PSpace ι}
    {s : ι → X.Raw} (h : HasCoords g s)
    {f : X ⟶ S} [IsAffine S] {U : X.Opens} (hU : IsAffineOpen U)
    {B : Set Γ(X, U)} (hb : f.SectionGenerators U B)
    (i : ι) (hi : X.unitOpen (s i) = U)
    (hs : ∀ b ∈ B, ∃ j, ∀ x, ∀ hx : x ∈ U, s i x * X.germOs U x hx b = s j x) :
    IsClosedImmersion (prod.lift f g ∣_ relChart S i) := by
  have hw : U ≤ g ⁻¹ᵁ chart i := (hi.symm.trans (h.preimage_chart i).symm).le
  have e : U = prod.lift f g ⁻¹ᵁ relChart S i := by
    rw [relChart, ← Scheme.Hom.comp_preimage, prod.lift_snd, h.preimage_chart, hi]
  apply IsClosedImmersion.restrict_of_affine _ hU (isAffineOpen_relChart S i) e
  refine hb ((prod.lift f g).appLE _ _ e.le).hom.range
    ((prod.lift f g).mem_range_appLE_comp prod.fst le_top e.le (prod.lift_fst _ _) _) ?_
  intro b hmem
  obtain ⟨j, hj⟩ := hs b hmem
  have : g.appLE _ _ hw (ratio i j) = b := by
    refine X.germOs_ext fun x hx => ?_
    exact ((h.mem_chart i x).mp (hw hx)).isRegular.left
      ((h.mul_appLE_ratio i j hw x hx).trans (hj x hx).symm)
  rw [← this]
  exact (prod.lift f g).mem_range_appLE_comp prod.snd le_rfl e.le (prod.lift_snd _ _) hw _

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_AmplePowers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Powers of ample line bundles

Basis of opens, immersion pullback, very ample powers.
-/

section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LineBundle

open Filter Topology


variable {X Y S : Scheme.{0}} {L : X.Line}

theorem IsAmple.exists_unitOpen_le (h : L.IsAmple) {x : X} {U : X.Opens} (hx : x ∈ U) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw, (L^n).Reg s ∧ x ∈ X.unitOpen s ∧
      IsAffineOpen (X.unitOpen s) ∧ X.unitOpen s ≤ U := by
  have := h.compactSpace
  have := h.isSeparated
  obtain ⟨d, hd, t, ht, hu, ha⟩ := h.exists_affine x
  obtain ⟨b, hi, hb⟩ := ha.exists_basicOpen_le (⟨x, hx⟩ : U) (ht.mem_unitOpen.mpr hu)
  obtain ⟨n, hn, s, hs, -, e⟩ :=
    ((eventually_gt_atTop 0).and (ht.eventually_extend_func (X.regOn_rawOf _ b))).exists
  rw [Scheme.unitOpen_rawOf, inf_eq_right.mpr (X.basicOpen_le b)] at e
  refine ⟨d*n, Nat.mul_pos hd hn, s, by rwa [pow_mul], ?_⟩
  rw [e]
  exact ⟨hb, ha.basicOpen b, hi⟩

/-- Pullback to a compact scheme along an immersion is ample. -/
theorem IsAmple.pull_immersion (h : L.IsAmple) (f : Y ⟶ X) [IsImmersion f] [CompactSpace Y] :
    (f.lineMap L).IsAmple where
  compactSpace := inferInstance
  exists_affine y := by
    have hy : f y ∈ f.coborderRange := by
      have : f y = (f.liftCoborder ≫ f.coborderRange.ι) y := by rw [f.liftCoborder_ι]
      rw [this]
      exact (f.liftCoborder y).property
    obtain ⟨d, hd, s, hs, hx, ha, hi⟩ := h.exists_unitOpen_le hy
    refine ⟨d, hd, f.rawMap s, ?_, (hs.mem_unitOpen.mp hx).map (f.mapOs y), ?_⟩
    · rw [← map_pow]; exact hs.pull f
    rw [← hs.preimage_unitOpen, ← f.liftCoborder_ι, Scheme.Hom.comp_preimage]
    apply IsAffineOpen.preimage
    rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion f.coborderRange.ι,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hi]
    exact ha

variable {f : X ⟶ S}

theorem IsVeryAmple.isAmple [CompactSpace X] [IsAffine S] (h : L.IsVeryAmple f) :
    L.IsAmple := by
  obtain ⟨ι, _, g, _, e⟩ := h
  have : IsAffineHom (prod.snd : S ⨯ PSpace ι ⟶ _) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _) (by infer_instance)
  apply IsAmple.of_isomorphic _ e
  rw [← prod.lift_snd f g, Scheme.Hom.comp_lineMap]
  exact ((PSpace.isAmple_O1 ι).pull_affine prod.snd).pull_immersion (prod.lift f g)

/-- Around a given point, all sufficiently high twists have a section
cutting out the *same* affine neighborhood. -/
theorem IsAmple.exists_eventually_unitOpen (h : L.IsAmple) (M : X.Line)
    {x : X} {U : X.Opens} (hx : x ∈ U) :
    ∃ V : X.Opens, x ∈ V ∧ IsAffineOpen V ∧ V ≤ U ∧
      ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L^n * M).Reg s ∧ X.unitOpen s = V := by
  have := h.compactSpace
  have := h.isSeparated
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨v, hv⟩ := M.exists_frame' x
  obtain ⟨W, hxW, hu⟩ := hu.exists_regOn
  obtain ⟨Z, hxZ, hv⟩ := hv.exists_regOn
  obtain ⟨d, hd, t, ht, hxt, ha, hi⟩ :=
    h.exists_unitOpen_le (show x ∈ U ⊓ W ⊓ Z from ⟨⟨hx,hxW⟩,hxZ⟩)
  refine ⟨_, hxt, ha, fun _ hy => (hi hy).1.1, eventually_of_progressions hd fun r => ?_⟩
  have hr : (L^r * M).RegOn (X.unitOpen t) (u ^ r * v : X.Rawˣ).val := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact fun _ hy => ((hu (hi hy).1.2).pow r).mul (hv (hi hy).2)
  filter_upwards [ht.eventually_extend hr] with n hn
  obtain ⟨s, hs, -, e⟩ := hn
  exact ⟨s, by rwa [pow_add, pow_mul, mul_assoc], by rw [e, Scheme.unitOpen_coe_unit, inf_top_eq]⟩

theorem IsAmple.eventually_exists_unitOpen (h : L.IsAmple) (M : X.Line) :
    ∀ᶠ n : ℕ in atTop, ∀ x : X, ∃ s : X.Raw,
      (L^n * M).Reg s ∧ IsUnit (s x) ∧ IsAffineOpen (X.unitOpen s) := by
  have := h.compactSpace
  refine compact_eventually fun x => ?_
  obtain ⟨V, hx, ha, -, hv⟩ := h.exists_eventually_unitOpen M (show x ∈ (⊤ : X.Opens) from trivial)
  refine ⟨V, V.isOpen.mem_nhds hx, hv.mono ?_⟩
  rintro _ ⟨s, hs, rfl⟩ y hy
  exact ⟨s, hs, hs.mem_unitOpen.mp hy, ha⟩

theorem IsAmple.eventually_globallyGenerated_mul (h : L.IsAmple) (M : X.Line) :
    ∀ᶠ n : ℕ in atTop, (L^n * M).GloballyGenerated :=
  (h.eventually_exists_unitOpen M).mono fun _ hn x =>
    let ⟨_, hs, hx, _⟩ := hn x
    ⟨_, hs, hx⟩

theorem IsAmple.eventually_globallyGenerated (h : L.IsAmple) :
    ∀ᶠ n : ℕ in atTop, (L^n).GloballyGenerated := by
  simpa using h.eventually_globallyGenerated_mul 1

/-! ## Very ample powers -/

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry

variable {X S : Scheme.{0}} (f : X ⟶ S) [IsAffine S]

theorem IsQuasiProjective.exists_isAmple [IsQuasiProjective f] :
    ∃ L : X.Line, L.IsAmple := by
  have : QuasiCompact f := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨L, h⟩ := exists_isVeryAmple f
  exact ⟨L, h.isAmple⟩

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_AmpleRel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relative ampleness

If L is ample over Y and Y has ample M, then L ⊗ f* M^n
is ample for n sufficiently large.
-/

section

open CategoryTheory Limits AlgebraicGeometry Filter

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X Y : Scheme.{0}} {L K : X.Line} {U V : X.Opens} {x : X}

/-- Restriction to U is ample. -/
abbrev IsAmpleOn (L : X.Line) (U : X.Opens) := (U.ι.lineMap L).IsAmple

theorem isAffineOpen_inf_unitOpen_iff (t : X.Raw) :
    IsAffineOpen (U ⊓ X.unitOpen t) ↔
      IsAffineOpen (U.toScheme.unitOpen (U.ι.rawMap t)) := by
  rw [← U.ι.preimage_unitOpen_of_open t U.ι.isOpenEmbedding.isOpenMap,
    ← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion U.ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, U.opensRange_ι]

theorem isAmpleOn_iff :
    L.IsAmpleOn U ↔ IsCompact (U : Set X) ∧
      ∀ x ∈ U, ∃ n : ℕ, 0 < n ∧ ∃ t : X.Raw, (L^n).RegOn U t ∧ IsUnit (t x) ∧
        IsAffineOpen (U ⊓ X.unitOpen t) := by
  constructor
  · intro h
    refine ⟨isCompact_iff_compactSpace.mpr h.compactSpace, fun x hx => ?_⟩
    obtain ⟨n, hn, s, hs, hu, ha⟩ := h.exists_affine ⟨x,hx⟩
    obtain ⟨t, rfl⟩ := U.ι.rawMap_surjective s
    rw [← map_pow, reg_pull_ι] at hs
    exact ⟨n, hn, t, hs, (U.ι.isUnit_rawMap _ _).mp hu, (isAffineOpen_inf_unitOpen_iff t).mpr ha⟩
  · rintro ⟨hc, h⟩
    refine ⟨isCompact_iff_compactSpace.mp hc, fun x => ?_⟩
    obtain ⟨n, hn, t, ht, hu, ha⟩ := h x.val x.property
    exact ⟨n, hn, _, by rwa [← map_pow, reg_pull_ι], (U.ι.isUnit_rawMap t x).mpr hu,
      (isAffineOpen_inf_unitOpen_iff t).mp ha⟩

theorem IsAmpleOn.mono (h : L.IsAmpleOn V) (hi : U ≤ V) (hc : IsCompact (U : Set X)) :
    L.IsAmpleOn U := by
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hc
  unfold IsAmpleOn
  rw [← X.homOfLE_ι hi, Scheme.Hom.comp_lineMap]
  exact h.pull_immersion _

/-- The point is covered by an ample-style affine open. -/
def Covered (L : X.Line) (x : X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw, (L^n).Reg s ∧ IsUnit (s x) ∧ IsAffineOpen (X.unitOpen s)

theorem eventually_isAmple_of_mixed [CompactSpace X]
    (hg : ∀ᶠ n : ℕ in atTop, (K^n).GloballyGenerated)
    (h : ∀ x : X, ∃ d : ℕ, 0 < d ∧ ∃ (k : ℕ) (s : X.Raw),
      (L^d * K^k).Reg s ∧ IsUnit (s x) ∧ IsAffineOpen (X.unitOpen s)) :
    ∀ᶠ n : ℕ in atTop, (L * K^n).IsAmple := by
  suffices ∀ᶠ n : ℕ in atTop, ∀ x : X, Covered (L * K^n) x from
    this.mono fun _ hc => ⟨inferInstance, hc⟩
  refine compact_eventually fun x => ?_
  obtain ⟨d, hd, k, s, hs, hx, ha⟩ := h x
  refine ⟨X.unitOpen s, (X.unitOpen s).isOpen.mem_nhds (hs.mem_unitOpen.mpr hx), ?_⟩
  obtain ⟨m, hgen⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_ge_atTop (k+m)] with n hn y hy
  have : k+m ≤ n*d := hn.trans (Nat.le_mul_of_pos_right n hd)
  obtain ⟨t, ht, hu⟩ := hgen (n*d-k) (by omega) y
  refine ⟨d, hd, s * t, ?_, (hs.mem_unitOpen.mp hy).mul hu, ?_⟩
  · simpa only [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : k ≤ n*d),
      mul_pow, ← pow_mul] using hs.mul ht
  · rw [Scheme.unitOpen_mul]
    exact ht.isAffineOpen_inf ha

theorem eventually_isAmple_of_cover [CompactSpace X] [QuasiSeparatedSpace X]
    (hg : ∀ᶠ n : ℕ in atTop, (K^n).GloballyGenerated)
    (h : ∀ x : X, ∃ (k : ℕ) (s : X.Raw),
      (K^k).Reg s ∧ x ∈ X.unitOpen s ∧ L.IsAmpleOn (X.unitOpen s)) :
    ∀ᶠ n : ℕ in atTop, (L * K^n).IsAmple := by
  refine eventually_isAmple_of_mixed hg fun x => ?_
  obtain ⟨k, s, hs, hx, h⟩ := h x
  obtain ⟨d, hd, t, ht, hu, ha⟩ := (isAmpleOn_iff.mp h).2 x hx
  obtain ⟨n, w, hw, e, ew⟩ := (hs.eventually_extend ht).exists
  exact ⟨d, hd, k*n, w, by rw [mul_comm, pow_mul]; exact hw,
    by rw [e x hx]; exact ((hs.mem_unitOpen.mp hx).pow n).mul hu, by rwa [ew]⟩

/-- Relative ampleness: ample over some cover by affine opens.
Includes quasi-compactness of f. -/
def IsRelAmple (L : X.Line) (f : X ⟶ Y) : Prop :=
  ∀ y : Y, ∃ W : Y.Opens, y ∈ W ∧ IsAffineOpen W ∧ L.IsAmpleOn (f ⁻¹ᵁ W)

variable {f : X ⟶ Y}

namespace IsRelAmple

theorem quasiCompact (h : L.IsRelAmple f) : QuasiCompact f := by
  let : IsZariskiLocalAtTarget (@QuasiCompact.{0}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun y => ?_
  obtain ⟨W, hy, ha, hw⟩ := h y
  have := hw.compactSpace
  have : IsAffine W := ha
  exact ⟨W, hy, by infer_instance⟩

theorem isSeparated (h : L.IsRelAmple f) : IsSeparated f := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun y => ?_
  obtain ⟨W, hy, _, hw⟩ := h y
  have := hw.isSeparated
  exact ⟨W, hy, by infer_instance⟩

theorem eventually_isAmple (h : L.IsRelAmple f) {M : Y.Line} (hM : M.IsAmple) :
    ∀ᶠ n : ℕ in atTop, (L * f.lineMap M ^ n).IsAmple := by
  have := h.quasiCompact
  have := h.isSeparated
  have := hM.compactSpace
  have := hM.isSeparated
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : X.IsSeparated := by
    constructor
    rw [← terminal.comp_from f]
    infer_instance
  refine eventually_isAmple_of_cover ?_ (fun x => ?_)
  · filter_upwards [hM.eventually_globallyGenerated] with n hn
    rw [← map_pow]
    exact hn.pull f
  · obtain ⟨W, hx, -, hw⟩ := h (f x)
    obtain ⟨k, -, s, hs, hu, ha, hi⟩ := hM.exists_unitOpen_le hx
    refine ⟨k, f.rawMap s, by rw [← map_pow]; exact hs.pull f, ?_⟩
    rw [← hs.preimage_unitOpen]
    exact ⟨hu, hw.mono (fun _ hy => hi hy)
      (QuasiCompact.isCompact_preimage (f := f) _ (Y.unitOpen s).isOpen ha.isCompact)⟩

end IsRelAmple

end OAI.NumberTheory.Transcendence.LineBundle
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Projective
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {I : X.IdealSheafData}
  {M : Y.Line} {e : Y.Raw}


lemma isRelAmple (h : I.IsBlowup p) (hf : I.FG)
    (hm : M.Reg e) (he : ∀ y, (I.comap p).stalk y = Ideal.span {e y}) :
    M⁻¹.IsRelAmple p := by
  intro x
  obtain ⟨U, hu, hx, _⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  exact ⟨U, hx, hu, h.isAmple_restrict hf hm he hu⟩

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}}

/-- The locus is cut out as the unit locus of a section of an ample line. -/
def AmpleUnit (U : Set X) : Prop :=
  ∃ (L : X.Line) (s : X.Raw), L.IsAmple ∧ L.Reg s ∧ (∀ x, IsUnit (s x) ↔ x ∈ U)

variable {U : Set X}

lemma AmpleUnit.preimage (h : AmpleUnit U) (p : Y ⟶ X) [IsAffineHom p] :
    AmpleUnit (p ⁻¹' U) := by
  obtain ⟨L,s,hL,hs,hu⟩ := h
  exact ⟨_,_,hL.pull_affine p, hs.pull p,
    fun y ↦ (isUnit_map_iff (p.mapOs y) _).trans (hu (p y))⟩

open IdealSheafData

lemma AmpleUnit.blowup (h : AmpleUnit U) {p : Y ⟶ X} {I : X.IdealSheafData}
    (hp : I.IsBlowup p) (hf : I.FG) (avoid : ∀ x ∈ U, I.stalk x = ⊤) :
    AmpleUnit (p ⁻¹' U) := by
  obtain ⟨L,s,hL,hs,hu⟩ := h
  have hu' (y) : IsUnit (p.rawMap s y) ↔ p y ∈ U :=
    (isUnit_map_iff (p.mapOs y) _).trans (hu (p y))
  have := hp.proper hf
  have := hL.compactSpace
  have := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨M,e,hm,he⟩ := hp.isCartier.exists_line
  have ha := (hp.isRelAmple hf hm he).eventually_isAmple hL
  have hb := eventually_exists_subtract (hs.pull p) hm
    (fun y ↦ (hp.isCartier.principal y).of_le_span (he y).le)
    (fun y h ↦ by
      rw [← Ideal.span_singleton_eq_top, ← he, stalk_comap, avoid _ ((hu' y).mp h), Ideal.map_top])
  obtain ⟨n,hn,s',hr,_,h'⟩ := (ha.and hb).exists
  exact ⟨_,_,hn,hr,fun y ↦ (h' y).trans (hu' y)⟩

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_PrelogSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.IsStrict.desc_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.apply_inv _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_id _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.inv_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.liftAssoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_unit _root_.OAI.NumberTheory.Transcendence.Prelog.α_toAssoc _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_AssocSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_LogSch
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.comp_lineMap _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle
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

end Divisorial

end LogSch

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Sub
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.Cart.instIsIsoSchemeHom _root_.AlgebraicGeometry.SFT.Hom.isClosedImmersion_from_base _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.SFT.instIsIsoProdMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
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

instance instCompactSpaceCarrierCarrierCommRingCatX [CompactSpace S] : CompactSpace A.X :=
  QuasiCompact.compactSpace_of_compactSpace A.π

instance instIsNoetherianX [IsNoetherian S] : IsNoetherian A.X where

end AlgebraicGeometry.SFT
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RingTangent
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_TangentDefs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.RingHom.Tangent.snd_dualHom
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Tangent
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_PD_Smooth
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.Hom.isClosedImmersion_from_base _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Limits
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.Hom.isClosedImmersion_from_base _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsNoetherianX _root_.AlgebraicGeometry.SFT.instLocallyNoetherian _root_.AlgebraicGeometry.SFT.smooth_fst _root_.AlgebraicGeometry.SFT.smooth_snd _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Residue
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw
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

end Scheme

open Scheme.pt

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Section
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.Hom.isClosedImmersion_from_base _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsNoetherianX _root_.AlgebraicGeometry.SFT.instLocallyNoetherian _root_.AlgebraicGeometry.SFT.instReflectsColimitsOfSizeSchemeForget _root_.AlgebraicGeometry.SFT.smooth_fst _root_.AlgebraicGeometry.SFT.smooth_snd _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_ProjectiveClopen
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projectivity on clopen pieces

Both projectivity and quasi-projectivity can be glued in the source across
a finite clopen cover (over an arbitrary base).

Extend the projective embeddings on the pieces to global maps. Add markers
so that we remember the pieces. Taking the product of the resulting maps
gives an immersion into a scheme projective over the base. In the projective
case the image of each piece in the target is closed, hence so is the whole.
-/

section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}}

open OAI.NumberTheory.Transcendence

theorem marker {V : X.Opens} (hc : IsClosed (V : Set X)) :
    ∃ b : X ⟶ PSpace Bool, b ⁻¹ᵁ PSpace.chart true = V := by
  classical
  let s : X.Raw := fun x => if x ∈ V then 1 else 0
  have hs : (1 : X.Line).Reg s := by
    intro x
    by_cases hx : x ∈ V
    · exact (LineBundle.regAt_one _ x).congr
        (Filter.mem_of_superset (V.isOpen.mem_nhds hx) fun _ hy => (OAI.ite_eq_left hy).symm)
    · exact (LineBundle.regAt_zero _ x).congr
        (Filter.mem_of_superset (hc.isOpen_compl.mem_nhds hx) fun _ hy => (OAI.ite_eq_right hy).symm)
  have hg : (1 : X.Line).Generates (Bool.rec (1 : X.Raw) s) :=
    ⟨Bool.rec (LineBundle.reg_one _) hs, fun _ => ⟨false, isUnit_one⟩⟩
  refine ⟨hg.hom, (hg.preimage_chart true).trans ?_⟩
  ext x
  change x ∈ X.unitOpen s ↔ _
  rw [hs.mem_unitOpen]
  by_cases hx : x ∈ V <;> simp [s, hx]

/-!
## Partial witnesses

A map over S into a projective S-scheme witnesses a set of pieces, if
each piece is the preimage of an open in the target and is immersed.
-/

def Witness (f : X ⟶ S) (T : Set X.Opens) : Prop :=
  ∃ (Z : Scheme) (p : X ⟶ Z) (q : Z ⟶ S),
    p ≫ q = f ∧ IsProjective q ∧ ∀ V ∈ T, Sees p V

theorem Witness.union {f : X ⟶ S} {T T' : Set X.Opens}
    (h : Witness f T) (h' : Witness f T') : Witness f (T ∪ T') := by
  obtain ⟨_, p, q, hp, _, hs⟩ := h
  obtain ⟨_, p', q', hp', _, hs'⟩ := h'
  refine ⟨_, pullback.lift p p' (hp.trans hp'.symm), pullback.fst q q' ≫ q,
    by rw [pullback.lift_fst_assoc, hp], inferInstance, ?_⟩
  rintro V (h | h)
  · exact (hs V h).factor (pullback.lift_fst ..)
  · exact (hs' V h).factor (pullback.lift_snd ..)

theorem witness_piece (f : X ⟶ S) {V : X.Opens} (hc : IsClosed (V : Set X))
    (h : IsQuasiProjective (V.ι ≫ f)) : Witness f {V} := by
  rcases isEmpty_or_nonempty V.toScheme with hV | ⟨⟨x⟩⟩
  · refine ⟨_, f, 𝟙 _, Category.comp_id _, inferInstance, ?_⟩
    rintro _ rfl
    exact ⟨⟨⊥, le_antisymm (fun _ hx => hx.elim)
      (fun x hx => (hV.false ⟨x,hx⟩).elim)⟩, inferInstance⟩
  obtain ⟨ι, _, g, hg⟩ := h.embedding
  obtain ⟨i, _⟩ := PSpace.exists_mem_chart (g x)
  obtain ⟨g₀, _⟩ := PSpace.exists_hom_chart (T := X) i (fun _ => 0)
  obtain ⟨a, ha⟩ := Scheme.exists_extension_clopen hc g g₀
  obtain ⟨b, hb⟩ := marker hc
  let p := prod.lift (prod.lift f a) b
  refine ⟨_, p, prod.fst ≫ prod.fst, by simp only [p]; erw [prod.lift_fst_assoc, prod.lift_fst],
    inferInstance, ?_⟩
  have hi : IsImmersion ((V.ι ≫ p) ≫ prod.fst) := by
    unfold p
    rwa [Category.assoc, prod.lift_fst, prod.comp_lift, ha]
  have hp : p ⁻¹ᵁ ((prod.snd : (S ⨯ PSpace ι) ⨯ PSpace Bool ⟶ _) ⁻¹ᵁ PSpace.chart true) = V := by
    unfold p
    rw [← Scheme.Hom.comp_preimage, prod.lift_snd, hb]
  exact fun _ hm => (Set.mem_singleton_iff.mp hm).symm ▸
    (show Sees p V from ⟨⟨_, hp⟩, .of_comp _ prod.fst⟩)

theorem clopen_embedding (f : X ⟶ S) {T : Set X.Opens} (ht : T.Finite)
    (cov : ∀ x : X, ∃ V ∈ T, x ∈ V)
    (h : ∀ V ∈ T, IsClosed (V : Set X) ∧ IsQuasiProjective (V.ι ≫ f)) :
    ∃ (Z : Scheme) (p : X ⟶ Z) (q : Z ⟶ S),
      p ≫ q = f ∧ IsProjective q ∧ IsImmersion p := by
  have hw : Witness f T := by
    clear cov
    induction T, ht using Set.Finite.induction_on with
    | empty => exact ⟨_, f, 𝟙 _, Category.comp_id _, inferInstance, fun _ hx => hx.elim⟩
    | @insert V T _ _ ih =>
      obtain ⟨hc,hV⟩ := h V (.inl rfl)
      exact (witness_piece f hc hV).union (ih fun _ hx => h _ (.inr hx))
  obtain ⟨_, p, q, e, hq, hs⟩ := hw
  exact ⟨_, p, q, e, hq, IsImmersion.of_forall_exists_mem p fun x =>
    let ⟨V,hV,hx⟩ := cov x
    (hs V hV).local_immersion hx⟩

/-! ## Finite clopen gluing -/

variable {ι : Type*} [Finite ι] (f : X ⟶ S) (U : ι → X.Opens)

theorem clopen_embedding_family (hc : ∀ i, IsClosed (U i : Set X))
    (cov : ∀ x : X, ∃ i, x ∈ U i)
    (h : ∀ i, IsQuasiProjective ((U i).ι ≫ f)) :
    ∃ (Z : Scheme) (p : X ⟶ Z) (q : Z ⟶ S),
      p ≫ q = f ∧ IsProjective q ∧ IsImmersion p := by
  refine clopen_embedding f (Set.finite_range U)
    (fun x => let ⟨i,hx⟩ := cov x; ⟨_, ⟨i,rfl⟩, hx⟩) ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨hc i, h i⟩

theorem IsProjective.of_clopen (hc : ∀ i, IsClosed (U i : Set X))
    (cov : ∀ x : X, ∃ i, x ∈ U i)
    (h : ∀ i, IsProjective ((U i).ι ≫ f)) : IsProjective f := by
  obtain ⟨_, p, q, rfl, _, _⟩ := clopen_embedding_family f U hc cov
    (fun i => have := h i; isQuasiProjective _)
  have := isProper q
  have : IsClosed (Set.range p) := by
    have e : Set.range p = ⋃ i, Set.range ((U i).ι ≫ p) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x,rfl⟩
        obtain ⟨i,hx⟩ := cov x
        exact Set.mem_iUnion.mpr ⟨i,⟨x,hx⟩,rfl⟩
      · exact Set.iUnion_subset fun _ _ ⟨x,hx⟩ => ⟨x.val,hx⟩
    rw [e]
    refine isClosed_iUnion_of_finite fun i => ?_
    have := h i
    have : IsProper (((U i).ι ≫ p) ≫ q) := by rw [Category.assoc]; exact isProper _
    have := IsProper.of_comp ((U i).ι ≫ p) q
    exact ((U i).ι ≫ p).isClosedMap.isClosed_range
  have := IsClosedImmersion.of_isPreimmersion p this
  have := of_isClosedImmersion p
  infer_instance

variable {Z : ι → Scheme.{0}} (p : ∀ i, Z i ⟶ X)
  [∀ i, IsOpenImmersion (p i)] [∀ i, IsClosedImmersion (p i)]

theorem IsProjective.iff_clopen_cover
    (cov : ∀ x : X, ∃ i, x ∈ Set.range (p i)) :
    IsProjective f ↔ ∀ i, IsProjective (p i ≫ f) := by
  constructor
  · intro h i
    have := of_isClosedImmersion (p i)
    infer_instance
  · intro h
    refine of_clopen f (fun i => (p i).opensRange)
      (fun i => (p i).isClosedMap.isClosed_range) cov (fun i => ?_)
    have := h i
    rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc]
    infer_instance

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Vector
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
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
namespace AlgebraicGeometry

universe u
variable {R : Type u} [CommRing R]


lemma Scheme.pt.rawMap_rawOf_appLE {X : Scheme.{u}} (x : X.pt R)
    (U : X.Opens) (h : ⊤ ≤ x.hom ⁻¹ᵁ U) (s : Γ(X, U)) :
    x.hom.rawMap (X.rawOf U s) = Sp.raw (Sp.global.symm (x.hom.appLE U ⊤ h s)) := by
  funext i
  have hi : x.hom i ∈ U := h trivial
  rw [Scheme.Hom.rawMap_apply, X.rawOf_apply s hi, Scheme.Hom.mapOs_germOs,
    Sp.raw_eq_germ, RingEquiv.apply_symm_apply]
  exact ((Sp R).germOs_res (homOfLE h) i trivial _).symm

lemma Scheme.pt.eval_rawOf_appLE [IsLocalRing R] {X : Scheme.{u}} (x : X.pt R)
    (U : X.Opens) (h : ⊤ ≤ x.hom ⁻¹ᵁ U) (s : Γ(X, U)) :
    x.eval (X.rawOf U s) = Sp.global.symm (x.hom.appLE U ⊤ h s) := by
  conv_lhs => rw [← x.pt_hom_id, Scheme.pt.eval_pt]
  rw [x.rawMap_rawOf_appLE U h, Sp.eval_raw, Sp.toRingHom_pt, RingHom.id_apply]

end AlgebraicGeometry

namespace AlgebraicGeometry.PSpace

variable {ι : Type} {R S : Type} [CommRing R] [CommRing S]

/-- The point factors through chart i. -/
def InChart (x : (PSpace ι).pt R) (i : ι) : Prop := ⊤ ≤ x.hom ⁻¹ᵁ chart i

open Classical in
/-- Homogeneous coordinates of x, normalized to have 1 at i. -/
def normVec (i : ι) (x : (PSpace ι).pt R) (j : ι) : R :=
  if h : InChart x i then Sp.global.symm (x.hom.appLE _ _ h (ratio i j)) else 0


variable {x y : (PSpace ι).pt R} {i j : ι}

lemma inChart_iff [IsLocalRing R] : InChart x i ↔ x.support ∈ chart i :=
  ⟨fun h => h trivial, fun h k _ => (x.specializes_support k).mem_open (chart i).isOpen h⟩

lemma exists_inChart [IsLocalRing R] (x : (PSpace ι).pt R) : ∃ i, InChart x i := by
  simp only [inChart_iff]
  exact exists_mem_chart x.support

namespace InChart

lemma map (h : InChart x i) (f : R →+* S) : InChart (x.map f) i :=
  fun k _ => @h (Sp.map f k) trivial

lemma normVec_def (h : InChart x i) (j : ι) :
    normVec i x j = Sp.global.symm (x.hom.appLE _ _ h (ratio i j)) :=
  OAI.dite_eq_left h

lemma normVec_self (h : InChart x i) : normVec i x i = 1 := by
  rw [h.normVec_def, ratio_self, map_one, map_one]

lemma normVec_eq_eval [IsLocalRing R] (h : InChart x i) (j : ι) :
    normVec i x j = x.eval ((PSpace ι).rawOf _ (ratio i j)) := by
  rw [x.eval_rawOf_appLE _ h, h.normVec_def]

lemma normVec_map (h : InChart x i) (f : R →+* S) (j : ι) :
    normVec i (x.map f) j = f (normVec i x j) := by
  rw [(h.map f).normVec_def, h.normVec_def]
  unfold Scheme.pt.map
  dsimp only
  rw [← (Sp.map f).appLE_appTop_apply _ _ h]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) _


lemma ext (h : InChart x i) (h' : InChart y i)
    (e : ∀ j, normVec i x j = normVec i y j) : x = y := by
  apply Scheme.pt.ext
  refine hom_ext_chart i h h' (fun j _ => Sp.global.symm.injective ?_)
  rw [← h.normVec_def, ← h'.normVec_def, e]

end InChart

/-! ## Local tests and transitions -/

lemma local_eq {a b : R}
    (h : ∀ {T : Type} [CommRing T] [IsLocalRing T] (f : R →+* T), f a = f b) :
    a = b :=
  Sp.raw_injective (funext fun _ => h _)

lemma local_chart
    (h : ∀ {T : Type} [CommRing T] [IsLocalRing T] (f : R →+* T), InChart (x.map f) i) :
    InChart x i := by

  intro k _
  have hh := inChart_iff.mp (h ((Sp R).ptOs k).toRingHom)
  rw [← x.pt_hom, Sp.pt_toRingHom, Scheme.pt.support_pt, Scheme.pt.support_ptOs] at hh
  exact hh

namespace InChart

lemma evalOs_formula [IsLocalRing R] (h : InChart x i) (j : ι) :
    normVec i x j =
      x.evalOs ((PSpace ι).germOs _ _ (inChart_iff.mp h) (ratio i j)) := by
  rw [h.normVec_eq_eval, x.eval_def, (PSpace ι).rawOf_apply _ (inChart_iff.mp h)]

lemma unit_local [IsLocalRing R] (h : InChart x i) (j : ι) :
    IsUnit (normVec i x j) ↔ InChart x j := by
  rw [h.evalOs_formula, isUnit_map_iff, inChart_iff (i := j)]
  exact isUnit_germ_ratio ..

lemma mul_local [IsLocalRing R] (h : InChart x i) (h' : InChart x j) (k : ι) :
    normVec i x j * normVec j x k = normVec i x k := by
  rw [h.evalOs_formula, h'.evalOs_formula, h.evalOs_formula, ← map_mul]
  exact congrArg x.evalOs (germ_ratio_mul ..)

lemma normVec_mul (h : InChart x i) (h' : InChart x j) (k : ι) :
    normVec i x j * normVec j x k = normVec i x k := by
  apply local_eq
  intro T _ _ f
  rw [map_mul, ← h.normVec_map, ← h'.normVec_map, ← h.normVec_map]
  exact (h.map f).mul_local (h'.map f) _


lemma isUnit_normVec_iff (h : InChart x i) (j : ι) :
    IsUnit (normVec i x j) ↔ InChart x j := by
  constructor
  · intro hu
    apply local_chart
    intro T _ _ f
    rw [← (h.map f).unit_local, h.normVec_map]
    exact hu.map _
  · intro hj
    exact isUnit_iff_exists_inv.mpr ⟨_, (h.normVec_mul hj _).trans h.normVec_self⟩

end InChart

/-! ## Unimodular vectors and representation -/

variable {v w : ι → R}

/-- A vector of homogeneous coordinates on a point. Defined by agreement on
charts after testing over local rings. -/
structure Rep (x : (PSpace ι).pt R) (v : ι → R) : Prop where
  unimod : Unimod v
  on_chart : ∀ {T : Type} [CommRing T] [IsLocalRing T] (f : R →+* T) (i : ι),
    InChart (x.map f) i → ∀ j, f (v i) * normVec i (x.map f) j = f (v j)

namespace Rep

lemma map (h : Rep x v) (f : R →+* S) : Rep (x.map f) (f ∘ v) := by
  refine ⟨h.unimod.map _, ?_⟩
  intro T _ _ g i
  rw [Scheme.pt.map_map]
  exact h.on_chart (g.comp f) i


lemma mul_normVec (h : Rep x v) (hi : InChart x i) (j : ι) :
    v i * normVec i x j = v j := by
  apply local_eq
  intro T _ _ f
  rw [map_mul, ← hi.normVec_map]
  exact h.on_chart f i (hi.map f) j

lemma inChart_iff (h : Rep x v) : InChart x i ↔ IsUnit (v i) := by
  constructor
  · exact fun hi => h.unimod.isUnit_factor _ (fun _ => (h.mul_normVec hi _).symm)
  · intro hi
    apply local_chart
    intro T _ _ f
    obtain ⟨j, hj⟩ := exists_inChart (x.map f)
    rw [← hj.isUnit_normVec_iff]
    have hu := hi.map f
    rw [← h.on_chart f j hj i] at hu
    exact isUnit_of_mul_isUnit_right hu

lemma unit_smul (h : Rep x v) (u : Rˣ) : Rep x (u • v) := by
  refine ⟨h.unimod.unit_smul _, ?_⟩
  intro T _ _ f i hi j
  change f (u * v i) * _ = f (u * v j)
  rw [map_mul, mul_assoc, h.on_chart f i hi, map_mul]

lemma cross (h : Rep x v) (k : Rep x w) (i j : ι) : v i * w j = v j * w i := by
  apply local_eq
  intro T _ _ f
  obtain ⟨a, ha⟩ := exists_inChart (x.map f)
  rw [map_mul, map_mul, ← h.on_chart f a ha i, ← h.on_chart f a ha j,
    ← k.on_chart f a ha i, ← k.on_chart f a ha j]
  ac_rfl


lemma exists_unit_smul (h : Rep x v) (k : Rep x w) : ∃ u : Rˣ, u • v = w :=
  h.unimod.exists_unit_smul k.unimod (h.cross k)

lemma unique (h : Rep x v) (k : Rep y v) : x = y := by
  apply Scheme.pt.ext_local
  intro T _ _ f
  obtain ⟨a, ha⟩ := exists_inChart (x.map f)
  have hu : IsUnit (f (v a)) := (h.map f).inChart_iff.mp ha
  have hy := (k.map f).inChart_iff.mpr hu
  exact ha.ext hy (fun i => hu.mul_right_inj.mp
    ((h.on_chart f a ha i).trans (k.on_chart f a hy i).symm))

end Rep

lemma InChart.rep (hi : InChart x i) : Rep x (normVec i x) := by
  refine ⟨unimod_of_isUnit (i := i) (by rw [hi.normVec_self]; exact isUnit_one), ?_⟩
  intro T _ _ f j hj k
  rw [← hi.normVec_map, ← hi.normVec_map]
  exact (hi.map f).normVec_mul hj k


lemma InChart.rep_iff (hi : InChart x i) :
    Rep x v ↔ IsUnit (v i) ∧ ∀ j, v i * normVec i x j = v j := by
  constructor
  · exact fun h => ⟨h.inChart_iff.mp hi, h.mul_normVec hi⟩
  · rintro ⟨hu, hv⟩
    have e : hu.unit • normVec i x = v := funext hv
    exact e ▸ hi.rep.unit_smul hu.unit

/-! ## Existence -/

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_VectorLine
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Points of projective space via line bundles

* `HasCoords` iff the sections evaluate to representative vectors at all local points
* An arbitrary ring point has a representative vector iff O(1) pulls back to a trivial line
* `Rep` corresponds exactly to `HasCoords` for the morphism from Spec
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.PSpace

variable {ι : Type} {T : Scheme.{0}} {f : T ⟶ PSpace ι} {s : ι → T.Raw}

section

variable {R : Type} [CommRing R] [IsLocalRing R]

theorem isUnit_eval_X (x : (PSpace ι).pt R) (i : ι) :
    IsUnit (x.eval (X i)) ↔ InChart x i := by
  rw [x.eval_def, isUnit_map_iff, isUnit_X, inChart_iff]

theorem rep_eval_X (x : (PSpace ι).pt R) :
    Rep x (fun i => x.eval (X i)) := by
  obtain ⟨i, hi⟩ := exists_inChart x
  refine hi.rep_iff.mpr ⟨(isUnit_eval_X x i).mpr hi, fun j => ?_⟩
  rw [hi.normVec_eq_eval]
  rw [← map_mul]
  apply x.eval_congr
  rw [Pi.mul_apply, (PSpace ι).rawOf_apply _ (inChart_iff.mp hi), X_mul_ratio]

theorem HasCoords.rep (h : HasCoords f s) (x : T.pt R) :
    Rep (f.pt x) (fun i => x.eval (s i)) := by
  obtain ⟨u, hu⟩ := h
  have : (fun i => x.eval (s i)) =
      (Units.map x.eval.toMonoidHom u) • (fun i => (f.pt x).eval (X i)) := by
    funext i
    change x.eval (s i) = x.eval u * (f.pt x).eval (X i)
    rw [x.eval_pt, ← hu, map_mul]
  rw [this]
  exact (rep_eval_X _).unit_smul _

end

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_NilLift
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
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

lemma UnramCoord.ext_local [IsLocalRing B] [Nontrivial C]
    (hu : f.UnramCoord z) (ft : f.EssFiniteType)
    (he : p.comp a = p.comp b) (hab : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b :=
  hu.ext_jacobson ft (by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal (ker_ne_top _)) he hab hz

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

variable {B C : Type u} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
  {p : B →+* C}

omit [IsLocalRing B] in
lemma ptOs_map (r : X.Os x →+* B) :
    f.pt ((X.ptOs x).map r) = (S.ptOs (f x)).map (r.comp (f.mapOs x)) := by
  rw [pt_map, pt_ptOs, map_map]

lemma pt_ext_of_unramCoord_local (z : ι → X.Raw)
    (hf : (f.mapOs x).UnramCoord (fun i ↦ z i x))
    (ft : (f.mapOs x).EssFiniteType) [IsLocalHom p]
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) (hz : ∀ i, a.eval (z i) = b.eval (z i)) :
    a = b := by
  have hy : b.support = x := by rw [← support_map b p, ← hp, support_map, hx]
  apply eq_of_evalOs' _ _ x hx hy
  apply hf.ext_local (p := p) ft
  · apply ptOs_map_injective
    rw [← map_map, ptOs_map_evalOs', ← map_map, ptOs_map_evalOs', hp]
  · apply ptOs_map_injective
    rw [← ptOs_map, ptOs_map_evalOs', ← ptOs_map, ptOs_map_evalOs', he]
  · intro i
    simpa only [eval_def' a _ hx, eval_def' b _ hy] using hz i

lemma Chart.ext_local (z : ι → X.Raw) (hf : f.Chart x (fun i ↦ z i x))
    [IsLocalHom p]
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) (hz : ∀ i, a.eval (z i) = b.eval (z i)) :
    a = b :=
  pt_ext_of_unramCoord_local z hf.formal.unramCoord hf.fpAt.essFiniteType hx hp he hz

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Difference
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw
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

lemma FormalChart.partDeriv_coord [inst : DecidableEq ι] (h : f.FormalChart z) (i j : ι) :
    f.partDeriv z i (z j) = if i = j then 1 else 0 := by
  rw [partDeriv, OAI.dite_eq_left h]
  obtain rfl : inst = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim ..
  exact congrFun ((h.bijective_evalPi (RingHom.id A)).2
    (fun j ↦ @ite _ (i = j) (Classical.propDecidable _) 1 0)).choose_spec j

def partDir (f : R →+* A) (x : A →+* k) (z : ι → A) (i : ι) : f.Tangent x :=
  Tangent.map x (f.partDeriv z i)

lemma partDir_apply (x : A →+* k) (i : ι) (a : A) :
    f.partDir x z i a = x (f.partDeriv z i a) := rfl

lemma FormalChart.partDir_coord [DecidableEq ι] (h : f.FormalChart z) (x : A →+* k) (i j : ι) :
    f.partDir x z i (z j) = if i = j then 1 else 0 := by
  rw [partDir_apply, h.partDeriv_coord]
  split <;> simp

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

variable (f) (z : ι → X.Raw)

/-- Tangent along a coordinate direction (if `z` gives a chart). -/
def coordDir (p : X.pt A) (i : ι) : f.Tangent p :=
  (f.mapOs p.support).partDir p.evalOs (fun j ↦ z j p.support) i

variable {f}

namespace Chart

lemma coordDir_raw_coord [DecidableEq ι]
    (c : f.Chart p.support (fun i ↦ z i p.support)) (i j : ι) :
    (f.coordDir z p i).raw (z j) = if i = j then 1 else 0 :=
  c.formal.partDir_coord p.evalOs i j

end Chart

/-! ## Finite differences -/

open Scheme.pt

lemma Chart.eval_sub_mem (c : f.Chart x (fun i ↦ z i x))
    {B : Type u} [CommRing B] [IsLocalRing B] {r : A →+* B} [IsLocalHom r]
    {p q : X.pt A} (hx : p.support = x)
    (hr : p.map r = q.map r) (e : f.pt p = f.pt q) (g : X.Raw) :
    p.eval g - q.eval g ∈ Ideal.span (Set.range fun i ↦ p.eval (z i) - q.eval (z i)) := by
  let I := Ideal.span (Set.range fun i ↦ p.eval (z i) - q.eval (z i))
  have le : I ≤ RingHom.ker r := Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by
    apply RingHom.mem_ker.mpr
    rw [map_sub, ← eval_map, ← eval_map, hr, sub_self])
  let r' := Ideal.Quotient.lift I r (fun _ ha ↦ le ha)
  have := r'.domain_nontrivial
  let π := Ideal.Quotient.mk I
  have surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective π surj
  have := IsLocalRing.of_surjective π surj
  have : IsLocalHom r' := ⟨by
    rintro a ha
    obtain ⟨b, rfl⟩ := surj a
    exact (IsUnit.of_map r b ha).map π⟩
  have : p.map π = q.map π := c.ext_local (p := r') z
    ((support_map ..).trans hx) (by rw [Scheme.pt.map_map, Scheme.pt.map_map]; exact hr)
    (by rw [pt_map, pt_map, e]) fun i ↦ by
      rw [eval_map, eval_map]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
  apply Ideal.Quotient.eq.mp
  rw [← eval_map, ← eval_map, this]

variable {W : Scheme.{u}} {a b : W ⟶ X} {d : X ⟶ W}

lemma Chart.diff_mem (c : f.Chart x (fun i ↦ z i x))
    (e : a ≫ f = b ≫ f) (da : d ≫ a = 𝟙 X) (db : d ≫ b = 𝟙 X) (g : X.Raw) :
    a.rawMap g (d x) - b.rawMap g (d x) ∈
      Ideal.span (Set.range fun i ↦ a.rawMap (z i) (d x) - b.rawMap (z i) (d x)) := by
  simpa only [eval_pt, eval_ptOs] using
    c.eval_sub_mem z (p := a.pt (W.ptOs (d x))) (q := b.pt (W.ptOs (d x))) (r := d.mapOs x)
      (by rw [support_pt, support_ptOs, ← comp_apply, da]; rfl)
      (by rw [← pt_map, ← pt_map, ← pt_ptOs, ← pt_comp, ← pt_comp, da, db])
      (by rw [← pt_comp, ← pt_comp, e]) g

section fintype

variable [Fintype ι]

/-- Finite-difference identity at `y` expressing `g(a) - g(b)` as a linear
combination of the `zᵢ(a) - zᵢ(b)`. -/
def DifferenceAt (a b : W ⟶ X) (y : W) (z : ι → X.Raw) (g : X.Raw) (u : ι → W.Raw) : Prop :=
  a.rawMap g y - b.rawMap g y =
    ∑ i, (a.rawMap (z i) y - b.rawMap (z i) y) * u i y

lemma Chart.exists_difference (c : f.Chart x (fun i ↦ z i x))
    (e : a ≫ f = b ≫ f) (da : d ≫ a = 𝟙 X) (db : d ≫ b = 𝟙 X) (g : X.Raw) :
    ∃ u : ι → W.Raw, (∀ i, W.RegAt (d x) (u i)) ∧ DifferenceAt a b (d x) z g u := by
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun (W.Os (d x))).mp
    (c.diff_mem z e da db g)
  choose u hu eu using fun i ↦ W.exists_regAt (v i)
  refine ⟨u, hu, hv.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  rw [smul_eq_mul, mul_comm, eu]

end fintype

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_PeriodRelations_CompactSupports_Compactification
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.SFT.Hom.isClosedImmersion_from_base
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul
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

end AlgebraicGeometry.SFT
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Scheme_FunctionField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing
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


