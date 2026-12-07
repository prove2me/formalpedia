-- Prove2me | solution 1 for GlobalTheory.HkIntegral.HkOver.up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:23:26.99952+00:00
-- url     : https://prove2.me/submissions/ee0280f9-7d61-45b2-82d9-d57f81dfb194

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameChangeIntegralInvertibleMatrix
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegrality
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_61.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsCdvrFiniteExtension
import Definitions.hex_2b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralFramedPointBaseChangeStable
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsExtensionAllModelsUniformized
import Definitions.hex_5e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularReframeCompBaseChangeBorel
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_c3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralIff
import Definitions.hex_8e.hex_c9.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_VVAlgebraMapNonneg
import Definitions.hex_3b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonalityStatement
import Definitions.hex_52.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralScalarOfPulledBackGeneratorExtendsModelStatement
import Definitions.hex_64.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModuliPointIntegralFrameAfterFiniteExtensionStatement
import Definitions.hex_60.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieLatticeOntoStatement
import Definitions.hex_71.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaTraceBaseChangeIffStatement
import Definitions.hex_40.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumSymmetricTranslatesThetaPullbackExtendsStatement
import Definitions.hex_af.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsExtPairStatement
import Definitions.hex_03.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearHeckeIsogenyInverseUpToPSqStatement
import Definitions.hex_78.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChangeStatement
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceIsTranslSumStatement
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FibreIsogenyPairDefinedOverFiniteSubextensionStatement
import Definitions.hex_f0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFibreMapBaseChangeAndIsogenyPairIffStatement
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAndIntegralStatement
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFrameExtensionOfRankZeroSignatureStatement
import Definitions.hex_1b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieImageCompatibleWithBaseChangeStatement
import Definitions.hex_ac.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsProperModelOfExtendsFibreIsogenyStatement
import Definitions.hex_02.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FramedPointDescendsFiniteSubextensionStatement
import Definitions.hex_bc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodReductionStableValuationRingExtensionStatement
import Definitions.hex_f4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnitNatCastUp
import Theorems.hex_6a.hex_7f.Thm_GlobalTheory_HkIntegral_hkWith_iff
import Theorems.hex_df.hex_c4.Thm_GlobalTheory_HkIntegral_allRat_up
import Theorems.hex_f8.hex_66.Thm_GlobalTheory_T_exists_fibreMap_baseChange_and_isogenyPair_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HkIntegral
open GlobalTheory.FlagTan GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot39
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.HkIntegral
namespace HkOver
theorem _root_.solution {K L : Type} [Field K] [Field L] [Algebra c.F K] [Algebra c.F L] (φ : K →ₐ[c.F] L) {p : ℕ}
    (hp : 0 < p) {y z : FrPt Xo c K} {y' z' : FrPt Xo c L} (hy : FrMap φ y y') (hz : FrMap φ z z')
    (h : HkOver p y z) : HkOver p y' z' := by
  obtain ⟨h₁, h₂, f, f', h⟩ := h
  obtain ⟨g, hg⟩ := (GlobalTheory.T.exists_fibreMap_baseChange_and_isogenyPair_iff E H Dw l Xo K L φ.toRingHom y.x z.x y'.x z'.x).1 hy.1 hz.1 f
  obtain ⟨g', hg'⟩ := (GlobalTheory.T.exists_fibreMap_baseChange_and_isogenyPair_iff E H Dw l Xo K L φ.toRingHom z.x y.x z'.x y'.x).1 hz.1 hy.1 f'
  exact ⟨allRat_up _ (pow_pos hp _) hy.1 h₁, allRat_up _ (pow_pos hp _) hz.1 h₂, g, g',
    (hkWith_iff φ hp hy hz hg hg' h₁).1 h⟩
end HkOver
end GlobalTheory.HkIntegral
