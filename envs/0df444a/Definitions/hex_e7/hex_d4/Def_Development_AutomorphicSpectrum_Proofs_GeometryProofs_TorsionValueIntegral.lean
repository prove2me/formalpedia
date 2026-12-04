-- Prove2me | Definitions.hex_e7.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueIntegral
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueIntegral
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T09:51:48.73079+00:00
-- url     : https://prove2.me/theorems/e7d4367a-05f8-5db6-a6f3-e0a150e152fe
-- title:
--   Torsion Value Integral
-- statement:
--   Definitions and structural lemmas for Torsion Value Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorsionValueIntegral.lean

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_65.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsWeightZeroSectionUnitIntegralTorsionPoint
import Definitions.hex_96.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisAtTraitVsGenericBasis
import Definitions.hex_ed.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsLocalExtension
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_6c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorsClosed
import Definitions.hex_d4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCompleteDVRCompletionIntegralIff
import Definitions.hex_ae.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsTorsFrameOfSymLift
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_ee.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalisedMulPullIsoOrigin
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_d2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelTraitExtensionPolarisedFlatBundleIso
import Definitions.hex_96.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniformisedChartAfterValuationRingExt
import Definitions.hex_5d.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.Sl.IntTors
open GlobalTheory.TorsFrame
end GlobalTheory.CompanionTheory.Ar.Sl.IntTors
namespace GlobalTheory.CompanionTheory.Ar.Sl.IntTors
open GlobalTheory.UT.CoefBasic GlobalTheory.ZH GlobalTheory.ZH.SecValue
end GlobalTheory.CompanionTheory.Ar.Sl.IntTors
namespace GlobalTheory.CompanionTheory.Ar.Sl.IntTors
end GlobalTheory.CompanionTheory.Ar.Sl.IntTors
namespace GlobalTheory.CompanionTheory.Ar.Sl.IntTors
open GlobalTheory.TranslMove GlobalTheory.ZH GlobalTheory.UT GlobalTheory.UT.CoefBasic
end GlobalTheory.CompanionTheory.Ar.Sl.IntTors
namespace GlobalTheory.CompanionTheory.Ar.Sl.IntTors
end GlobalTheory.CompanionTheory.Ar.Sl.IntTors
namespace GlobalTheory.CompanionTheory.Ar.Sl.IntTors
open IsLocalRing GlobalTheory.UT GlobalTheory.LN GlobalTheory.OneBasis
end GlobalTheory.CompanionTheory.Ar.Sl.IntTors
namespace GlobalTheory.CompanionTheory.Ar.Sl.IntTors
open IsLocalRing GlobalTheory.UT GlobalTheory.LN GlobalTheory.OneBasis IsDedekindDomain Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.CompanionTheory.Ar.Sl.IntTors
namespace GlobalTheory.CompanionTheory.Ar.Sl.IntTors
end GlobalTheory.CompanionTheory.Ar.Sl.IntTors
namespace GlobalTheory.CompanionTheory.Ar.Sl.IntTors
open IsLocalRing GlobalTheory.UT GlobalTheory.LN GlobalTheory.OneBasis IsDedekindDomain Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.CompanionTheory.Ar.Sl.IntTors


