-- Prove2me | Definitions.hex_31.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionsFlatAgree
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionsFlatAgree
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T07:17:30.836097+00:00
-- url     : https://prove2.me/theorems/31999163-a1e7-50f6-a5c5-19bd23a3e1ab
-- title:
--   Frame Functions Flat Agree
-- statement:
--   Definitions and structural lemmas for Frame Functions Flat Agree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameFunctionsFlatAgree.lean

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_25.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitWedge
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_84.hex_ae.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieMultIffExistsFrame
import Definitions.hex_52.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenProjectorFieldEmbeddingStatement
import Definitions.hex_bc.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniversalLieModelPullbackStatement
import Definitions.hex_32.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelActionSpecializeStatement
import Definitions.hex_91.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineGeneratorGeometricStatement
import Definitions.hex_d5.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsAtFieldPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.RepScalar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
end GlobalTheory.CompanionTheory.Ar.Flat.RepScalar
namespace GlobalTheory.CompanionTheory.Ar.Flat
open RepScalar
end GlobalTheory.CompanionTheory.Ar.Flat


