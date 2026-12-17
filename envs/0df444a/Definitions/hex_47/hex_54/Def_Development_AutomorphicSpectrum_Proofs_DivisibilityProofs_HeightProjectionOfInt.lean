-- Prove2me | Definitions.hex_47.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HeightProjectionOfInt
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HeightProjectionOfInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T15:30:57.594783+00:00
-- url     : https://prove2.me/theorems/4754513d-88d7-5cbb-b722-5b7cbece85c6
-- title:
--   Height Projection Of Int
-- statement:
--   Definitions and structural lemmas for Height Projection Of Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/HeightProjectionOfInt.lean

import Mathlib
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_f6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CodimOneIntegralSubschemeDim
import Definitions.hex_c8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProductOfEach
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_84.hex_66.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_SheetUnsheet
import Definitions.hex_7c.hex_21.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Divisibility__PairingExists_c8dcba93bf06cf78
import Definitions.hex_a9.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsArithVarInt
import Definitions.hex_28.hex_00.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WZIsCInfStatement
import Definitions.hex_d7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ToZIsArithHeightIffStatement
import Definitions.hex_01.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ToZPullIsometricStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Points GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjSpace GlobalTheory.CompanionTheory.Ar.BaseZ GlobalTheory.CompanionTheory.Ar.BGS
namespace GlobalTheory.CompanionTheory.Ar.BaseZ
end GlobalTheory.CompanionTheory.Ar.BaseZ


