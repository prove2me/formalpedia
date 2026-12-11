-- Prove2me | Definitions.hex_b4.hex_ab.Def_Development_WeilBound_CoreStatements_TorusUniformisation_SiegelCompactSupport_ExistsSabExtension
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_SiegelCompactSupport_ExistsSabExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:35:29.718897+00:00
-- url     : https://prove2.me/theorems/b4ab67ea-7d3e-598c-a048-4edb711b6ebd
-- title:
--   Exists Sab Extension
-- statement:
--   Definitions and structural lemmas for Exists Sab Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/SiegelCompactSupport/ExistsSabExtension.lean

import Mathlib
import Definitions.hex_98.hex_bd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_SiegelCompactSupport_SiegProperSt
import Definitions.hex_9f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSabExtension
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidifiedCubicalSymmetricExtensionNormalB
import Definitions.hex_40.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapIdOfCommonGeneric
import Definitions.hex_39.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStructureAndSymmetricOfCubeGenStatement
import Definitions.hex_64.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomExtensionSemiAbelianDiscreteValuationRingStatement
import Definitions.hex_6a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsPullCubicalId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.TripleExt
namespace PositivityTheory.Member.SiegelModularCharts.K6
end PositivityTheory.Member.SiegelModularCharts.K6
namespace PositivityTheory.Member.SiegelModularCharts
end PositivityTheory.Member.SiegelModularCharts


