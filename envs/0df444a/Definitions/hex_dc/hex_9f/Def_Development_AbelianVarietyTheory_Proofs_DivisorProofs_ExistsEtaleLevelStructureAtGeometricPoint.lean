-- Prove2me | Definitions.hex_dc.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleLevelStructureAtGeometricPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleLevelStructureAtGeometricPoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T04:41:52.552809+00:00
-- url     : https://prove2.me/theorems/dc9ffb95-3056-54ce-9ed5-01e674e8c6e4
-- title:
--   Exists Etale Level Structure At Geometric Point
-- statement:
--   Definitions and structural lemmas for Exists Etale Level Structure At Geometric Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleLevelStructureAtGeometricPoint.lean

import Mathlib
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_14.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMoritaLatticeQuotientTorsionStatement
import Definitions.hex_fd.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointsAdditiveParametrizationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
noncomputable section
namespace GlobalTheory.UPel.HT.EtLev
end GlobalTheory.UPel.HT.EtLev


