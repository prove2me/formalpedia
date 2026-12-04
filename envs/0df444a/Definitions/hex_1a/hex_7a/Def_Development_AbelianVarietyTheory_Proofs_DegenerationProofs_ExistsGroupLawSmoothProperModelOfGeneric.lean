-- Prove2me | Definitions.hex_1a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGroupLawSmoothProperModelOfGeneric
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGroupLawSmoothProperModelOfGeneric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:02:20.064347+00:00
-- url     : https://prove2.me/theorems/1a7afbc9-d6fd-50b6-9aba-146595e442cc
-- title:
--   Exists Group Law Smooth Proper Model Of Generic
-- statement:
--   Definitions and structural lemmas for Exists Group Law Smooth Proper Model Of Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGroupLawSmoothProperModelOfGeneric.lean

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_1a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAbelianSchemeAway
import Theorems.hex_47.hex_4c.Thm_GlobalTheory_SpreadAb_grpObj_of_dominant
import Theorems.hex_cf.hex_ed.Thm_GlobalTheory_SpreadAb_isPullback_square

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.GenSpread
open SpreadAb (grpObj_of_dominant isPullback_square)
end GlobalTheory.GenSpread


