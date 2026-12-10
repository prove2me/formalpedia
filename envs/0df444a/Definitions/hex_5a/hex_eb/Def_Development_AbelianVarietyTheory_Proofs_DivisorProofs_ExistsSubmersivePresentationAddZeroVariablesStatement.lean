-- Prove2me | Definitions.hex_5a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubmersivePresentationAddZeroVariablesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubmersivePresentationAddZeroVariablesStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T09:40:18.034522+00:00
-- url     : https://prove2.me/theorems/5aeb31a6-f8b4-5bb7-99b8-74d8e2cbb349
-- title:
--   Exists Submersive Presentation Add Zero Variables Statement
-- statement:
--   Definitions and structural lemmas for Exists Submersive Presentation Add Zero Variables Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubmersivePresentationAddZeroVariablesStatement.lean

import Mathlib
import Definitions.hex_cd.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubmersivePresentationAddZeroVariables
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsPatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


