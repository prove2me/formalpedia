-- Prove2me | Definitions.hex_45.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorusCharacterRestrictionCommutesRingActionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorusCharacterRestrictionCommutesRingActionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:03:14.19441+00:00
-- url     : https://prove2.me/theorems/45028ac3-c69b-563b-b569-d4bea88279b1
-- title:
--   Torus Character Restriction Commutes Ring Action Statement
-- statement:
--   Definitions and structural lemmas for Torus Character Restriction Commutes Ring Action Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorusCharacterRestrictionCommutesRingActionStatement.lean

import Mathlib
import Definitions.hex_14.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorusCharacterRestrictionCommutesRingAction
import Mathlib
import Definitions.hex_ee.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyTorusExtensionOfIsAlgClosed
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj


