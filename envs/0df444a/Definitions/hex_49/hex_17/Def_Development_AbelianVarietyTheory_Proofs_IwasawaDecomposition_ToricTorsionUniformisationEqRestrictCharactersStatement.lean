-- Prove2me | Definitions.hex_49.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricTorsionUniformisationEqRestrictCharactersStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricTorsionUniformisationEqRestrictCharactersStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:33.27664+00:00
-- url     : https://prove2.me/theorems/49175ff0-8a39-5c53-827e-7cacf5bc10af
-- title:
--   Toric Torsion Uniformisation Eq Restrict Characters Statement
-- statement:
--   Definitions and structural lemmas for Toric Torsion Uniformisation Eq Restrict Characters Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ToricTorsionUniformisationEqRestrictCharactersStatement.lean

import Mathlib
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricTorsionUniformisationEqRestrictCharacters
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


