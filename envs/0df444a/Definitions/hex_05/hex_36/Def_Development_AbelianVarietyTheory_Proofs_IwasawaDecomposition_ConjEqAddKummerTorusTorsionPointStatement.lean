-- Prove2me | Definitions.hex_05.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjEqAddKummerTorusTorsionPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjEqAddKummerTorusTorsionPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:56:02.359432+00:00
-- url     : https://prove2.me/theorems/0536bbfd-0c53-5882-8c00-f38e54a67fcf
-- title:
--   Conj Eq Add Kummer Torus Torsion Point Statement
-- statement:
--   Definitions and structural lemmas for Conj Eq Add Kummer Torus Torsion Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConjEqAddKummerTorusTorsionPointStatement.lean

import Mathlib
import Definitions.hex_84.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjEqAddKummerTorusTorsionPoint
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


