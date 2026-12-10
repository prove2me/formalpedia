-- Prove2me | Definitions.hex_8c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsometryTorsionEqLevelSmulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsometryTorsionEqLevelSmulStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T12:07:53.919174+00:00
-- url     : https://prove2.me/theorems/8c25f57e-7098-57cd-af48-c3b83fa264f6
-- title:
--   Tate Isometry Torsion Eq Level Smul Statement
-- statement:
--   Definitions and structural lemmas for Tate Isometry Torsion Eq Level Smul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateIsometryTorsionEqLevelSmulStatement.lean

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsometryTorsionEqLevelSmul
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open GlobalTheory.LevDesc (move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep


