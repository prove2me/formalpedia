-- Prove2me | Definitions.hex_99.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteOrderLevelMoveUniversalSemiAbelianStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteOrderLevelMoveUniversalSemiAbelianStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T12:54:16.716757+00:00
-- url     : https://prove2.me/theorems/99de2b6a-9dc7-5b60-9acf-13abef9671c3
-- title:
--   Exists Finite Order Level Move Universal Semi Abelian Statement
-- statement:
--   Definitions and structural lemmas for Exists Finite Order Level Move Universal Semi Abelian Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteOrderLevelMoveUniversalSemiAbelianStatement.lean

import Mathlib
import Definitions.hex_85.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteOrderLevelMoveUniversalSemiAbelian
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_6a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculusStatement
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


