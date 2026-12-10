-- Prove2me | Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnipotentModIdealLiftLaInvStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnipotentModIdealLiftLaInvStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T13:08:01.196418+00:00
-- url     : https://prove2.me/theorems/aee2d155-b268-510d-a56c-ef87f63148f9
-- title:
--   Is Unipotent Mod Ideal Lift La Inv Statement
-- statement:
--   Definitions and structural lemmas for Is Unipotent Mod Ideal Lift La Inv Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnipotentModIdealLiftLaInvStatement.lean

import Mathlib
import Definitions.hex_7e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnipotentModIdealLiftLaInv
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


