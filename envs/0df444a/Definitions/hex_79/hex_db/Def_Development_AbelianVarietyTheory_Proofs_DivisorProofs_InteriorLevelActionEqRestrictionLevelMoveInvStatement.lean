-- Prove2me | Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InteriorLevelActionEqRestrictionLevelMoveInvStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InteriorLevelActionEqRestrictionLevelMoveInvStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T16:58:50.400954+00:00
-- url     : https://prove2.me/theorems/79dba0e1-085d-5145-8b3d-3505324ba652
-- title:
--   Interior Level Action Eq Restriction Level Move Inv Statement
-- statement:
--   Definitions and structural lemmas for Interior Level Action Eq Restriction Level Move Inv Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InteriorLevelActionEqRestrictionLevelMoveInvStatement.lean

import Mathlib
import Definitions.hex_59.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InteriorLevelActionEqRestrictionLevelMoveInv
import Mathlib
import Definitions.hex_16.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjPullG
import Definitions.hex_70.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentStabilizerActsByLevelChange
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
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep


