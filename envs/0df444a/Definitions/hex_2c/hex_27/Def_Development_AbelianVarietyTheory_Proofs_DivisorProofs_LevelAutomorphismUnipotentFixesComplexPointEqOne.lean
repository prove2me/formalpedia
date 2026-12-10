-- Prove2me | Definitions.hex_2c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelAutomorphismUnipotentFixesComplexPointEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelAutomorphismUnipotentFixesComplexPointEqOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T15:14:05.459483+00:00
-- url     : https://prove2.me/theorems/2c2737bf-d572-5e35-96c9-6f9f2b3fa3d5
-- title:
--   Level Automorphism Unipotent Fixes Complex Point Eq One
-- statement:
--   Definitions and structural lemmas for Level Automorphism Unipotent Fixes Complex Point Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelAutomorphismUnipotentFixesComplexPointEqOne.lean

import Mathlib
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallTorsionSetForEndomorphismStatement
import Definitions.hex_a5.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureChangeFramedGeometricPointUnique
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_99.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteOrderLevelMoveUniversalSemiAbelianStatement
import Definitions.hex_f2.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCardQuotSmulTopLePowFinrankStatement
import Definitions.hex_8c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsometryTorsionEqLevelSmulStatement
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnipotentModIdealLiftLaInvStatement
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
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
noncomputable section
namespace GlobalTheory.UnipFree
end GlobalTheory.UnipFree


