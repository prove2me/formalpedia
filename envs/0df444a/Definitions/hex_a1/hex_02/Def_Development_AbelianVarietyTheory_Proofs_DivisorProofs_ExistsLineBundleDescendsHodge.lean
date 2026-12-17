-- Prove2me | Definitions.hex_a1.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleDescendsHodge
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleDescendsHodge
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:53:22.66939+00:00
-- url     : https://prove2.me/theorems/a1029c52-6c25-573d-82b7-b4ee769449d0
-- title:
--   Exists Line Bundle Descends Hodge
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Descends Hodge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleDescendsHodge.lean

import Mathlib
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_f5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExOfHodgeWt
import Definitions.hex_db.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDivisorDetLieEigenpartsToroidalStatement
import Definitions.hex_d2.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactificationComponentIntegralSmoothProjectiv
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDeterminantLinearisationEquivariantPullbackStatement
import Definitions.hex_6b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeatLevelActionUnipotentStatement
import Definitions.hex_f6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestMore
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_1e.hex_c5.Thm_GlobalTheory_LevelUnique_move
import Theorems.hex_f6.hex_b8.Thm_GlobalTheory_ShFam_Descent_Chart_move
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HodgeLin
end GlobalTheory.HodgeLin


