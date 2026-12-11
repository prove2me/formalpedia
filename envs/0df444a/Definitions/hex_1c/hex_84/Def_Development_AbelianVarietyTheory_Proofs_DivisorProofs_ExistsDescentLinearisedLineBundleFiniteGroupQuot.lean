-- Prove2me | Definitions.hex_1c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentLinearisedLineBundleFiniteGroupQuot
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentLinearisedLineBundleFiniteGroupQuot
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T22:01:30.313552+00:00
-- url     : https://prove2.me/theorems/1c84984b-8851-5ff8-aa48-37771af08d7a
-- title:
--   Exists Descent Linearised Line Bundle Finite Group Quot
-- statement:
--   Definitions and structural lemmas for Exists Descent Linearised Line Bundle Finite Group Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescentLinearisedLineBundleFiniteGroupQuot.lean

import Mathlib
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_9b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitOfCocycleRightActionCharZeroStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromSpecResidueFieldCompAutEqOfFixesStatement
import Definitions.hex_b6.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantLocalEquationCartierFiniteQuotienStatement
import Definitions.hex_25.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFunctionFieldMapEqOfGroupInvariantStatement
import Definitions.hex_d6.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFunctionUnitAtPointOfFibreQuotientStatement
import Definitions.hex_f7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDivisorGroupQuotientDescentStatement
import Definitions.hex_27.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardPullbackCartierDivisorBundleEqStatement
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
set_option autoImplicit false
noncomputable section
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
namespace GlobalTheory.QuotDescent
end GlobalTheory.QuotDescent


