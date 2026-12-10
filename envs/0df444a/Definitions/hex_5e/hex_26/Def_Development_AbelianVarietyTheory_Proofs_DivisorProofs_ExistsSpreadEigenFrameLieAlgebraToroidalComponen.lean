-- Prove2me | Definitions.hex_5e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpreadEigenFrameLieAlgebraToroidalComponen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpreadEigenFrameLieAlgebraToroidalComponen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T12:44:37.347536+00:00
-- url     : https://prove2.me/theorems/5e26c0bc-c806-5f32-a111-2683c2ac3e97
-- title:
--   Exists Spread Eigen Frame Lie Algebra Toroidal Componen
-- statement:
--   Definitions and structural lemmas for Exists Spread Eigen Frame Lie Algebra Toroidal Componen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpreadEigenFrameLieAlgebraToroidalComponen.lean

import Mathlib
import Definitions.hex_0d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPairDForm
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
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
namespace GlobalTheory.LogKSDiv.SpreadFrame
open scoped Matrix
end GlobalTheory.LogKSDiv.SpreadFrame
namespace GlobalTheory.LogKSDiv.SpreadFrame
end GlobalTheory.LogKSDiv.SpreadFrame
section Spread
attribute [local instance] Over.cartesianMonoidalCategory
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
end Spread


