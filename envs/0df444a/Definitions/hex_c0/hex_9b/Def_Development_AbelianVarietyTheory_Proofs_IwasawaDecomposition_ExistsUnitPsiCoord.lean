-- Prove2me | Definitions.hex_c0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitPsiCoord
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitPsiCoord
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T15:43:14.06871+00:00
-- url     : https://prove2.me/theorems/c09be12d-b5c8-5a71-9c45-ca699bc7265a
-- title:
--   Exists Unit Psi Coord
-- statement:
--   Definitions and structural lemmas for Exists Unit Psi Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitPsiCoord.lean

import Mathlib
import Definitions.hex_8c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyMultiWitOfArcWit
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_8a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcWitPsiOnBasicOpen
import Definitions.hex_d7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ArcClauseOfNotFrac
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LocM.FJ
open GlobalTheory.Toroidal
open GlobalTheory.ArcQ (Wit LieImg)
open Formalism.MainNotions.DIV.Cons (intO)
noncomputable section
namespace GlobalTheory.LocM.FJ.MultiData
end GlobalTheory.LocM.FJ.MultiData
namespace GlobalTheory.LocM.FJ.MultiData
end GlobalTheory.LocM.FJ.MultiData


