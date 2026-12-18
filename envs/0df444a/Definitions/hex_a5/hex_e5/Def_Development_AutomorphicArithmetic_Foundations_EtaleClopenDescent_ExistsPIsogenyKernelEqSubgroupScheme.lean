-- Prove2me | Definitions.hex_a5.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsPIsogenyKernelEqSubgroupScheme
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsPIsogenyKernelEqSubgroupScheme
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T10:57:49.333604+00:00
-- url     : https://prove2.me/theorems/a5e54a57-c97f-5b22-8c76-edb9058003a5
-- title:
--   Exists PIsogeny Kernel Eq Subgroup Scheme
-- statement:
--   Definitions and structural lemmas for Exists PIsogeny Kernel Eq Subgroup Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ExistsPIsogenyKernelEqSubgroupScheme.lean

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsStableFlag
import Definitions.hex_af.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTypeTjIsogeniesRepresentableStatement
import Definitions.hex_e8.hex_88.Def_Development_AutomorphicArithmetic_SpecialMaps_QuotObjDefs
import Definitions.hex_3f.hex_36.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsNoetherianBaseLink
import Definitions.hex_fb.hex_8f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsClopenSubgroupLocus
import Definitions.hex_0b.hex_19.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsSectionOfEtaleClopenGeomPointUnique
import Definitions.hex_dd.hex_ca.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsIsPIsogIsTjOfSectionRepData
import Definitions.hex_7f.hex_7e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepDataGeometricPointsOfSubData
import Definitions.hex_db.hex_67.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SubDataPointsCorrespondRepData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.IwLevel
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
namespace UpperTheory.QO
end UpperTheory.QO


