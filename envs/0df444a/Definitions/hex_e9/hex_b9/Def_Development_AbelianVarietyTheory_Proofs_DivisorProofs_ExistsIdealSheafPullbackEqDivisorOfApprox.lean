-- Prove2me | Definitions.hex_e9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafPullbackEqDivisorOfApprox
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafPullbackEqDivisorOfApprox
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:18:31.20465+00:00
-- url     : https://prove2.me/theorems/e9b98c70-2b3d-59bf-8d75-37b55e45d968
-- title:
--   Exists Ideal Sheaf Pullback Eq Divisor Of Approx
-- statement:
--   Definitions and structural lemmas for Exists Ideal Sheaf Pullback Eq Divisor Of Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealSheafPullbackEqDivisorOfApprox.lean

import Mathlib
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_c7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffectiveCartierIdealSheafLeOfClosedPointsStatement
import Definitions.hex_ec.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMapIdealSheafOfForallDivLocalEquationStatement
import Definitions.hex_f1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEquationMemComapMapIdealSheafNearPointStatement
import Definitions.hex_cf.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpreadRegularDivLocalEquationsProperFibreStatement
import Definitions.hex_3b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratesOfCloseLocalEquationClassicalPointStatement
import Definitions.hex_61.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChevalleyCorrectionOverProperFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.ZH GlobalTheory.Poinc
open GlobalTheory.SiegelTor
namespace GlobalTheory.Poinc
end GlobalTheory.Poinc


