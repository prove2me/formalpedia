-- Prove2me | Definitions.hex_be.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpreadOfPullbacks
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpreadOfPullbacks
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:45:31.258882+00:00
-- url     : https://prove2.me/theorems/be5cc1bd-6d07-5386-a8d6-904cbe4c6f9b
-- title:
--   Exists Spread Of Pullbacks
-- statement:
--   Definitions and structural lemmas for Exists Spread Of Pullbacks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpreadOfPullbacks.lean

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_c4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationAwayInjectiveAtPrimeOfDvdStatement
import Definitions.hex_67.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsetMemRangeLocalizationAwayOfDvdStatement
import Definitions.hex_3f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationAwayRangeLeOfDvdOfCompStatement
import Definitions.hex_58.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPullbackSpreadsToIntermediateSubringStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
namespace GlobalTheory.SiegelSpreadLocal
end GlobalTheory.SiegelSpreadLocal


