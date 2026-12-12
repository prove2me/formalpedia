-- Prove2me | Definitions.hex_94.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveRat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveRat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:28:24.437025+00:00
-- url     : https://prove2.me/theorems/941ef3cb-3ddc-5ebf-bef0-4a8d67939d04
-- title:
--   Exists Primitive Rat
-- statement:
--   Definitions and structural lemmas for Exists Primitive Rat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveRat.lean

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_51.hex_63.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModLatTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal UpperHalfPlane ReciprocityTheory.ChartRestriction.L1
open scoped UpperHalfPlane
namespace GlobalTheory.IdealTheta
end GlobalTheory.IdealTheta


