-- Prove2me | Definitions.hex_62.hex_56.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_EventuallyMapMemMaximalCompactGL
-- name    : Development_AutomorphicArithmetic_UnitaryInvolutions_EventuallyMapMemMaximalCompactGL
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:17:19.894246+00:00
-- url     : https://prove2.me/theorems/6256ff91-d627-4a75-a2dd-3dbf1ce633bb
-- title:
--   Eventually Map Mem Maximal Compact GL
-- statement:
--   Definitions and structural lemmas for Eventually Map Mem Maximal Compact GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/EventuallyMapMemMaximalCompactGL.lean

import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct


