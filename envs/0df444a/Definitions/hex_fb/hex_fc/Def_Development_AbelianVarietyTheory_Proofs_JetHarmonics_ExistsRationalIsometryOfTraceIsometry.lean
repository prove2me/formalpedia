-- Prove2me | Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRationalIsometryOfTraceIsometry
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRationalIsometryOfTraceIsometry
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:22:08.139632+00:00
-- url     : https://prove2.me/theorems/fbfc4be5-f416-4865-8195-83a0a6446b4d
-- title:
--   Exists Rational Isometry Of Trace Isometry
-- statement:
--   Definitions and structural lemmas for Exists Rational Isometry Of Trace Isometry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsRationalIsometryOfTraceIsometry.lean

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_cb.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLevelBlockOfEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix
namespace GlobalTheory.TraceIsometry
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.TraceIsometry


