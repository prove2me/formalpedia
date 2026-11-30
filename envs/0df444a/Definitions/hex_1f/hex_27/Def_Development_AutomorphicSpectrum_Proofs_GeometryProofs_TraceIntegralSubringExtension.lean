-- Prove2me | Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:20:34.159161+00:00
-- url     : https://prove2.me/theorems/1f278b85-45f2-4b67-af0f-2f255b824d50
-- title:
--   Trace Integral Subring Extension
-- statement:
--   Definitions and structural lemmas for Trace Integral Subring Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_TraceAeval_powMat_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
namespace GlobalTheory.CompanionTheory.TraceSpec
open GlobalTheory.TraceAeval (powMat powMat_map)
section AlgClosed
variable {C : Type*} [Field C] [IsAlgClosed C]
end AlgClosed
end GlobalTheory.CompanionTheory.TraceSpec


