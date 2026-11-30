-- Prove2me | Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceRMulPowEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceRMulPowEqZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-24T11:12:13.127989+00:00
-- url     : https://prove2.me/theorems/73ef26b9-3bf5-44a8-8f76-161ddfb38151
-- title:
--   Trace RMul Pow Eq Zero
-- statement:
--   Definitions and structural lemmas for Trace RMul Pow Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceRMulPowEqZero.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.TraceExpSmul
open Finset
variable {K : Type*} {n : Type*} [Field K] [Fintype n] [DecidableEq n]
end GlobalTheory.TraceExpSmul


