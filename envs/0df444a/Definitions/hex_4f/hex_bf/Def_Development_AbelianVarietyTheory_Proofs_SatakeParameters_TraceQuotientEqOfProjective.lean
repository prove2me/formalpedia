-- Prove2me | Definitions.hex_4f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceQuotientEqOfProjective
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceQuotientEqOfProjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:35:11.287954+00:00
-- url     : https://prove2.me/theorems/4fbf2fcb-cb72-4c9e-a878-0e2641c57deb
-- title:
--   Trace Quotient Eq Of Projective
-- statement:
--   Definitions and structural lemmas for Trace Quotient Eq Of Projective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceQuotientEqOfProjective.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory
open IsLocalRing Module nonZeroDivisors IsLocalization.AtPrime
attribute [local instance] Ideal.Quotient.field
end GlobalTheory


