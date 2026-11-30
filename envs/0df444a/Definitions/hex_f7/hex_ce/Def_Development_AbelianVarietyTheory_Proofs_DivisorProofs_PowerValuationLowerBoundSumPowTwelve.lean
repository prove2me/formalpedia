-- Prove2me | Definitions.hex_f7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerValuationLowerBoundSumPowTwelve
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerValuationLowerBoundSumPowTwelve
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T23:30:34.343329+00:00
-- url     : https://prove2.me/theorems/f7ce9cd9-ade1-51f2-8a4c-9b7dd1f89b47
-- title:
--   Power Valuation Lower Bound Sum Pow Twelve
-- statement:
--   Definitions and structural lemmas for Power Valuation Lower Bound Sum Pow Twelve, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerValuationLowerBoundSumPowTwelve.lean

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
noncomputable section
namespace GlobalTheory.LatValSum
local notation "K" => algebraicClosure ℚ ℂ
end GlobalTheory.LatValSum


