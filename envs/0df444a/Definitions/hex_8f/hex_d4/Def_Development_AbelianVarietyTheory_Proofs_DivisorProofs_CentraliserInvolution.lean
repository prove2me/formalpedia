-- Prove2me | Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentraliserInvolution
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentraliserInvolution
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:03:44.501204+00:00
-- url     : https://prove2.me/theorems/8fd454b5-2aa2-5268-b40e-c5d1e812e032
-- title:
--   Centraliser Involution
-- statement:
--   Definitions and structural lemmas for Centraliser Involution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentraliserInvolution.lean

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.CentConj
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.CentConj
namespace GlobalTheory.CentConj
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.CentConj


