-- Prove2me | Definitions.hex_92.hex_14.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainShortExactSequenceHolds
-- name    : Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainShortExactSequenceHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:00.42773+00:00
-- url     : https://prove2.me/theorems/92141d49-d8cc-57a6-9f33-ef17ee50367a
-- title:
--   Etale Simplicial Cochain Short Exact Sequence Holds
-- statement:
--   Definitions and structural lemmas for Etale Simplicial Cochain Short Exact Sequence Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialCochainShortExactSequenceHolds.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_a4.hex_80.Def_Development_EtaleCohomology_TateTwists_EtaleCochainsInjectiveShortExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC


