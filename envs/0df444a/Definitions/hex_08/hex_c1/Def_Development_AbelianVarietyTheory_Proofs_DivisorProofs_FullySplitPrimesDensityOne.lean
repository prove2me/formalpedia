-- Prove2me | Definitions.hex_08.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:04:39.230214+00:00
-- url     : https://prove2.me/theorems/08c17e98-5be2-5758-b768-91561fbecb81
-- title:
--   Fully Split Primes Density One
-- statement:
--   Definitions and structural lemmas for Fully Split Primes Density One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullySplitPrimesDensityOne.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
namespace GlobalTheory.DensitySplit
open Filter Topology Set GroundTheory.Global
end GlobalTheory.DensitySplit


