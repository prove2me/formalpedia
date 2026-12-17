-- Prove2me | Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMono
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMono
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:04:30.682427+00:00
-- url     : https://prove2.me/theorems/05660ef0-e92f-5e12-a933-01b2355502ea
-- title:
--   Presentation Map Mono
-- statement:
--   Definitions and structural lemmas for Presentation Map Mono, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PresentationMapMono.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.QCoh GlobalTheory.VB GlobalTheory.MixedLocalChains
namespace GlobalTheory.MixedLocalChains
end GlobalTheory.MixedLocalChains


