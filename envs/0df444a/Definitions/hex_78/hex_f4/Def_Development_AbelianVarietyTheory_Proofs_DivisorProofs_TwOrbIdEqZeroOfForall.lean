-- Prove2me | Definitions.hex_78.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbIdEqZeroOfForall
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbIdEqZeroOfForall
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T14:03:51.690789+00:00
-- url     : https://prove2.me/theorems/78f407ae-bfbe-5391-af05-1d700b482d23
-- title:
--   Tw Orb Id Eq Zero Of Forall
-- statement:
--   Definitions and structural lemmas for Tw Orb Id Eq Zero Of Forall, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwOrbIdEqZeroOfForall.lean

import Mathlib
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroOfTwOrbNeZero
import Theorems.hex_61.hex_94.Thm_GlobalTheory_BCT_exists_ne_zero_of_twOrb_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.DZA.OrbSupp
open GlobalTheory.BCT
variable {G : Type} [Group G] [TopologicalSpace G]
example (θ : G →* G) (K : Subgroup G) (δ : G) (f : G → ℂ) (h : twOrb θ K δ f ≠ 0) :
    ∃ x, f (x⁻¹ * δ * θ x) ≠ 0 := exists_ne_zero_of_twOrb_ne_zero θ K δ f h
end GlobalTheory.DZA.OrbSupp


