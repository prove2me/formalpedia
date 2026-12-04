-- Prove2me | solution 1 for GlobalTheory.DZA.OrbSupp.twOrb_eq_zero_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:46:58.942994+00:00
-- url     : https://prove2.me/submissions/263ba32c-9c2f-4791-b243-e7dd5ceb22b6

import Mathlib
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroOfTwOrbNeZero
import Definitions.hex_78.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbIdEqZeroOfForall
import Theorems.hex_f3.hex_9c.Thm_GlobalTheory_DZA_OrbSupp_exists_twConj_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DZA GlobalTheory.DZA.OrbSupp
open GlobalTheory.BCT
variable {G : Type} [Group G] [TopologicalSpace G]
namespace GlobalTheory.DZA.OrbSupp
theorem _root_.solution (θ : G →* G) (K : Subgroup G) (δ : G) (f : G → ℂ)
    (h : ∀ x, f (x⁻¹ * δ * θ x) = 0) : twOrb θ K δ f = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := exists_twConj_ne_zero θ K δ f hne
  exact hx (h x)
end GlobalTheory.DZA.OrbSupp
