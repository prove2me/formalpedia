-- Prove2me | solution 1 for LateralTheory.E.LeafActSheafPf.good_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:09:34.519137+00:00
-- url     : https://prove2.me/submissions/cb607c17-edb5-496b-abac-37a9b55aee68

import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
import Definitions.hex_5c.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf
import Theorems.hex_17.hex_e7.Thm_LateralTheory_E_LeafUnitActPfAug_etale_tate_twist_zero_section_locally_lifts_to_ring_value
import Theorems.hex_2a.hex_17.Thm_LateralTheory_E_LeafUnitPairPf_sec_eq_of_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafActSheafPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafUnitActPfAug LateralTheory.E.LeafUnitPairPf LateralTheory.E.LeafUnitActPf
variable {q : ℕ}
namespace LateralTheory.E.LeafActSheafPf
theorem _root_.solution (F : Shv (ZMod q)) {U : Scheme.{0}} (a : Sec (tw q 0) U) (b t₁ t₂ : Sec F U)
    (h₁ : Good F a b t₁) (h₂ : Good F a b t₂) : t₁ = t₂ := by
  obtain ⟨S, hS, hP⟩ := etale_tate_twist_zero_section_locally_lifts_to_ring_value q a
  refine sec_eq_of_loc F t₁ t₂ ⟨S, hS, fun V g hg => ?_⟩
  obtain ⟨x, hx⟩ := hP V g hg
  rw [h₁ V g x hx, h₂ V g x hx]
end LateralTheory.E.LeafActSheafPf
