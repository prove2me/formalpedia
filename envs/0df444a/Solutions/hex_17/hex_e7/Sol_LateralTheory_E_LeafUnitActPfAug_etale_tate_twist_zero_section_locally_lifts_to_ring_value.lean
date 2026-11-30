-- Prove2me | solution 1 for LateralTheory.E.LeafUnitActPfAug.etale_tate_twist_zero_section_locally_lifts_to_ring_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:59:03.159128+00:00
-- url     : https://prove2.me/submissions/5d4e330b-ecba-48dd-8c02-feaa22234d41

import Definitions.hex_1c.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPf
import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitActPfAug
open LateralTheory.E.CupProductRingLaws
namespace LateralTheory.E.LeafUnitActPfAug
theorem _root_.solution (q : ℕ) {U : Scheme.{0}} (a : Sec (tw q 0) U) :
    Loc U (fun V g => ∃ x : (twF q 0).obj Γ(V, ⊤), Sec.res g a = ofRings.sec (twF q 0) V x) := by
  refine ⟨_, Presheaf.imageSieve_mem Scheme.etaleTopology.{0}
    (toSheafify Scheme.etaleTopology.{0} (Scheme.Γ ⋙ twF q 0)) (U := op U) a, fun V g ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩
end LateralTheory.E.LeafUnitActPfAug
