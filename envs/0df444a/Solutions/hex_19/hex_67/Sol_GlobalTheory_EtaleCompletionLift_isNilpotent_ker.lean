-- Prove2me | solution 1 for GlobalTheory.EtaleCompletionLift.isNilpotent_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:16:13.368898+00:00
-- url     : https://prove2.me/submissions/fafb957e-a8b8-43c5-99a1-3c9649230168

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.EtaleCompletionLift
namespace GlobalTheory.EtaleCompletionLift
theorem _root_.solution {E C : Type} [CommRing E] [CommRing C] {I : Ideal E} {v : E →+* C} (hv : RingHom.ker v = I)
    (n : ℕ) (w : E ⧸ I ^ (n + 1) →+* C) (hw : ∀ x, w (Ideal.Quotient.mk _ x) = v x) :
    IsNilpotent (RingHom.ker w) := by
  have : RingHom.ker w ≤ I.map (Ideal.Quotient.mk (I ^ (n + 1))) := fun x hx => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Ideal.mem_map_of_mem _ ?_
    rw [← hv, RingHom.mem_ker, ← hw]
    exact hx
  refine ⟨n + 1, le_bot_iff.1 ((Ideal.pow_right_mono this _).trans ?_)⟩
  rw [← Ideal.map_pow, Ideal.map_quotient_self]
end GlobalTheory.EtaleCompletionLift
