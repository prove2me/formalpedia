-- Prove2me | solution 1 for UpperTheory.Reformulated.B.ContinuousHomomorphism.cont_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:35:58.670748+00:00
-- url     : https://prove2.me/submissions/7bbd22d4-283d-4786-a437-29ef40091f29

import Mathlib
import Definitions.hex_6c.hex_4b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ContinuousHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.ContinuousHomomorphism
theorem _root_.solution :
    ∀ {Γ M : Type} [inst : Group Γ]
    [inst_1 : TopologicalSpace Γ] [ContinuousInv Γ] [inst_3 : Monoid M] [inst_4 : TopologicalSpace M] (f : Γ →* Mˣ),
    (Continuous fun (g : Γ) ↦ (↑((f : Γ → Mˣ) g) : M)) → Continuous (⇑f : Γ → Mˣ) := by
  intro Γ M _ _ _ _ _ f h
  refine Units.continuous_iff.2 ⟨h, ?_⟩
  refine (h.comp continuous_inv).congr fun g => ?_
  simp only [Function.comp_apply, map_inv]
end UpperTheory.Reformulated.B.ContinuousHomomorphism
