-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Yra3.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:33:20.453051+00:00
-- url     : https://prove2.me/submissions/f0019d90-54a9-435c-8495-7596df6c9e14

import Mathlib
import Definitions.hex_79.hex_e8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailTer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Yra3
theorem _root_.solution :
    ∀ {R L : Type} [inst : CommRing R] [inst_1 : CommRing L] (φ : R →+* L),
      (∀ (z : L), ∃ (a : R) (b : R), IsUnit ((φ : R → L) b) ∧ z * (φ : R → L) b = (φ : R → L) a) →
        ∀ (s : Finset L), ∃ (b : R), IsUnit ((φ : R → L) b) ∧ ∀ z ∈ s, z * (φ : R → L) b ∈ Set.range (⇑φ : R → L) := by
  intro R L _ _ φ h s
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert z s _ ih =>
    obtain ⟨b0, hb0, hs⟩ := ih
    obtain ⟨a, b, hb, hz⟩ := h z
    refine ⟨b0 * b, by rw [map_mul]; exact hb0.mul hb, ?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · refine ⟨a * b0, ?_⟩
      rw [map_mul, map_mul, ← hz]; ring
    · obtain ⟨c, hc⟩ := hs w hw
      refine ⟨c * b, ?_⟩
      rw [map_mul, map_mul, hc]; ring
end UpperTheory.Reformulated.B.Yra3
