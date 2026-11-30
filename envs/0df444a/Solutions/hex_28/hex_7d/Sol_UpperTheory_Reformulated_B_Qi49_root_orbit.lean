-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Qi49.root_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:33:38.154607+00:00
-- url     : https://prove2.me/submissions/f8732a92-700a-433d-baff-b94c0bf9bed4

import Mathlib
import Definitions.hex_14.hex_2f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RootOrbit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qi49
theorem _root_.solution :
    ∀ {A B G Ω : Type} [inst : CommRing A]
    [inst_1 : CommRing B] [inst_2 : Algebra A B] [inst_3 : Group G] [Finite G] [inst_5 : MulSemiringAction G B]
    [SMulCommClass G A B] [Algebra.IsInvariant A B G] [inst_8 : Field Ω] (φ ψ : B →+* Ω),
    φ.comp (Algebra.algebraMap A B) = ψ.comp (Algebra.algebraMap A B) →
      ∀ (b : B), ∃ (g : G), (ψ : B → Ω) b = (φ : B → Ω) (g • b) := by
  intro A B G Ω _ _ _ _ _ _ _ _ _ φ ψ h b
  classical
  cases nonempty_fintype G
  obtain ⟨p, hp⟩ := (Polynomial.mem_lifts _).1 (Algebra.IsInvariant.charpoly_mem_lifts A B G b)
  have hmap : (MulSemiringAction.charpoly G b).map φ = (MulSemiringAction.charpoly G b).map ψ := by
    rw [← hp, Polynomial.map_map, Polynomial.map_map, h]
  have hroot : ((MulSemiringAction.charpoly G b).map ψ).eval (ψ b) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, MulSemiringAction.eval_charpoly, map_zero]
  rw [← hmap, MulSemiringAction.charpoly_eq, Polynomial.map_prod, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff] at hroot
  obtain ⟨g, -, hg⟩ := hroot
  refine ⟨g, ?_⟩
  simpa [sub_eq_zero] using hg
end UpperTheory.Reformulated.B.Qi49
