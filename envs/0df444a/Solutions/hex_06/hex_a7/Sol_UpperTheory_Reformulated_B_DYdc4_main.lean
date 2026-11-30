-- Prove2me | solution 1 for UpperTheory.Reformulated.B.DYdc4.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:35:07.369311+00:00
-- url     : https://prove2.me/submissions/7f36a637-17bc-4119-901c-4444f467cf32

import Mathlib
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.DYdc4
theorem _root_.solution :
    ∀ (n a : ℕ) (G : Finset (Fin n)),
      G.card = a → ∃ (τ : Equiv.Perm (Fin n)), ∀ (j : Fin n), (↑j : ℕ) < a ↔ (τ : Fin n → Fin n) j ∈ G := by
  intro n a G hG
  have ha : a ≤ n := by
    have h := G.card_le_univ
    rw [Fintype.card_fin, hG] at h
    exact h
  have hp : Fintype.card {x : Fin n // (x : ℕ) < a} = a := by
    have e : Fin a ≃ {x : Fin n // (x : ℕ) < a} :=
      { toFun := fun i => ⟨Fin.castLE ha i, i.isLt⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun i => rfl
        right_inv := fun x => rfl }
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hq : Fintype.card {x : Fin n // x ∈ G} = a := by
    rw [Fintype.card_coe, hG]
  let e : {x : Fin n // (x : ℕ) < a} ≃ {x : Fin n // x ∈ G} :=
    Fintype.equivOfCardEq (hp.trans hq.symm)
  refine ⟨e.extendSubtype, fun j => ⟨fun h => e.extendSubtype_mem j h, fun h => ?_⟩⟩
  by_contra h'
  exact e.extendSubtype_not_mem j h' h
end UpperTheory.Reformulated.B.DYdc4
