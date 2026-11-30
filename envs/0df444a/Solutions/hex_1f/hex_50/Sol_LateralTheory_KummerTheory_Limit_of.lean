-- Prove2me | solution 1 for LateralTheory.KummerTheory.Limit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:27:12.157561+00:00
-- url     : https://prove2.me/submissions/90a8a73d-bda9-40a6-b270-0d3496b1e4ed

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_24.hex_9a.Def_Development_EtaleCohomology_KummerTheory_LimitPf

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
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution (h1 : LimExtHl) (h2 : LimLH) (h3 : LimAssemble) : Limit := by
  intro hA9 hA11 l _ X Y S pX pY n i M N r c hnM hN hB hfin hiso
  choose e he using fun a : ℤ => h1 hA11 l pX pY a n i
  obtain ⟨Φ, hΦ, hΦN⟩ := h2 hA11 l pX pY n i M N r c hfin hiso
  have key : ∀ y, Φ y = ∑ a : Fin (M + 1), ∑ s : Fin (r a), e ((a : ℕ) : ℤ) (c a s) (y a s) := by
    intro y
    apply Subtype.ext
    funext k
    change lev l (Φ y) k = _
    rw [hΦ y k, Submodule.coe_sum, Finset.sum_apply]
    unfold lh
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact (he _ _ _ k).symm
  obtain ⟨κ, hκ⟩ := h3 hA9 l pX pY n i M N r c hnM hN hB e Φ key hΦN
  exact ⟨κ, fun a x y => ⟨e a x y, fun k => he a x y k, hκ a x y⟩⟩
end LateralTheory.KummerTheory
