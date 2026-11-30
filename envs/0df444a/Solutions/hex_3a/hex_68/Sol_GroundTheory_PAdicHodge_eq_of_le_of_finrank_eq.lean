-- Prove2me | solution 1 for GroundTheory.PAdicHodge.eq_of_le_of_finrank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:45.2735+00:00
-- url     : https://prove2.me/submissions/41bd15c9-74d3-41a1-8690-a603f41d60ed

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Theorems.hex_ab.hex_43.Thm_GroundTheory_PAdicHodge_saturation_eq_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open Module Submodule
variable {R : Type*} [CommRing R] [IsDomain R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N N₁ N₂ : Submodule R M}
namespace GroundTheory.PAdicHodge
theorem _root_.solution [Module.Finite R M] [IsTorsionFree R (M ⧸ N)] {N' : Submodule R M}
    (hle : N ≤ N') (hrank : finrank R N = finrank R N') : N = N' := by
  have hfin : ∀ P : Submodule R M, Module.rank R P < Cardinal.aleph0 :=
    fun P => lt_of_le_of_lt P.rank_le (Module.rank_lt_aleph0 (R := R) (M := M))
  let N₀ : Submodule R N' := N.comap N'.subtype
  have h := HasRankNullity.rank_quotient_add_rank N₀
  rw [(Submodule.comapSubtypeEquivOfLe hle).rank_eq] at h
  have heq : Module.rank R N = Module.rank R N' :=
    Cardinal.toNat_injOn (hfin N) (hfin N') hrank
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (hfin N)
  rw [← heq, hm] at h
  have hq : Module.rank R (N' ⧸ N₀) < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans_eq h) Cardinal.natCast_lt_aleph0
  obtain ⟨j, hj⟩ := Cardinal.lt_aleph0.1 hq
  rw [hj] at h
  have hj0 : j = 0 := by
    have : ((j + m : ℕ) : Cardinal) = m := by push_cast; exact h
    have := Nat.cast_injective this
    omega
  have hzero : Module.rank R (N' ⧸ N₀) = 0 := by rw [hj, hj0, Nat.cast_zero]
  rw [rank_eq_zero_iff] at hzero
  refine le_antisymm hle ?_
  intro x hx
  obtain ⟨r, hr, hrx⟩ := hzero (N₀.mkQ ⟨x, hx⟩)
  rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hrx
  rw [← saturation_eq_self (N := N)]
  exact ⟨r, hr, hrx⟩
end GroundTheory.PAdicHodge
