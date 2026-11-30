-- Prove2me | Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
-- name    : GroundTheory_PAdicHodge_SlopeBezout
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:07:30.983614+00:00
-- url     : https://prove2.me/theorems/72960bf1-1f5a-57e4-b798-eda5e29ddca3
-- title:
--   Slope Bezout
-- statement:
--   Definitions and structural lemmas for Slope Bezout, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.PAdicHodge
open Module Submodule
section Embedding
variable {R : Type*} [CommRing R] [IsDomain R]
variable {M : Type*} [AddCommGroup M] [Module R M]
end Embedding
section Bezout
variable {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
variable {M : Type*} [AddCommGroup M] [Module R M]
end Bezout
section Compl
variable {R : Type*} [CommRing R]
variable {M P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
end Compl
section Saturated
variable {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
variable {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
variable (N : Submodule R M) [IsTorsionFree R (M ⧸ N)]
end Saturated
section Rank
variable {R : Type*} [CommRing R] [IsDomain R]
variable {M : Type*} [AddCommGroup M] [Module R M]
end Rank
section Saturation
variable {R : Type*} [CommRing R] [IsDomain R]
variable {M : Type*} [AddCommGroup M] [Module R M]
def saturation (N : Submodule R M) : Submodule R M where
  carrier := {x | ∃ r : R, r ≠ 0 ∧ r • x ∈ N}
  add_mem' := by
    rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
    refine ⟨r * s, mul_ne_zero hr hs, ?_⟩
    rw [smul_add]
    refine N.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact N.smul_mem s hx
    · rw [mul_smul]; exact N.smul_mem r hy
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  smul_mem' := by
    rintro c x ⟨r, hr, hx⟩
    exact ⟨r, hr, by rw [smul_comm]; exact N.smul_mem c hx⟩
variable {N N₁ N₂ : Submodule R M}
variable (N) in

theorem le_saturation : N ≤ saturation N := fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩
variable (N) in

@[simp]
theorem saturation_saturation : saturation (saturation N) = saturation N := by
  refine le_antisymm ?_ (le_saturation _)
  rintro x ⟨r, hr, s, hs, hx⟩
  exact ⟨s * r, mul_ne_zero hs hr, by rw [mul_smul]; exact hx⟩
variable (N) in

instance isTorsionFree_quotient_saturation : IsTorsionFree R (M ⧸ saturation N) where
  isSMulRegular r hr := by
    intro a b hab
    obtain ⟨x, rfl⟩ := (saturation N).mkQ_surjective a
    obtain ⟨y, rfl⟩ := (saturation N).mkQ_surjective b
    simp only [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hab ⊢
    obtain ⟨s, hs, h⟩ := hab
    exact ⟨s * r, mul_ne_zero hs hr.ne_zero, by rw [mul_smul, smul_sub r x y]; exact h⟩
end Saturation
end GroundTheory.PAdicHodge


