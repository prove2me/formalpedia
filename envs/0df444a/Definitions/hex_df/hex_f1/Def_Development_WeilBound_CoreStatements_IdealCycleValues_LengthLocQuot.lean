-- Prove2me | Definitions.hex_df.hex_f1.Def_Development_WeilBound_CoreStatements_IdealCycleValues_LengthLocQuot
-- name    : Development_WeilBound_CoreStatements_IdealCycleValues_LengthLocQuot
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:00:15.778012+00:00
-- url     : https://prove2.me/theorems/dff15f93-3871-44e9-b71b-688b64a530a8
-- title:
--   Length Loc Quot
-- statement:
--   Definitions and structural lemmas for Length Loc Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/LengthLocQuot.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace BaseChangeColon.Corr
variable {R R' : Type*} [CommRing R] [CommRing R'] {φ : R →+* R'} {P' : Ideal R'} {s : R}
def sat (h : ∀ r : R', ∃ (n : ℕ) (g : R), φ s ^ n * r - φ g ∈ P') (J : Ideal R) (hJ : P'.comap φ ≤ J) :
    Ideal R' where
  carrier := {x | ∃ n : ℕ, ∃ g ∈ J, φ s ^ n * x - φ g ∈ P'}
  zero_mem' := ⟨0, 0, J.zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨n, g, hg, ha⟩ ⟨m, k, hk, hb⟩
    refine ⟨n + m, s ^ m * g + s ^ n * k, J.add_mem (J.mul_mem_left _ hg) (J.mul_mem_left _ hk), ?_⟩
    have := P'.add_mem (P'.mul_mem_left (φ s ^ m) ha) (P'.mul_mem_left (φ s ^ n) hb)
    convert this using 1
    simp only [map_add, map_mul, map_pow]
    ring
  smul_mem' := by
    rintro c x ⟨n, g, hg, hx⟩
    obtain ⟨m, k, hc⟩ := h c
    refine ⟨n + m, k * g, J.mul_mem_left _ hg, ?_⟩
    have := P'.add_mem (P'.mul_mem_left (φ s ^ m * c) hx) (P'.mul_mem_left (φ g) hc)
    convert this using 1
    simp only [map_mul, smul_eq_mul]
    ring
end BaseChangeColon.Corr


