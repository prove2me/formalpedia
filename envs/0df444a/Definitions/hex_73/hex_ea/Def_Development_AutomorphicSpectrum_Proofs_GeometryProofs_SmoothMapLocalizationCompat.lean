-- Prove2me | Definitions.hex_73.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothMapLocalizationCompat
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothMapLocalizationCompat
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:07:28.10072+00:00
-- url     : https://prove2.me/theorems/73ea2887-a606-4c32-b0a4-5080a18f3952
-- title:
--   Smooth Map Localization Compat
-- statement:
--   Definitions and structural lemmas for Smooth Map Localization Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmoothMapLocalizationCompat.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.Ar.LocalisedSmooth
def denomMonoid {R : Type} [CommRing R] (c : R) : Submonoid R where
  carrier := {x | ∃ n k : ℕ, n ≠ 0 ∧ x = (n : R) * c ^ k}
  one_mem' := ⟨1, 0, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨n, k, hn, rfl⟩ ⟨m, l, hm, rfl⟩
    exact ⟨n * m, k + l, mul_ne_zero hn hm, by push_cast; ring⟩
end GlobalTheory.CompanionTheory.Ar.LocalisedSmooth


