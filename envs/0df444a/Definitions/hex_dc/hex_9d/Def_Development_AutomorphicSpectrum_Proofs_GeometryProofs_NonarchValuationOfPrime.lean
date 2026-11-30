-- Prove2me | Definitions.hex_dc.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonarchValuationOfPrime
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonarchValuationOfPrime
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:24:32.715443+00:00
-- url     : https://prove2.me/theorems/dc9d8cf4-7850-56ef-9f7b-e093c24d339e
-- title:
--   Nonarch Valuation Of Prime
-- statement:
--   Definitions and structural lemmas for Nonarch Valuation Of Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NonarchValuationOfPrime.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
namespace GlobalTheory.CompanionTheory.Ggeo
def ltOneIdeal {R : Type} [CommRing R] [IsDomain R] (μ : R →*₀ ℝ)
    (h0 : ∀ x, 0 ≤ μ x) (h1 : ∀ x, μ x ≤ 1)
    (hadd : ∀ x y, μ (x + y) ≤ max (μ x) (μ y)) : Ideal R where
  carrier := {x | μ x < 1}
  add_mem' := by
    intro x y hx hy
    exact lt_of_le_of_lt (hadd x y) (max_lt hx hy)
  zero_mem' := by
    show μ 0 < 1
    simp
  smul_mem' := by
    intro c x hx
    show μ (c * x) < 1
    rw [map_mul]
    have hx' : μ x < 1 := hx
    nlinarith [h0 c, h0 x, h1 c]
end GlobalTheory.CompanionTheory.Ggeo


