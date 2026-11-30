-- Prove2me | Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRank
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRank
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:05:30.94257+00:00
-- url     : https://prove2.me/theorems/0f5303e6-ce01-49ad-995f-b4407978cfb1
-- title:
--   Multiplicative Derivation Rank
-- statement:
--   Definitions and structural lemmas for Multiplicative Derivation Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MultiplicativeDerivationRank.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.PowerDerivation
open Polynomial
section Main
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]
noncomputable def powerSum (D : Derivation k R R) (z : R) (p : ℕ) :
    (Fin p → LinearMap.ker (D : R →ₗ[k] R)) →ₗ[k] R where
  toFun a := ∑ i, (a i : R) * z ^ (i : ℕ)
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum]
end Main
end GlobalTheory.CompanionTheory.PowerDerivation


