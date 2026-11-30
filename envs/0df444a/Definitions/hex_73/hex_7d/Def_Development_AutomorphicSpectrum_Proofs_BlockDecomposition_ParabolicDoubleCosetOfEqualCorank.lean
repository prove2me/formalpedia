-- Prove2me | Definitions.hex_73.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicDoubleCosetOfEqualCorank
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicDoubleCosetOfEqualCorank
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:43:31.002167+00:00
-- url     : https://prove2.me/theorems/737d588b-fa53-587a-ab6b-8ee4b9b83aad
-- title:
--   Parabolic Double Coset Of Equal Corank
-- statement:
--   Definitions and structural lemmas for Parabolic Double Coset Of Equal Corank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicDoubleCosetOfEqualCorank.lean

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp Module
namespace GlobalTheory.CompanionTheory.Jp.Dbl
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k V]
variable {n : ℕ}
def incR : (Fin n → k) →ₗ[k] (Ix n → k) where
  toFun w := Sum.elim 0 w
  map_add' x y := by ext (i | i) <;> simp
  map_smul' c x := by ext (i | i) <;> simp
def sS : Submodule k (Ix n → k) := LinearMap.ker (LinearMap.funLeft k k (Sum.inr : Fin n → Ix n))
def phi (g : GL (Ix n) k) : (Fin n → k) →ₗ[k] (Ix n → k) := g.1.mulVecLin ∘ₗ incR
end GlobalTheory.CompanionTheory.Jp.Dbl


