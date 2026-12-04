-- Prove2me | Definitions.hex_5e.hex_53.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_CardSmulMem
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_CardSmulMem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:25:30.247136+00:00
-- url     : https://prove2.me/theorems/5e53ea7f-7857-5087-af92-bcd8e0f1e5ba
-- title:
--   Card Smul Mem
-- statement:
--   Definitions and structural lemmas for Card Smul Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/CardSmulMem.lean

import Definitions.hex_de.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ConstCopies
import Definitions.hex_c3.hex_71.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SemiCharImg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
namespace Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
structure Multipliers (H : Sesq V) (Λ : AddSubgroup V) (δ : V ≃ₗ[ℂ] V) (ℓ ℓ' σ : V →ₗ[ℂ] V) (e : ℕ) : Prop where
  lΛ : ∀ x ∈ Λ, ℓ x ∈ Λ
  l'Λ : ∀ x ∈ Λ, ℓ' x ∈ Λ
  sΛ : ∀ x ∈ Λ, σ x ∈ Λ
  lδ : ∀ x, ℓ (δ x) = δ (ℓ x)
  l'δ : ∀ x, ℓ' (δ x) = δ (ℓ' x)
  sδ : ∀ x, σ (δ x) = δ (σ x)
  adj : ∀ x y, H (ℓ x) y = H x (ℓ' y)
  sadj : ∀ x y, H (σ x) y = H x (σ y)
  rel : ∀ x, ℓ' (ℓ x) = -x + (4 * e) • σ x
variable {H : Sesq V} {Λ : AddSubgroup V} {α : V → ℂ} {δ Ae : V ≃ₗ[ℂ] V}
variable {ℓ ℓ' σ : V →ₗ[ℂ] V} {e : ℕ}
end Formalism.L2.PairingIndexBounds.Eq.J


