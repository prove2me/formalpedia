-- Prove2me | Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearMapChainCompositeUpdateAdd
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearMapChainCompositeUpdateAdd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T06:54:41.529809+00:00
-- url     : https://prove2.me/theorems/9af9d4c9-4be8-54bc-b593-5c448afa4577
-- title:
--   Linear Map Chain Composite Update Add
-- statement:
--   Definitions and structural lemmas for Linear Map Chain Composite Update Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LinearMapChainCompositeUpdateAdd.lean

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FunObj
namespace GlobalTheory
theorem chainTo_update_of_le {V : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (k : ∀ j, V j →ₗ[ℂ] V (j + 1)) (j₀ : ℕ) (A : V j₀ →ₗ[ℂ] V (j₀ + 1)) :
    ∀ n, n ≤ j₀ → chainTo (Function.update k j₀ A) n = chainTo k n
  | 0, _ => rfl
  | n + 1, h => by
    show Function.update k j₀ A n ∘ₗ chainTo (Function.update k j₀ A) n = k n ∘ₗ chainTo k n
    rw [Function.update_of_ne (by omega : n ≠ j₀), chainTo_update_of_le k j₀ A n (by omega)]
theorem chainTo_update_succ {V : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (k : ∀ j, V j →ₗ[ℂ] V (j + 1)) (j₀ : ℕ) (A : V j₀ →ₗ[ℂ] V (j₀ + 1)) :
    chainTo (Function.update k j₀ A) (j₀ + 1) = A ∘ₗ chainTo k j₀ := by
  show Function.update k j₀ A j₀ ∘ₗ chainTo (Function.update k j₀ A) j₀ = _
  rw [Function.update_self, chainTo_update_of_le k j₀ A j₀ le_rfl]
theorem chainTo_update_add : ∀ {V : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] (k : ∀ j, V j →ₗ[ℂ] V (j + 1)) (j₀ : ℕ)
    (A B : V j₀ →ₗ[ℂ] V (j₀ + 1)) (n : ℕ), j₀ < n →
    chainTo (Function.update k j₀ (A + B)) n = chainTo (Function.update k j₀ A) n + chainTo (Function.update k j₀ B) n := by
  intro V _ _ k j₀ A B n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [chainTo_update_succ, chainTo_update_succ, chainTo_update_succ, LinearMap.add_comp]
  | succ n hn ih =>
    show Function.update k j₀ (A + B) n ∘ₗ chainTo (Function.update k j₀ (A + B)) n =
      Function.update k j₀ A n ∘ₗ chainTo (Function.update k j₀ A) n + Function.update k j₀ B n ∘ₗ chainTo (Function.update k j₀ B) n
    have hne : n ≠ j₀ := by omega
    rw [Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne, ih, LinearMap.comp_add]
example : ∀ {V : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] (k : ∀ j, V j →ₗ[ℂ] V (j + 1)) (j₀ : ℕ)
    (A B : V j₀ →ₗ[ℂ] V (j₀ + 1)) (n : ℕ), j₀ < n →
    chainTo (Function.update k j₀ (A + B)) n = chainTo (Function.update k j₀ A) n + chainTo (Function.update k j₀ B) n :=
  chainTo_update_add
end GlobalTheory


