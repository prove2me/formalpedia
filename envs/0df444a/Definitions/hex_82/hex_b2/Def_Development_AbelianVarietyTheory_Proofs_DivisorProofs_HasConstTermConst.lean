-- Prove2me | Definitions.hex_82.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermConst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermConst
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:54.318458+00:00
-- url     : https://prove2.me/theorems/82b2696a-421a-524c-b726-7d65883a8f8e
-- title:
--   Has Const Term Const
-- statement:
--   Definitions and structural lemmas for Has Const Term Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasConstTermConst.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.ThK.RankRed
def HasConstTerm {Z : Type} [AddCommGroup Z] [TopologicalSpace Z] (Λ : Set Z) (f : Z → ℂ) (c : ℂ) : Prop :=
  ∃ (ι : Type) (a : ι → ℂ) (χ : ι → AddChar Z ℂ), Countable ι ∧ Summable (fun k => ‖a k‖) ∧
    (∀ k, Continuous (χ k) ∧ (∀ z, ‖χ k z‖ = 1) ∧ (∀ z ∈ Λ, χ k z = 1) ∧ χ k ≠ 1) ∧
    ∀ z, f z = c + ∑' k, a k * χ k z
end GlobalTheory.ThK.RankRed


