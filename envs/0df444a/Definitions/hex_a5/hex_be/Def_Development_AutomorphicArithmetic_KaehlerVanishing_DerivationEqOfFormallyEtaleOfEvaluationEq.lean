-- Prove2me | Definitions.hex_a5.hex_be.Def_Development_AutomorphicArithmetic_KaehlerVanishing_DerivationEqOfFormallyEtaleOfEvaluationEq
-- name    : Development_AutomorphicArithmetic_KaehlerVanishing_DerivationEqOfFormallyEtaleOfEvaluationEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:36:06.11081+00:00
-- url     : https://prove2.me/theorems/a5bed3c9-6baf-4bb3-b74b-973091fc539c
-- title:
--   Derivation Eq Of Formally Etale Of Evaluation Eq
-- statement:
--   Definitions and structural lemmas for Derivation Eq Of Formally Etale Of Evaluation Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/KaehlerVanishing/DerivationEqOfFormallyEtaleOfEvaluationEq.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential
namespace UpperTheory.EtaleExpansion
abbrev D := TrivSqZeroExt ℂ ℂ
noncomputable def tw {S : Type} [CommRing S] [Algebra ℂ S] (ev : S →ₐ[ℂ] ℂ) (η : S →ₗ[ℂ] ℂ)
    (h : ∀ a b : S, η (a * b) = ev a * η b + ev b * η a) : S →+* D where
  toFun a := TrivSqZeroExt.inl (ev a) + TrivSqZeroExt.inr (η a)
  map_one' := by
    have h1 : η 1 = 0 := by
      have := h 1 1
      simp only [mul_one, map_one, one_mul] at this
      linear_combination -this
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [h1]
  map_zero' := by simp
  map_add' a b := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp <;> ring
  map_mul' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [h]; ring
end UpperTheory.EtaleExpansion


