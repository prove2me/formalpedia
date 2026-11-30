-- Prove2me | Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:18:21.145376+00:00
-- url     : https://prove2.me/theorems/5598b0e2-71b5-4ae0-86a5-4176e2696497
-- title:
--   Weight Bound Const
-- statement:
--   Definitions and structural lemmas for Weight Bound Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightBoundConst.lean

import Mathlib
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HermFrame
noncomputable section
namespace GlobalTheory.InterpCurv
def WeightBound {ι : Type} [Fintype ι] (K Cμ : ℝ) (U : Set (ι → ℂ)) (r s : (ι → ℂ) → ℝ)
    (G : (ι → ℂ) → Matrix ι ι ℂ) : Prop :=
  ∀ z ∈ U, 0 ≤ s z ∧ s z ≤ 1 ∧ ∀ ξ : ι → ℂ,
    (del (fun x => (s x : ℂ)) z ξ = 0 ∧ (leviForm s z ξ ξ).re = 0) ∨
    (s z < 1 ∧
      ‖del (fun x => (s x : ℂ)) z ξ‖ ≤ K * (1 - s z) * gnorm (G z) ξ ∧
      ‖del (fun x => (s x : ℂ)) z ξ‖ ^ 2 ≤
        K * gnorm (G z) ξ ^ 2 * s z * (s z + r z ^ (-Cμ) * (1 - s z)) ∧
      |(leviForm s z ξ ξ).re| ≤ K * gnorm (G z) ξ ^ 2 * (s z + r z ^ (-Cμ) * (1 - s z)) ∧
      |(leviForm s z ξ ξ).re| ≤ K * gnorm (G z) ξ ^ 2 * (1 - s z))
end GlobalTheory.InterpCurv


