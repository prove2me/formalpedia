-- Prove2me | Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:43:18.842073+00:00
-- url     : https://prove2.me/theorems/39810efa-5bb8-4c5b-8a93-7a4f8e28aa4b
-- title:
--   Eps Of CZero
-- statement:
--   Definitions and structural lemmas for Eps Of CZero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EpsOfCZero.lean

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace GlobalTheory.Chamber
def eLC {k : ℕ} (l m H : A0 k) : ℂ := Complex.exp (Complex.I * (⟪l, H⟫_ℝ : ℝ) - (⟪m, H⟫_ℝ : ℝ))
def epsOfC {k : ℕ} (s : Finset (SV k)) (b : SV k → A0 k) (l m : A0 k) : ℂ :=
  (√(Matrix.gram ℝ fun u : s => b u).det : ℝ) * ∏ u ∈ s, (Complex.I * (⟪l, b u⟫_ℝ : ℝ) - (⟪m, b u⟫_ℝ : ℝ))⁻¹
end GlobalTheory.Chamber
end


