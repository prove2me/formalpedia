-- Prove2me | Definitions.hex_96.hex_9c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_FockActionFirstEq
-- name    : Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_FockActionFirstEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T20:59:09.609941+00:00
-- url     : https://prove2.me/theorems/969cd7ee-3109-5396-b23b-25ffc2bfa8af
-- title:
--   Fock Action First Eq
-- statement:
--   Definitions and structural lemmas for Fock Action First Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKEnd.Comp
open MvPolynomial Formalism.BasicNotions.TH
open scoped Classical Matrix
section Core
variable {I C : Type} [Fintype I] [Fintype C]
def lin {σ : Type} [Fintype σ] : (σ → ℂ) →ₗ[ℂ] MvPolynomial σ ℂ := ∑ i, (LinearMap.proj i : (σ → ℂ) →ₗ[ℂ] ℂ).smulRight (X i)
def der (p : C → Bool) (v w : I → ℂ) : Derivation ℂ (MvPolynomial (I × C) ℂ) (MvPolynomial (I × C) ℂ) :=
  ∑ a, ∑ b, ∑ c, (v a * w b) • (if p c then (X (a, c) : MvPolynomial (I × C) ℂ) • pderiv (b, c)
    else -((X (b, c) : MvPolynomial (I × C) ℂ) • pderiv (a, c)))
end Core
variable {P Q R S : ℕ}
end PositivityTheory.ThKEnd.Comp
end


