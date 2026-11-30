-- Prove2me | Definitions.hex_d3.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHoloInjDerivInj
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHoloInjDerivInj
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:36:50.972111+00:00
-- url     : https://prove2.me/theorems/d3b84bcd-c29a-5a8a-ba1a-f59e693e64ba
-- title:
--   Statements Holo Inj Deriv Inj
-- statement:
--   Definitions and structural lemmas for Statements Holo Inj Deriv Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsHoloInjDerivInj.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
def HoloInjDerivInj.Statement : Prop :=
  ∀ (m : ℕ) (f : (Fin m → ℂ) → (Fin m → ℂ)) (U : Set (Fin m → ℂ)), IsOpen U → AnalyticOnNhd ℂ f U →
    Set.InjOn f U → ∀ u ∈ U, Function.Injective (fderiv ℂ f u)
end GroundTheory.Heights₂.Heights.LowerBoundFree


