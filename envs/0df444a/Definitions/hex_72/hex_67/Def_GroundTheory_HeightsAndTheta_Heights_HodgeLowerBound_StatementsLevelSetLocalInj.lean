-- Prove2me | Definitions.hex_72.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLevelSetLocalInj
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLevelSetLocalInj
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:25:50.003426+00:00
-- url     : https://prove2.me/theorems/7267ef81-8060-5f9a-8d4c-1f53380c2cdc
-- title:
--   Statements Level Set Local Inj
-- statement:
--   Definitions and structural lemmas for Statements Level Set Local Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsLevelSetLocalInj.lean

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
open MvPolynomial
def LevelSetLocalInj.Statement : Prop :=
  ∀ (J : Type) [Fintype J] (R : Type) [Fintype R] (f : R → MvPolynomial J ℂ) (w₀ : J → ℂ),
    LinearIndependent ℂ (fun i => fun j => eval w₀ (pderiv j (f i))) →
    ∀ m : ℕ, m + Fintype.card R = Fintype.card J →
      ∃ U : Set (J → ℂ), IsOpen U ∧ w₀ ∈ U ∧ ∃ π : (J → ℂ) →L[ℂ] (Fin m → ℂ),
        Set.InjOn π (U ∩ {w | ∀ i, eval w (f i) = eval w₀ (f i)})
end GroundTheory.Heights₂.Heights.LowerBoundFree


