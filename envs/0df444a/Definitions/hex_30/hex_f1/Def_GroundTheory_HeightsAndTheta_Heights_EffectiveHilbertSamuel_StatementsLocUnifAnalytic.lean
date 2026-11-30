-- Prove2me | Definitions.hex_30.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocUnifAnalytic
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocUnifAnalytic
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T21:07:56.6482+00:00
-- url     : https://prove2.me/theorems/30f1939e-4fb2-5912-a383-779c362a23dd
-- title:
--   Statements Loc Unif Analytic
-- statement:
--   Definitions and structural lemmas for Statements Loc Unif Analytic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/StatementsLocUnifAnalytic.lean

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
namespace GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology
def LocUnifAnalytic.Statement : Prop :=
  ∀ (D : ℕ) (V : Set (Fin D → ℂ)) (f : ℕ → (Fin D → ℂ) → ℂ) (g : (Fin D → ℂ) → ℂ),
    IsOpen V → (∀ n, AnalyticOnNhd ℂ (f n) V) → TendstoLocallyUniformlyOn f g atTop V →
      AnalyticOnNhd ℂ g V
end GroundTheory.Heights₂.Heights.EffectiveHS


