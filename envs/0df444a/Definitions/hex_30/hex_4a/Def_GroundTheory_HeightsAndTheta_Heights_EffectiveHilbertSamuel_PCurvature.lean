-- Prove2me | Definitions.hex_30.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PCurvature
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PCurvature
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:40:48.965002+00:00
-- url     : https://prove2.me/theorems/304afe7a-71eb-467e-94b7-93ed38201937
-- title:
--   PCurvature
-- statement:
--   Definitions and structural lemmas for PCurvature, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PCurvature.lean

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
open Real
noncomputable def curvX (ε v : ℝ) : ℝ := 1 + log (1 + ε ^ 2) - log (exp v + ε ^ 2)
noncomputable def curvEta (x : ℝ) : ℝ := x + log x
noncomputable def curvK (x : ℝ) : ℝ := 1 + 1 / x
noncomputable def curvPhi (x : ℝ) : ℝ := -log (curvEta x)
noncomputable def gradBound (x : ℝ) : ℝ := (x + 1) ^ 2 / ((x + 1) ^ 2 + curvEta x)
noncomputable def thetaCoeff (ε v : ℝ) : ℝ :=
  curvK (curvX ε v) * ε ^ 2 / (curvEta (curvX ε v) * exp v)
    + 1 / (curvX ε v ^ 2 * curvEta (curvX ε v))
    + (curvK (curvX ε v) / curvEta (curvX ε v)) ^ 2
noncomputable def gradSq (ε v : ℝ) : ℝ :=
  (curvK (curvX ε v) / curvEta (curvX ε v)) ^ 2 / thetaCoeff ε v
end GroundTheory.Heights₂.Heights.EffectiveHS


