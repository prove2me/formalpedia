-- Prove2me | Definitions.hex_4e.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviFSInvariant
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviFSInvariant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:46:53.703392+00:00
-- url     : https://prove2.me/theorems/4ea2164d-1165-45fd-99b3-1a468f788fda
-- title:
--   PLevi FSInvariant
-- statement:
--   Definitions and structural lemmas for PLevi FSInvariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology ComplexConjugate
noncomputable section
namespace LeviFSInvariant
variable {J : Type} [Fintype J]
def sqSum (z : J → ℂ) : ℝ := ∑ p, ‖z p‖ ^ 2
def reInner (a : J → ℂ) : (J → ℂ) →L[ℝ] ℝ :=
  ∑ p, ((a p).re • (Complex.reCLM.comp (ContinuousLinearMap.proj p)) +
    (a p).im • (Complex.imCLM.comp (ContinuousLinearMap.proj p)))
def phi (z : J → ℂ) : ℝ := Real.log (sqSum z) * (1 / 2)
def herm (a b : J → ℂ) : ℂ := ∑ p, conj (a p) * b p
end LeviFSInvariant
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


