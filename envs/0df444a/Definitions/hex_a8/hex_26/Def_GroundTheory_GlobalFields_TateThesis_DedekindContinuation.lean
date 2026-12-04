-- Prove2me | Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
-- name    : GroundTheory_GlobalFields_TateThesis_DedekindContinuation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:04:49.827288+00:00
-- url     : https://prove2.me/theorems/a8261737-2c90-5ce1-bbcf-e234a989f070
-- title:
--   Dedekind Continuation
-- statement:
--   Definitions and structural lemmas for Dedekind Continuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindContinuation.lean

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing Real
namespace GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace HeckeCharacter
end HeckeCharacter
open HeckeCharacter
variable (K)
def completedDedekindZeta (s : ℂ) : ℂ := (1 : HeckeCharacter K).completedLFunction s
def normalizedDedekindZeta (s : ℂ) : ℂ :=
  ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) *
    (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K)⁻¹ * completedDedekindZeta K s
end
end GroundTheory.Global


