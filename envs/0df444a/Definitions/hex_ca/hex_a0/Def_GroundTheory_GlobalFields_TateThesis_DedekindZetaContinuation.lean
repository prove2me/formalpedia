-- Prove2me | Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
-- name    : GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:49:20.738149+00:00
-- url     : https://prove2.me/theorems/caa066ce-e7c1-5222-b057-5645047e7fba
-- title:
--   Dedekind Zeta Continuation
-- statement:
--   Definitions and structural lemmas for Dedekind Zeta Continuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindZetaContinuation.lean

import Mathlib
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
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
open scoped Real
namespace GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
open HeckeCharacter
def continuedDedekindZeta : ℂ → ℂ :=
  Function.update (normalizedDedekindZeta K) 0 (limUnder (𝓝[≠] 0) (normalizedDedekindZeta K))
end
end GroundTheory.Global


