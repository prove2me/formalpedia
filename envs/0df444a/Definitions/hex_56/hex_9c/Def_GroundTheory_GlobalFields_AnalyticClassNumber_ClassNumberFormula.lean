-- Prove2me | Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
-- name    : GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T22:31:11.033055+00:00
-- url     : https://prove2.me/theorems/569c8fbb-5302-5bd8-b193-6fe13d55be65
-- title:
--   Class Number Formula
-- statement:
--   Definitions and structural lemmas for Class Number Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/ClassNumberFormula.lean

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField InfinitePlace NumberField.Units Complex Topology Filter Set
open scoped Real
namespace GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
end
end GroundTheory.Global


