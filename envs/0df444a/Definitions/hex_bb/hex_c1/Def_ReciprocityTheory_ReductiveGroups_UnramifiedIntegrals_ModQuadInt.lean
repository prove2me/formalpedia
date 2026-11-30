-- Prove2me | Definitions.hex_bb.hex_c1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQuadInt
-- name    : ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQuadInt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-24T21:47:49.434835+00:00
-- url     : https://prove2.me/theorems/bbc13504-47db-4d1d-9b2b-011f65cd6c99
-- title:
--   Mod Quad Int
-- statement:
--   Definitions and structural lemmas for Mod Quad Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/ModQuadInt.lean

import Mathlib
import Definitions.hex_dd.hex_44.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane
open NumberField IsDedekindDomain Formalism.L2.Th1.CM Neutral.HilbertClassField
namespace ReciprocityTheory.ChartRestriction.L1
end ReciprocityTheory.ChartRestriction.L1


