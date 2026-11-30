-- Prove2me | Definitions.hex_dc.hex_5e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedKerIdeal
-- name    : ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedKerIdeal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-25T08:29:13.077509+00:00
-- url     : https://prove2.me/theorems/dc5e64be-1c8c-4200-964e-b951d292abd5
-- title:
--   Red Ker Ideal
-- statement:
--   Definitions and structural lemmas for Red Ker Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedKerIdeal.lean

import Mathlib
import Definitions.hex_f5.hex_05.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedKerPrin
import Definitions.hex_99.hex_69.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedPrime
import Definitions.hex_2f.hex_20.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedCardG
import Definitions.hex_87.hex_d8.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedGcd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F
namespace ReciprocityTheory.ChartRestriction.L1
end ReciprocityTheory.ChartRestriction.L1


