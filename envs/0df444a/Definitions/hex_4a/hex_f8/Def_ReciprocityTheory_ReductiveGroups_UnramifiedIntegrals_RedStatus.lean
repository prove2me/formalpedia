-- Prove2me | Definitions.hex_4a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedStatus
-- name    : ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedStatus
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-25T10:10:47.666798+00:00
-- url     : https://prove2.me/theorems/4af86863-b589-5768-9b3b-6bc66ef26149
-- title:
--   Red Status
-- statement:
--   Definitions and structural lemmas for Red Status, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedStatus.lean

import Mathlib
import Definitions.hex_cb.hex_27.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_Interface
import Definitions.hex_b6.hex_19.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedModel
import Definitions.hex_f4.hex_0d.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormWeierstrassCoeffSmallJ
import Definitions.hex_c6.hex_cf.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_Norm1728EqOneOfFiveLe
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


