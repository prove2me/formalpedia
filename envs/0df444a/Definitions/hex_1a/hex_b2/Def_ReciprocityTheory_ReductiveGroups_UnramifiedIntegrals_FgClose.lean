-- Prove2me | Definitions.hex_1a.hex_b2.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgClose
-- name    : ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgClose
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:55:37.712015+00:00
-- url     : https://prove2.me/theorems/1ab2167a-68e3-5e92-bb45-7a4865c7ba18
-- title:
--   Fg Close
-- statement:
--   Definitions and structural lemmas for Fg Close, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgClose.lean

import Mathlib
import Definitions.hex_de.hex_ef.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_KmuInclDenseRange
import Definitions.hex_0b.hex_c2.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TchOfIntegral
import Definitions.hex_2f.hex_4a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_SemilinNormPowSubPow
import Definitions.hex_c8.hex_21.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormSqrtNegPowPrimeSqSub
import Definitions.hex_5c.hex_16.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgHonH
import Definitions.hex_bc.hex_e4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgMulN
import Definitions.hex_53.hex_b8.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgFinA
import Definitions.hex_26.hex_c8.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ShortWIntModel
import Definitions.hex_97.hex_80.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_EndIntegral
import Definitions.hex_ac.hex_12.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
end ReciprocityTheory.ChartRestriction.L1


