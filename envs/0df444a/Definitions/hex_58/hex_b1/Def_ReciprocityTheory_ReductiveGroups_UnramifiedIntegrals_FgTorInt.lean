-- Prove2me | Definitions.hex_58.hex_b1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgTorInt
-- name    : ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgTorInt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:18:28.344659+00:00
-- url     : https://prove2.me/theorems/58b1baec-7e66-4573-bba5-d2103b3838c9
-- title:
--   Fg Tor Int
-- statement:
--   Definitions and structural lemmas for Fg Tor Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgTorInt.lean

import Mathlib
import Definitions.hex_4d.hex_bc.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgIsoU
import Definitions.hex_0c.hex_65.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgGauss
import Definitions.hex_bc.hex_e4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgMulN
import Definitions.hex_65.hex_7e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormNatCastClOfNotDvd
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
open Formalism.L2.Th1
end ReciprocityTheory.ChartRestriction.L1


