-- Prove2me | Definitions.hex_f6.hex_1b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGSemi
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGSemi
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:07:15.865687+00:00
-- url     : https://prove2.me/theorems/f61b142a-0098-41d3-a6a5-7f8eb83a0db2
-- title:
--   Tw GSemi
-- statement:
--   Definitions and structural lemmas for Tw GSemi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGSemi.lean

import Mathlib
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
namespace PositivityTheory.UnitarySelfGeneration
open IsLocalRing Polynomial
end PositivityTheory.UnitarySelfGeneration


