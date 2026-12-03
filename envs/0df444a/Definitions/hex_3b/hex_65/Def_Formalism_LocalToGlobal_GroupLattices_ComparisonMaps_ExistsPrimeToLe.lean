-- Prove2me | Definitions.hex_3b.hex_65.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ExistsPrimeToLe
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ExistsPrimeToLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T08:24:08.144046+00:00
-- url     : https://prove2.me/theorems/3b6592ce-7994-51d5-a31b-08c12a75579c
-- title:
--   Exists Prime To Le
-- statement:
--   Definitions and structural lemmas for Exists Prime To Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ExistsPrimeToLe.lean

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_fc.hex_f2.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWRec
import Definitions.hex_ff.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDenominatorThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G.Cmp
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain WithZero
section CRT
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
end CRT
variable {D : D7}
end Formalism.L2.G.Cmp


