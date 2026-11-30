-- Prove2me | Definitions.hex_fa.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermCard
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermCard
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:04:56.027831+00:00
-- url     : https://prove2.me/theorems/faea8142-836a-56fb-a136-9a158805e252
-- title:
--   Perm Card
-- statement:
--   Definitions and structural lemmas for Perm Card, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/PermCard.lean

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_08.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_OrbStep
import Definitions.hex_88.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermSplit
import Definitions.hex_1e.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_GroupHomologyLongExact
import Definitions.hex_20.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_CardStep
import Definitions.hex_f3.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermTrans
import Definitions.hex_74.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermEmpty
import Definitions.hex_c4.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Transport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH


