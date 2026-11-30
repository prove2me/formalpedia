-- Prove2me | Definitions.hex_58.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_CokerTors
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_CokerTors
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:39:31.028287+00:00
-- url     : https://prove2.me/theorems/58fe1d68-6bf5-5cb9-b4d5-967e9bb9e5a9
-- title:
--   Coker Tors
-- statement:
--   Definitions and structural lemmas for Coker Tors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/CokerTors.lean

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_d6.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_MaxIndep
import Definitions.hex_1b.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FullEnum
import Definitions.hex_70.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_IndexLe
import Definitions.hex_3e.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TorsSat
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


