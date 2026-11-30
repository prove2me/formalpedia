-- Prove2me | Definitions.hex_4b.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ConstOfChar
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ConstOfChar
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:17:39.796146+00:00
-- url     : https://prove2.me/theorems/4b2a2e71-ca2e-5f9d-94ed-fb1a2650e975
-- title:
--   Const Of Char
-- statement:
--   Definitions and structural lemmas for Const Of Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ConstOfChar.lean

import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_8e.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ConstOfAlg
import Definitions.hex_19.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NotIrrOfChar
import Definitions.hex_f7.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsCoordOfNotMatIrr
import Definitions.hex_6e.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ZetaReducibleRepEqSubInvAndIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial IsLocalRing UpperTheory.V.U3 UpperTheory.V.Pr


