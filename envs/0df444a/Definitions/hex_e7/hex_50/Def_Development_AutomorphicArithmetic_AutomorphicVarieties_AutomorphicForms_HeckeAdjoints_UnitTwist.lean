-- Prove2me | Definitions.hex_e7.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_UnitTwist
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_UnitTwist
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T17:17:31.387918+00:00
-- url     : https://prove2.me/theorems/e750b6bc-d216-5fca-87b9-cc5f9513f1c6
-- title:
--   Unit Twist
-- statement:
--   Definitions and structural lemmas for Unit Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/UnitTwist.lean

import Definitions.hex_9a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_HasPairingOfHerm
import Definitions.hex_7f.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_OneScalar
import Definitions.hex_44.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_ExpoChar
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Host UpperTheory.V UpperTheory.V.TR UpperTheory.V.Af.Gk


