-- Prove2me | Definitions.hex_24.hex_fb.Def_Development_AutomorphicArithmetic_CharacterBoxes_FieldChi
-- name    : Development_AutomorphicArithmetic_CharacterBoxes_FieldChi
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T20:14:18.369435+00:00
-- url     : https://prove2.me/theorems/24fbc1a3-bc8c-4283-985f-1ef8dbf1c916
-- title:
--   Field Chi
-- statement:
--   Definitions and structural lemmas for Field Chi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/FieldChi.lean

import Definitions.hex_1c.hex_d5.Def_Development_AutomorphicArithmetic_CharacterBoxes_TwistForm
import Definitions.hex_55.hex_a4.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_ExistsHostAxEven
import Definitions.hex_92.hex_b4.Def_Development_AutomorphicArithmetic_CoprimeRanks_SecondSetNoRelation
import Definitions.hex_4a.hex_b4.Def_Development_AutomorphicArithmetic_CharacterBoxes_OrdAny
import Definitions.hex_f7.hex_23.Def_Development_AutomorphicArithmetic_CharacterBoxes_KerChiAny
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicArithmetic_CharacterBoxes_TwistAny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HC Formalism.FrobeniusOrbits UpperTheory.Top HostParam.Seam


