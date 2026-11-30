-- Prove2me | Definitions.hex_f6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsInertiaLift
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsInertiaLift
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:51:50.313414+00:00
-- url     : https://prove2.me/theorems/f6db57a0-2eb4-5942-a624-dc213d7c1dc9
-- title:
--   Exists Inertia Lift
-- statement:
--   Definitions and structural lemmas for Exists Inertia Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsInertiaLift.lean

import Mathlib
import Definitions.hex_cc.hex_54.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_TorIsoId
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
import Definitions.hex_f7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationIntegerLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.CMRam GlobalTheory.FieldSize
open scoped nonZeroDivisors
namespace GlobalTheory.CMRam
end GlobalTheory.CMRam


