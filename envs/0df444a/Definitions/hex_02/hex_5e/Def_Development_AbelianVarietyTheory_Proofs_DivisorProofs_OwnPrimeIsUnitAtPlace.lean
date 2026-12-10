-- Prove2me | Definitions.hex_02.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OwnPrimeIsUnitAtPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OwnPrimeIsUnitAtPlace
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T09:51:28.648777+00:00
-- url     : https://prove2.me/theorems/025ecc08-742c-57de-a76c-ede9736a870c
-- title:
--   Own Prime Is Unit At Place
-- statement:
--   Definitions and structural lemmas for Own Prime Is Unit At Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OwnPrimeIsUnitAtPlace.lean

import Mathlib
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase
open NumberField IsDedekindDomain Formalism.BasicNotions
namespace GlobalTheory.BigOn.Exp.SerBase
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
end GlobalTheory.BigOn.Exp.SerBase


