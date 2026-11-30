-- Prove2me | Definitions.hex_dd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsotropicOrthHyp
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsotropicOrthHyp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:48:03.816682+00:00
-- url     : https://prove2.me/theorems/dd9eca4c-330c-5373-a186-4cb1fb38f629
-- title:
--   Exists Isotropic Orth Hyp
-- statement:
--   Definitions and structural lemmas for Exists Isotropic Orth Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsotropicOrthHyp.lean

import Mathlib
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IsoOrthHyp
open Matrix
end GlobalTheory.IsoOrthHyp


