-- Prove2me | Definitions.hex_d2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VAddNonnegOfIsIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VAddNonnegOfIsIntegral
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:04:27.650097+00:00
-- url     : https://prove2.me/theorems/d2eb5f1b-39ed-55b0-abf5-3d982db76d96
-- title:
--   VAdd Nonneg Of Is Integral
-- statement:
--   Definitions and structural lemmas for VAdd Nonneg Of Is Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VAddNonnegOfIsIntegral.lean

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_c2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotDvdTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
namespace GlobalTheory.SeenHalf
variable {D : D7}
end GlobalTheory.SeenHalf


