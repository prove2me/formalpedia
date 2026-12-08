-- Prove2me | Definitions.hex_10.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T02:13:21.941784+00:00
-- url     : https://prove2.me/theorems/107a36e7-a1cc-524b-a89f-95aaf7316025
-- title:
--   Val Le Of VK
-- statement:
--   Definitions and structural lemmas for Val Le Of VK, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/ValLeOfVK.lean

import Definitions.hex_8b.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_XiStepNOfP
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.MainNotions.Pf14 Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Formalism.MainNotions.TestSideCounting


