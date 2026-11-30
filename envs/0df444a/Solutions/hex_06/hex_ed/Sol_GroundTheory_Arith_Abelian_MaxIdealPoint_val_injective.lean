-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.MaxIdealPoint.val_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:36:16.594095+00:00
-- url     : https://prove2.me/submissions/afdfe70f-0fc4-46ff-82f3-03cc574627d0

import Mathlib
import Definitions.hex_a3.hex_10.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
import Definitions.hex_ed.hex_3b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
variable [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
variable {F : FormalGroup 𝒪}
open GroundTheory.Arith.Abelian.MaxIdealPoint
omit [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
namespace GroundTheory.Arith.Abelian.MaxIdealPoint
theorem _root_.solution : Function.Injective (val : MaxIdealPoint F → 𝒪) := fun _ _ => ext
end GroundTheory.Arith.Abelian.MaxIdealPoint
