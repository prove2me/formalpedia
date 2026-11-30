-- Prove2me | Definitions.hex_c6.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_POrderIdealIndexExtension
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_POrderIdealIndexExtension
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T05:41:06.83106+00:00
-- url     : https://prove2.me/theorems/c672eee3-38f8-4255-b84c-bbc82ca981b9
-- title:
--   POrder Ideal Index Extension
-- statement:
--   Definitions and structural lemmas for POrder Ideal Index Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/POrderIdealIndexExtension.lean

import Mathlib
import Definitions.hex_f5.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PInvertibleIdealIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
namespace OrderIdealIndexExtensionAlt
variable {L : Type} [Field L]
variable [NumberField L] {B : Subring L} [Module.Finite ℤ B]
end OrderIdealIndexExtensionAlt
end
end GroundTheory.Heights₂.Heights


