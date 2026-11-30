-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_pet_colI_9e9c58008e84
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:28:33.179597+00:00
-- url     : https://prove2.me/submissions/4c9f726f-4f6f-4ee9-9d6d-473335d791f0

import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.Inhab NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Classical.propDecidable
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (u) (x y : D.what₂.Mu u) : petH D (colI D u x) (colI D u y) = inner ℂ x y := by
  show inner ℂ (0 : HR D) 0 + inner ℂ (lp.single 2 u x) (lp.single 2 u y) = _
  rw [inner_zero_left, zero_add, lp.inner_single_left (G := fun u : D.what₂.Word => D.what₂.Mu u) u x]
  rw [lp.single_apply_self]
end Formalism.BasicNotions.Examples₂.NZ
