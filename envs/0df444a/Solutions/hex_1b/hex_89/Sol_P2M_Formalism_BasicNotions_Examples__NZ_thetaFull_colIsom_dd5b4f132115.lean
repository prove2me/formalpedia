-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_colIsom_dd5b4f132115
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:38:13.063569+00:00
-- url     : https://prove2.me/submissions/a5a87feb-abe1-4c42-8a2e-81df89bc9a70

import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Theorems.hex_16.hex_b4.Thm_P2M_Formalism_BasicNotions_Examples__NZ_pet_colI_9e9c58008e84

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
theorem _root_.solution (u μ j) (x y : D.what₂.Mu u) :
    (thetaFull D).pet _ (((thetaFull D).colAF u μ j x : (thetaFull D).cusp _) : (thetaFull D).AF _)
      ((thetaFull D).colAF u μ j y) = inner ℂ x y := pet_colI D u x y
end Formalism.BasicNotions.Examples₂.NZ
