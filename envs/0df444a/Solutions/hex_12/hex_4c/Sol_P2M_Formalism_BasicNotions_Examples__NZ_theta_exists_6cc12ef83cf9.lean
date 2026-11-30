-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_theta_exists_6cc12ef83cf9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:40:47.226794+00:00
-- url     : https://prove2.me/submissions/ce2c1fea-02d7-4b19-bcb9-db6502852cfe

import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Theorems.hex_76.hex_e4.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_row_56d53ecc3be3
import Theorems.hex_9f.hex_fe.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_io_052321fee2d2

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
theorem _root_.solution : ∃ X : ThetaX D, X.TieRowIsom ∧ X.TieIo :=
  ⟨thetaFull D, thetaFull_row D, thetaFull_io D⟩
end Formalism.BasicNotions.Examples₂.NZ
