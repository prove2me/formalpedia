-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.HNL.continuous_uMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:25:01.088886+00:00
-- url     : https://prove2.me/submissions/3eb6254c-e081-4706-b1d1-560de2d71fa1

import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf.WFL.HNL
variable {n r : ℕ} {ε : Fin n → Bool} {e : Fin r → Fin n → ℂ} {z : Fin n → ℂ}
namespace Formalism.L2.SG.Pf.WFL.HNL
theorem _root_.solution : Continuous fun g : Formalism.REAL.UJ ε => uMat g :=
  Units.continuous_val.comp continuous_subtype_val
end Formalism.L2.SG.Pf.WFL.HNL
