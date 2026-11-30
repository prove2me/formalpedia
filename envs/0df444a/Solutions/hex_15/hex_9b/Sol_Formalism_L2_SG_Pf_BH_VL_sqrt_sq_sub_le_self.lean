-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.VL.sqrt_sq_sub_le_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:34:59.800429+00:00
-- url     : https://prove2.me/submissions/120d54a2-9637-4431-b70a-86ac1d8c8b57

import Mathlib
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_17.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolLim
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.VL
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.BH.VL
theorem _root_.solution {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) : Real.sqrt (s ^ 2 - R) ≤ s := by
  calc Real.sqrt (s ^ 2 - R) ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = s := Real.sqrt_sq hs.le
end Formalism.L2.SG.Pf.BH.VL
