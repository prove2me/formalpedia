-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Sw.lIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:09:40.562861+00:00
-- url     : https://prove2.me/submissions/11853966-9ea5-4ccc-9819-07528413b383

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHSwA
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLIso
import Theorems.hex_67.hex_34.Thm_Formalism_L2_SG_Pf_BH_Sw_lm_mem
import Theorems.hex_00.hex_69.Thm_Formalism_L2_SG_Pf_BH_Sw_lm_surj
import Theorems.hex_b0.hex_d7.Thm_Formalism_L2_SG_Pf_BH_Sw_lm_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.Sw
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.MainNotions.BridgeCSB Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.BH.Sw
theorem _root_.solution : LIso := fun k r => ⟨fun v hv => lm_mem hv, fun Y hY => lm_surj hY, fun v hv => lm_norm hv⟩
end Formalism.L2.SG.Pf.BH.Sw
