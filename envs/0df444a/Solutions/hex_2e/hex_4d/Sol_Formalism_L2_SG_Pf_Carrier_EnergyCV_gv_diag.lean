-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.EnergyCV.gv_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:22:35.220031+00:00
-- url     : https://prove2.me/submissions/10708a7b-a5fa-4621-8974-e04e3a7fe10f

import Mathlib
import Definitions.hex_6a.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPlace
import Definitions.hex_3a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyCV
import Theorems.hex_23.hex_1b.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_norm_dl_diag
import Theorems.hex_ee.hex_9d.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_xN_last

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open scoped ENNReal NNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyCV
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyPf
  Formalism.L2.SG.Pf.Carrier.EnergyPlace
variable {r : ℕ}
namespace Formalism.L2.SG.Pf.Carrier.EnergyCV
theorem _root_.solution (T T' : ℝ) (c : Fin (r + 1) → ℂ) :
    Gv T T' (Matrix.diagonal c) = (∏ i ∈ Finset.range r, xN c i) ^ 2 * (‖c (Fin.last r)‖ ^ 2 - T * T') := by
  unfold Gv
  rw [norm_dl_diag c (r + 1) le_rfl, norm_dl_diag c r (by omega), Finset.prod_range_succ, xN_last]
  ring
end Formalism.L2.SG.Pf.Carrier.EnergyCV
