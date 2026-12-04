-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.EnergyCV.map_phiE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:24:26.731787+00:00
-- url     : https://prove2.me/submissions/599f9b3d-575e-4139-bc71-edda36c81943

import Mathlib
import Definitions.hex_6a.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPlace
import Definitions.hex_3a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyCV
import Theorems.hex_21.hex_54.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_map_scaled_coordinates_pi
import Theorems.hex_05.hex_54.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_pi_smul_const
import Theorems.hex_71.hex_c9.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_map_coordinate_change_volume
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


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
theorem _root_.solution (lam : Fin r → ℝ) (hlam : ∀ a, 0 < lam a) :
    (dcC (r := r)).map (PhiE lam hlam) = (∏ i, (cN lam i : ℝ≥0∞)) • (volume : Measure ((Fin r → ℂ) × ℂ)) := by
  rw [PhiE, MeasurableEquiv.coe_trans, ← Measure.map_map (e2 (r := r)).measurable (e1 lam hlam).measurable, map_scaled_coordinates_pi,
    pi_smul_const, Measure.map_smul, map_coordinate_change_volume]
end Formalism.L2.SG.Pf.Carrier.EnergyCV
