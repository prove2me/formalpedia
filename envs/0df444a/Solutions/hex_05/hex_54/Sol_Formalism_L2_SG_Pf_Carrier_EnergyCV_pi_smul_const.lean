-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.EnergyCV.pi_smul_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:15:40.121362+00:00
-- url     : https://prove2.me/submissions/69c8778a-8f0e-40e5-af40-d76cfb212cbf

import Mathlib
import Definitions.hex_6a.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPlace
import Definitions.hex_3a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyCV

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
theorem _root_.solution (c : Fin (r + 1) → ℝ≥0) :
    Measure.pi (fun i => c i • (volume : Measure ℂ)) =
      (∏ i, (c i : ℝ≥0∞)) • Measure.pi (fun _ : Fin (r + 1) => (volume : Measure ℂ)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
end Formalism.L2.SG.Pf.Carrier.EnergyCV
