-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.EnergyKM.level_constant_mul_gamma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:21:25.389219+00:00
-- url     : https://prove2.me/submissions/471f1143-9637-4eb2-82e0-7edadcdf61c0

import Mathlib
import Definitions.hex_6a.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPlace
import Definitions.hex_99.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyKM
import Theorems.hex_69.hex_9c.Thm_Formalism_L2_SG_Pf_Carrier_EnergyKM_gam_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.Pf.Carrier
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyKM
namespace Formalism.L2.SG.Pf.Carrier.EnergyKM
theorem _root_.solution (r k : ℕ) (g rd : ℝ) (hg : 0 < g) (hrd : 0 < rd) :
    (2 : ℝ) ^ (r + 1) * (∏ a : Fin r, (((g / (2 * Real.pi)) ^ (2 * (r - a.val))) ^
      (2 * (Formalism.QuantumDeterminants.Mdim k r a - 1)))⁻¹) * Formalism.FourierDecayAlt.D.GamLev k r (Formalism.FourierDecayAlt.D.kapG g rd) (Formalism.FourierDecayAlt.D.deG g rd) 0 =
    rd ^ ((r + 1) + ∑ a : Fin r, 4 * (r - a.val) * (2 * (r - a.val) + k)) * g ^ (3 * (r + 1)) := by
  rw [gam_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hper : ∀ a : Fin r, (((g / (2 * Real.pi)) ^ (2 * (r - a.val))) ^ (2 * (Formalism.QuantumDeterminants.Mdim k r a - 1)))⁻¹ *
      Formalism.FourierDecayAlt.D.kapG g rd ^ (-((4 * (r - a.val) * (2 * (r - a.val) + k) : ℕ) : ℤ)) =
      rd ^ (4 * (r - a.val) * (2 * (r - a.val) + k)) := by
    intro a
    have hM : 2 * (r - a.val) * (2 * (Formalism.QuantumDeterminants.Mdim k r a - 1)) = 4 * (r - a.val) * (2 * (r - a.val) + k) := by
      unfold Formalism.QuantumDeterminants.Mdim
      rw [Nat.add_sub_cancel]
      ring
    rw [← pow_mul, hM, zpow_neg, zpow_natCast, ← mul_inv, ← mul_pow]
    unfold Formalism.FourierDecayAlt.D.kapG
    rw [show g / (2 * Real.pi) * (2 * Real.pi / (g * rd)) = rd⁻¹ by field_simp, inv_pow, inv_inv]
  rw [mul_div_assoc', mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun a _ => hper a),
    Finset.prod_pow_eq_pow_sum]
  unfold Formalism.FourierDecayAlt.D.deG
  rw [div_pow, div_div_eq_mul_div, pow_add]
  field_simp
  ring
end Formalism.L2.SG.Pf.Carrier.EnergyKM
