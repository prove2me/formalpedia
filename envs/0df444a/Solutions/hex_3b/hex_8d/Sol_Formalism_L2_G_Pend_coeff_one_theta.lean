-- Prove2me | solution 1 for Formalism.L2.G.Pend.coeff_one_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:33:03.204992+00:00
-- url     : https://prove2.me/submissions/37fdfa8a-4015-42be-bbdd-5d8844ea6dc4

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_8d.hex_a0.Thm_Formalism_L2_G_Pend_cc_logF
import Theorems.hex_07.hex_3f.Thm_Formalism_L2_G_Pend_lg_pt
import Theorems.hex_e9.hex_c9.Thm_Formalism_L2_G_Pend_coeff_one_subst
import Theorems.hex_fe.hex_22.Thm_Formalism_L2_G_Pend_coeff_one_logF
import Theorems.hex_70.hex_d1.Thm_Formalism_L2_G_Pend_coeff_one_l
import Theorems.hex_df.hex_fe.Thm_Formalism_MainNotions_J_cc_logF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
namespace Formalism.L2.G.Pend
theorem _root_.solution (g : G1 p) (hOk : g.Ok) (c : ℂ_[p]) :
    PowerSeries.coeff 1 (g.pt (MvPowerSeries.C c * Formalism.MainNotions.GL3Theta.logF p) : PowerSeries ℂ_[p]) = c := by
  have hA0 : PowerSeries.constantCoeff (c • Formalism.MainNotions.GL3Theta.logF p) = 0 := by
    rw [PowerSeries.smul_eq_C_mul, map_mul, cc_logF, mul_zero]
  have hAe : (MvPowerSeries.C c * Formalism.MainNotions.GL3Theta.logF p : MvPowerSeries Unit ℂ_[p]) = c • Formalism.MainNotions.GL3Theta.logF p :=
    (MvPowerSeries.smul_eq_C_mul _ _).symm
  rw [hAe]
  have h4 := congrArg (PowerSeries.coeff 1) (lg_pt g hOk.2.2.1 hOk.2.2.2 hA0)
  rw [coeff_one_subst _ _ (PowerSeries.constantCoeff_subst_eq_zero hA0 _ hOk.2.2.1), coeff_one_l g hOk.2.1, one_mul,
    PowerSeries.coeff_smul, coeff_one_logF, smul_eq_mul, mul_one] at h4
  exact h4
end Formalism.L2.G.Pend
