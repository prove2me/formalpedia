-- Prove2me | solution 1 for Formalism.L2.Th1.B.Det.pderiv_right_weierstrass_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T22:33:53.418476+00:00
-- url     : https://prove2.me/submissions/9dd11871-6ac1-4f46-95e8-3965ee509e6a

import Mathlib
import Definitions.hex_59.hex_19.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalA
import Definitions.hex_33.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementD
import Definitions.hex_22.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_Wp3ApplyEqSqMulSubSqMul
import Theorems.hex_c4.hex_e8.Thm_Formalism_L2_Th1_B_Det_pd_Xt_self
import Theorems.hex_1c.hex_69.Thm_Formalism_L2_Th1_B_Det_pd_Xt_ne
import Theorems.hex_a9.hex_ab.Thm_Formalism_L2_Th1_B_Det_wp3_apply_eq_sq_mul_sub_sq_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Det
open Formalism.InvariantFactorPaths.G7 (at1)
variable {K : Type} [Field K] [CharZero K]
local notation "A3" => MvPowerSeries (Fin 3) K
namespace Formalism.L2.Th1.B.Det
theorem _root_.solution (P : PowerSeries K) {j k : Fin 3} (h : j ≠ k) :
    pd k (wp3 P j k) = MvPowerSeries.X j ^ 2 * dXt P k - 2 * MvPowerSeries.X k * Xt P j := by
  rw [wp3_apply_eq_sq_mul_sub_sq_mul]
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_X_self,
    MvPowerSeries.pderiv_X, Pi.single_eq_of_ne h, pd_Xt_self, pd_Xt_ne P h, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring
end Formalism.L2.Th1.B.Det
