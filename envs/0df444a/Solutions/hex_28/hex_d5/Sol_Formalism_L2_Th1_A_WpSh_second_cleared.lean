-- Prove2me | solution 1 for Formalism.L2.Th1.A.WpSh.second_cleared
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T10:30:12.186676+00:00
-- url     : https://prove2.me/submissions/4551886c-4c99-4fd0-8d5b-6c16e1526dae

import Definitions.hex_f7.hex_45.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementI
import Definitions.hex_94.hex_2f.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementT
import Definitions.hex_8c.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_Laurent
import Definitions.hex_5f.hex_72.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_CurveSer
import Definitions.hex_d0.hex_65.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_WpShape
import Theorems.hex_20.hex_b9.Thm_Formalism_L2_Th1_A_WpSh_alg_second
import Theorems.hex_41.hex_66.Thm_Formalism_L2_Th1_A_WpSh_z_mul_zi
import Theorems.hex_40.hex_14.Thm_Formalism_L2_Th1_A_WpSh_uPow_neg_two
import Theorems.hex_a8.hex_61.Thm_Formalism_L2_Th1_A_WpSh_uPow_neg_four
import Theorems.hex_1d.hex_a4.Thm_Formalism_L2_Th1_A_WpSh_C_neg_two
import Theorems.hex_0f.hex_45.Thm_Formalism_L2_Th1_A_WpSh_C_neg_three
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_9c.hex_41.Thm_Formalism_L2_Th1_A_dL_uPow
import Theorems.hex_1c.hex_55.Thm_Formalism_L2_Th1_A_toL_injective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Formalism.L2.Th1.A.WpSh
variable {K : Type u} [Field K]
namespace Formalism.L2.Th1.A.WpSh
theorem _root_.solution {c : K} {r : K⟦X⟧}
    (h : dL (dL (uPow (-2) + toL r)) = 6 * (uPow (-2) + toL r) ^ 2 - HahnSeries.C c) :
    X ^ 2 * derivative K (derivative K r) = 12 * r + X ^ 2 * (6 * (r * r)) - X ^ 2 * C c := by
  rw [map_add, dL_uPow, dL_toL] at h
  rw [map_add, dL_mul, dL_C, dL_uPow, dL_toL] at h
  rw [C_neg_two, C_neg_three, uPow_neg_four, mul_zero, add_zero, uPow_neg_two] at h
  have e := alg_second (toL X) (uPow (-1)) (toL r) (toL (derivative K (derivative K r)))
    (HahnSeries.C c) z_mul_zi h
  apply toL_injective
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, HahnSeries.ofPowerSeries_C]
  linear_combination e
end Formalism.L2.Th1.A.WpSh
