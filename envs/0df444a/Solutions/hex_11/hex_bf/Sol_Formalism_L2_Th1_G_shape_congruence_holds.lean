-- Prove2me | solution 1 for Formalism.L2.Th1.G.shape_congruence_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:49:16.694957+00:00
-- url     : https://prove2.me/submissions/e43ce314-afe3-4ad1-accc-b8afb72d3c16

import Definitions.hex_8a.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementS
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_c5.hex_31.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Several
import Theorems.hex_8d.hex_2b.Thm_Formalism_L2_Th1_G_linSubHom_apply
import Theorems.hex_ab.hex_04.Thm_Formalism_L2_Th1_G_linSub_C
import Theorems.hex_71.hex_5a.Thm_Formalism_L2_Th1_G_cc_sqSum
import Theorems.hex_ac.hex_54.Thm_Formalism_L2_Th1_G_jetsIn_linSub
import Theorems.hex_7b.hex_22.Thm_Formalism_L2_Th1_G_linSub_mvExp
import Theorems.hex_2b.hex_e9.Thm_Formalism_L2_Th1_C_mvExp_add
import Theorems.hex_fe.hex_f9.Thm_Formalism_L2_Th1_G_jetsIn_C
import Theorems.hex_56.hex_d0.Thm_Formalism_L2_Th1_G_jetsIn_mul
import Theorems.hex_96.hex_75.Thm_Formalism_L2_Th1_G_jetsIn_mvExp
import Theorems.hex_2f.hex_44.Thm_Formalism_L2_Th1_G_jetsIn_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
namespace Formalism.L2.Th1.G
theorem _root_.solution : ShapeCong := by
  intro K _ _ _ n m _ _ S0 th c A be Q2 h2 hS hA hbe hQ0 hQ hlin J hJ
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  have hr : S0 * th / 2 ∈ unitBall K := by
    change ‖S0 * th / 2‖ ≤ 1
    rw [norm_div, h2, div_one]
    exact hS
  have c1 : MvPowerSeries.constantCoeff (-(MvPowerSeries.C (S0 / 2) * sqSum c)) = 0 := by
    rw [map_neg, map_mul, cc_sqSum, mul_zero, neg_zero]
  have c2 : MvPowerSeries.constantCoeff ((-S0) • be) = 0 := by
    rw [MvPowerSeries.smul_eq_C_mul, map_mul, hbe, mul_zero]
  have c3 : MvPowerSeries.constantCoeff (-(MvPowerSeries.C (S0 * th / 2) * Q2)) = 0 := by
    rw [map_neg, map_mul, hQ0, mul_zero, neg_zero]
  have e : linSub A (-(MvPowerSeries.C (S0 / 2) * sqSum c)) =
      (-S0) • be + -(MvPowerSeries.C (S0 * th / 2) * Q2) := by
    rw [← linSubHom_apply, map_neg, map_mul, linSubHom_apply, linSubHom_apply, linSub_C, hlin,
      MvPowerSeries.smul_eq_C_mul]
    have e1 : (MvPowerSeries.C (-S0) : MvPowerSeries m K) =
        -(MvPowerSeries.C (S0 / 2) * MvPowerSeries.C 2) := by
      rw [← map_mul, ← map_neg, div_mul_cancel₀ _ h20]
    have e2 : (MvPowerSeries.C (S0 * th / 2) : MvPowerSeries m K) =
        MvPowerSeries.C (S0 / 2) * MvPowerSeries.C th := by
      rw [← map_mul]
      congr 1
      ring
    rw [e1, e2]
    ring
  refine ⟨mvExp (-(MvPowerSeries.C (S0 * th / 2) * Q2)) * linSub A J, ?_, ?_⟩
  · exact jetsIn_mul (R := unitBall K)
      (jetsIn_mvExp c3 (jetsIn_neg (jetsIn_mul (jetsIn_C hr) hQ))) (jetsIn_linSub hA hJ)
  · rw [← linSubHom_apply, map_mul, linSubHom_apply, linSubHom_apply, linSub_mvExp A c1, e,
      mvExp_add c2 c3, mul_assoc]
end Formalism.L2.Th1.G
