-- Prove2me | solution 1 for GlobalTheory.CharLogOfChar.coeff_single_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T04:58:21.946149+00:00
-- url     : https://prove2.me/submissions/2079b94d-0036-4155-8160-4c5ae30eaf05

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntProdRename
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_29.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartCharacterIsLogarithm
import Theorems.hex_d9.hex_16.Thm_GlobalTheory_CharLogOfChar_cc_pderiv
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_e4.hex_79.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_pderiv_subst
import Theorems.hex_18.hex_8c.Thm_GlobalTheory_FormalCalc_constantCoeff_subst_of_zero
import Theorems.hex_9c.hex_16.Thm_GlobalTheory_FormalCalc_pderiv_subst
import Theorems.hex_eb.hex_96.Thm_GlobalTheory_FormalLog_pderiv_subst
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_52.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CharLogOfChar
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth GlobalTheory.FormalCalc
variable {C : Type} [Field C]
namespace GlobalTheory.CharLogOfChar
theorem _root_.solution {σ τ : Type} [Fintype σ] {a : σ → MvPowerSeries τ C}
    (ha : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ C) (i : τ) :
    coeff (Finsupp.single i 1) (subst a f) =
      ∑ s, coeff (Finsupp.single s 1) f * coeff (Finsupp.single i 1) (a s) := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  rw [← cc_pderiv, pderiv_subst hs, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, constantCoeff_subst_of_zero hs ha, cc_pderiv, cc_pderiv]
  rfl
end GlobalTheory.CharLogOfChar
