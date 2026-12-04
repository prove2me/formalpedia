-- Prove2me | solution 1 for Formalism.L2.AlgTh.column_bound_of_paths
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:25:11.702693+00:00
-- url     : https://prove2.me/submissions/13aff352-9340-468a-b40e-8551ba669088

import Definitions.hex_27.hex_91.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementStep
import Definitions.hex_25.hex_67.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_ValuationOfEntryBounds
import Definitions.hex_c6.hex_fe.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormEqOneOfNotMem
import Definitions.hex_d7.hex_40.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_PairBoundsBalanceCondition
import Definitions.hex_50.hex_50.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ColumnBoundOfPaths
import Theorems.hex_1c.hex_f9.Thm_Formalism_AtG_UnitPeriodBounds_perBd_mono
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_ba.hex_30.Thm_Formalism_DworkPowerSeriesWeights_norm_l_pos
import Theorems.hex_60.hex_f7.Thm_Formalism_EigenvalueLevelCeiling_ramBasic
import Theorems.hex_2f.hex_4d.Thm_Formalism_FG_CoefficientBoundsFormalGroupWitt_main
import Theorems.hex_01.hex_32.Thm_Formalism_FG_FunctionalEquationHom_main
import Theorems.hex_57.hex_87.Thm_Formalism_FG_HeightVAux_main
import Theorems.hex_75.hex_6d.Thm_Formalism_FG_InjVAux_main
import Theorems.hex_d2.hex_e0.Thm_Formalism_FG_InvIntVAux_main
import Theorems.hex_fa.hex_ff.Thm_Formalism_FG_KeyVAux_main
import Theorems.hex_95.hex_11.Thm_Formalism_FG_ShiftFEAux_main
import Theorems.hex_b3.hex_d0.Thm_Formalism_L2_DIV_embeddingForces_holds
import Theorems.hex_fa.hex_34.Thm_Formalism_L2_DIV_valuation_of_entry_bounds
import Theorems.hex_be.hex_bf.Thm_Formalism_LT_FrobP_main
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.DivisionValues (vw PlOver)
open Formalism.L2.Indef (DefBase DefSide DefCols)
open Formalism.L2.DIV (PathData EmbAt IsExpansion ColsInt RowsInt LastInt UnitsInt StabDvd)
open Formalism.AtG (PerBd colRhs)
namespace Formalism.L2.AlgTh
theorem _root_.solution : ColBoundOfPaths := by
  intro K _ _ _ Bs Df Dc u t Nu w g _ pb Dg Rg hw hpb hG
  obtain ⟨ι, X, D, j1, hι, hX, hc, hr, hl, hu, hD, hgD, he⟩ := hG
  have hpl : Formalism.EigenvalueLevelCeiling.plc w = g := Formalism.L2.DIV.embeddingForces_holds K w g ι hι
  have hram : Formalism.EigenvalueLevelCeiling.ramw w = vw w (g : K) := by
    unfold Formalism.EigenvalueLevelCeiling.ramw
    rw [hpl]
  have hr1 : (1 : ℝ) ≤ (Formalism.EigenvalueLevelCeiling.ramw w : ℝ) := by exact_mod_cast (Formalism.EigenvalueLevelCeiling.ramBasic K w).2.1
  have hr0 : (Formalism.EigenvalueLevelCeiling.ramw w : ℝ) ≠ 0 := by linarith
  have hq0 : 0 < ‖(g : ℂ_[g])‖ := Formalism.DworkPowerSeriesWeights.norm_l_pos g
  have main : PerBd Dc u Nu t w (-(∑ j, (Dg j : ℝ) * (vw w pb : ℝ)) - (∑ j, Rg j) * (vw w (g : K) : ℝ)) := by
    refine Formalism.L2.DIV.valuation_of_entry_bounds Dc u t Nu w _ g ι X D j1
      (fun j => -((Dg j : ℝ) * (vw w pb : ℝ) / (Formalism.EigenvalueLevelCeiling.ramw w : ℝ)) - Rg j) hι hX hc hr hl hu hD ?_ ?_
    · intro π j
      have h := he π j
      rw [hι pb hpb, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, mul_assoc, ← Real.rpow_add hq0] at h
      have hpos : 0 < ‖(g : ℂ_[g])‖ ^ ((vw w pb : ℝ) / (Formalism.EigenvalueLevelCeiling.ramw w : ℝ) * (Dg j : ℝ) + Rg j) :=
        Real.rpow_pos_of_pos hq0 _
      have h2 : ‖X.e π j‖ ≤ (‖(g : ℂ_[g])‖ ^ ((vw w pb : ℝ) / (Formalism.EigenvalueLevelCeiling.ramw w : ℝ) * (Dg j : ℝ) + Rg j))⁻¹ := by
        rw [← one_div, le_div_iff₀ hpos]
        exact h
      rw [← Real.rpow_neg hq0.le] at h2
      refine h2.trans (le_of_eq ?_)
      congr 1
      ring
    · rw [padicValNat.eq_zero_of_not_dvd hgD, ← hram]
      have hterm : ∀ j, (Formalism.EigenvalueLevelCeiling.ramw w : ℝ) * (-((Dg j : ℝ) * (vw w pb : ℝ) / (Formalism.EigenvalueLevelCeiling.ramw w : ℝ)) - Rg j
          - ((0 : ℕ) : ℝ)) = -((Dg j : ℝ) * (vw w pb : ℝ)) - Rg j * (Formalism.EigenvalueLevelCeiling.ramw w : ℝ) := by
        intro j
        field_simp
        push_cast
        ring
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, Finset.sum_mul]
  exact ⟨main, fun Jx sx nn cg E0 h => Formalism.AtG.UnitPeriodBounds.perBd_mono h main⟩
end Formalism.L2.AlgTh
