-- Prove2me | solution 1 for GlobalTheory.RowLaw.CvEnd.dz_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:51:15.637528+00:00
-- url     : https://prove2.me/submissions/1e2ec876-421d-4511-8694-c64945f10b71

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Theorems.hex_4e.hex_61.Thm_GlobalTheory_RowLaw_CvEnd_ordGe_zero
import Theorems.hex_c6.hex_59.Thm_GlobalTheory_RowLaw_CvEnd_ordGe_mul
import Theorems.hex_a9.hex_02.Thm_GlobalTheory_RowLaw_CvEnd_dz_of_two
import Theorems.hex_28.hex_5c.Thm_GlobalTheory_RowLaw_CvEnd_dz_X_mul
import Theorems.hex_37.hex_63.Thm_GlobalTheory_RowLaw_CvEnd_matrixEnd_const
import Theorems.hex_6a.hex_11.Thm_GlobalTheory_RowLaw_CvEnd_one_le_weightedOrder_expMulLog
import Theorems.hex_18.hex_55.Thm_GlobalTheory_RowLaw_CvEnd_matrixEnd_two
import Theorems.hex_55.hex_ec.Thm_GlobalTheory_RowLaw_CvEnd_hAt_two
import Theorems.hex_0a.hex_d3.Thm_GlobalTheory_RowLaw_CvEnd_gp_const
import Theorems.hex_cb.hex_ed.Thm_GlobalTheory_RowLaw_CvEnd_gp_ord
import Theorems.hex_35.hex_04.Thm_GlobalTheory_RowLaw_CvEnd_subst_gp
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
noncomputable section
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.CvEnd
open MvPowerSeries
variable {C : Type} [Field C]
variable {V : VF C} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {X : RawChart C d I κ}
namespace GlobalTheory.RowLaw.CvEnd
theorem _root_.solution (H : RLaw X V) (M : Matrix κ κ C) (i : κ) :
    dz i (hAt X (gp C κ (0 : Fin 2)) (endP X M (gp C κ 1))) = ∑ j, M j i • dz j X.h := by
  classical
  have h := dz_of_two i (hAt_two H (gp_const (0 : Fin 2)) (matrixEnd_const H M (gp_const 1))
    (one_le_weightedOrder_expMulLog H M (gp_const 1) gp_ord))
  rw [map_sub, sub_eq_zero, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := dz_of_two i (ordGe_mul (matrixEnd_two H M (gp_const (1 : Fin 2)) gp_ord j)
    (ordGe_zero (subst (gp C κ (0 : Fin 2)) (dz j X.h))))
  rw [sub_mul, map_sub, sub_eq_zero] at h2
  rw [h2, subst_gp, Finset.sum_mul, map_sum]
  unfold gp
  simp [dz_X_mul]
end GlobalTheory.RowLaw.CvEnd
