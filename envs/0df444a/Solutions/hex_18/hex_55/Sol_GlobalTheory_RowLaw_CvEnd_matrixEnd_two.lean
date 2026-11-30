-- Prove2me | solution 1 for GlobalTheory.RowLaw.CvEnd.matrixEnd_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:18:16.530494+00:00
-- url     : https://prove2.me/submissions/195b5ba5-9aa2-4ee4-8ea8-a8289f3cc1cc

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Theorems.hex_37.hex_63.Thm_GlobalTheory_RowLaw_CvEnd_matrixEnd_const
import Theorems.hex_aa.hex_55.Thm_GlobalTheory_RowLaw_CvEnd_lg_endP
import Theorems.hex_df.hex_88.Thm_GlobalTheory_RowLaw_CvEnd_lg_two
import Theorems.hex_6a.hex_11.Thm_GlobalTheory_RowLaw_CvEnd_one_le_weightedOrder_expMulLog
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_89.hex_72.Thm_Formalism_L2_FormalSeriesBounds_RawChart_sum_mem
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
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
theorem _root_.solution (H : RLaw X V) (M : Matrix κ κ C) {τ : Type} {w : τ → ℕ} {b : κ → MvPowerSeries τ C}
    (hb : ∀ i, constantCoeff (b i) = 0) (hw : ∀ i, b i ∈ ordGe C w 1) (i : κ) :
    endP X M b i - ∑ y, M i y • b y ∈ ordGe C w 2 := by
  have h1 := lg_two H (matrixEnd_const H M hb) (one_le_weightedOrder_expMulLog H M hb hw) i
  rw [lg_endP H M hb] at h1
  have h2 : ∑ y, M i y • (subst b (X.lg y) - b y) ∈ ordGe C w 2 :=
    Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (lg_two H hb hw y)
  have h3 := Submodule.sub_mem _ h2 h1
  simp only [smul_sub, Finset.sum_sub_distrib] at h3
  convert h3 using 1
  ring
end GlobalTheory.RowLaw.CvEnd
