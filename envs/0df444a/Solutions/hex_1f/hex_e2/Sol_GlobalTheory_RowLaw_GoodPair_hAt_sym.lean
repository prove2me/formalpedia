-- Prove2me | solution 1 for GlobalTheory.RowLaw.GoodPair.hAt_sym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:46:08.973101+00:00
-- url     : https://prove2.me/submissions/c1f1c043-19d0-4868-838d-b69f4f7f0ca1

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddCurveStableOfIntegralGaugedFormalGroupLaw
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Definitions.hex_5f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FrobeniusMemTypicalCurveSet
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_6b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GoodCurvesPairingMemMaxIdeal
import Theorems.hex_90.hex_88.Thm_GlobalTheory_RowLaw_GoodPair_ee_zero
import Theorems.hex_35.hex_08.Thm_GlobalTheory_RowLaw_GoodPair_ee_one
import Theorems.hex_ed.hex_d7.Thm_GlobalTheory_RowLaw_GoodPair_subst_hAt
import Theorems.hex_62.hex_d5.Thm_GlobalTheory_RowLaw_GoodPair_h_const
import Theorems.hex_de.hex_83.Thm_GlobalTheory_RowLaw_GoodPair_hAt_const
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ae.hex_1e.Thm_GlobalTheory_RowLaw_AddCurve_gp_const
import Theorems.hex_48.hex_09.Thm_GlobalTheory_RowLaw_AddCurve_pair_const
import Theorems.hex_0a.hex_d3.Thm_GlobalTheory_RowLaw_CvEnd_gp_const
import Theorems.hex_2b.hex_7a.Thm_GlobalTheory_RowVal_logInt_subst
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


attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_zero
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_one

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowLaw.CvEnd GlobalTheory.RowVal MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.GoodPair
variable {C : Type} [Field C]
variable {V : VF C} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {X : RawChart C d I κ}
namespace GlobalTheory.RowLaw.GoodPair
theorem _root_.solution [CharZero C] (H : RLaw X V) {τ : Type} {a b : κ → MvPowerSeries τ C}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hai : ∀ i, IntS V (a i)) (hbi : ∀ i, IntS V (b i)) : hAt X b a - hAt X a b ∈ logInt V τ := by
  have hc := AddCurve.pair_const ha hb
  have hS := hasSubst_of_constantCoeff_zero hc
  have h := logInt_subst hc (fun p => by split_ifs; exacts [hai _, hbi _])
    (F := hAt X (gp C κ (1 : Fin 2)) (gp C κ 0) - X.h)
    ⟨by rw [map_sub, hAt_const H (gp_const _) (gp_const _), h_const H, sub_zero], H.sy⟩
  rw [subst_sub hS, subst_hAt X (gp_const _) (gp_const _) hc] at h
  simp only [gp, subst_X hS] at h
  exact h
end GlobalTheory.RowLaw.GoodPair
