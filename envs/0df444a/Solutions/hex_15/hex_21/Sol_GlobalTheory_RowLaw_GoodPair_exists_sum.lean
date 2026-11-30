-- Prove2me | solution 1 for GlobalTheory.RowLaw.GoodPair.exists_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:10:12.877303+00:00
-- url     : https://prove2.me/submissions/3e9799fb-27f2-4b59-aca1-72fb15c70ae4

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
import Theorems.hex_16.hex_af.Thm_GlobalTheory_RowLaw_GoodPair_hAt_add
import Theorems.hex_62.hex_34.Thm_GlobalTheory_RowLaw_GoodPair_hAt_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_b5.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_RawChart_add_mem
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_4a.hex_ea.Thm_Formalism_L2_FormalSeriesBounds_van_univ
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3b.hex_34.Thm_GlobalTheory_RowLaw_AddCurve_formalAdd_const
import Theorems.hex_31.hex_4e.Thm_GlobalTheory_RowLaw_AddCurve_intS_addP
import Theorems.hex_ef.hex_af.Thm_GlobalTheory_RowLaw_AddCurve_lg_addP
import Theorems.hex_28.hex_36.Thm_GlobalTheory_RowLaw_AddCurve_lg_const
import Theorems.hex_58.hex_7a.Thm_GlobalTheory_RowLaw_AddCurve_subst_eq_zero_of_van
import Theorems.hex_62.hex_97.Thm_GlobalTheory_RowLaw_CvEnd_lg_const
import Theorems.hex_b0.hex_0c.Thm_GlobalTheory_RowLaw_CvGroup_add_mem
import Theorems.hex_f8.hex_76.Thm_GlobalTheory_RowLaw_CvGroup_lg_const
import Theorems.hex_76.hex_62.Thm_GlobalTheory_RowVal_intS_zero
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
theorem _root_.solution [CharZero C] (H : RLaw X V) {τ : Type} {a : ℕ → κ → MvPowerSeries τ C} {b : κ → MvPowerSeries τ C}
    (ha : ∀ j i, constantCoeff (a j i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hai : ∀ j i, IntS V (a j i)) (hbi : ∀ i, IntS V (b i)) (n : ℕ) :
    ∃ S : κ → MvPowerSeries τ C, (∀ i, constantCoeff (S i) = 0) ∧ (∀ i, IntS V (S i)) ∧
      (∀ i, subst S (X.lg i) = ∑ j ∈ Finset.range n, subst (a j) (X.lg i)) ∧
      ∑ j ∈ Finset.range n, hAt X (a j) b - hAt X S b ∈ logInt V τ := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ => map_zero _, fun _ => intS_zero, fun i => ?_, ?_⟩
    · rw [Finset.sum_range_zero]
      exact AddCurve.subst_eq_zero_of_van (fun _ => map_zero _) (fun _ _ => rfl) (van_univ (lg_const H i))
    · rw [hAt_zero H hb]; simp
  | succ n ih =>
    obtain ⟨S, h0, hi, hl, hh⟩ := ih
    refine ⟨addP X S (a n), AddCurve.formalAdd_const H h0 (ha n), AddCurve.intS_addP H h0 (ha n) hi (hai n),
      fun i => ?_, ?_⟩
    · rw [AddCurve.lg_addP H h0 (ha n), hl, Finset.sum_range_succ]
    · have := add_mem hh (hAt_add H h0 (ha n) hb hi (hai n) hbi)
      rw [Finset.sum_range_succ]
      convert this using 1
      ring
end GlobalTheory.RowLaw.GoodPair
