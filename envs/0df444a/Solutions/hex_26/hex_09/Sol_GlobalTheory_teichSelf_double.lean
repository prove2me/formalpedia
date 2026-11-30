-- Prove2me | solution 1 for GlobalTheory.teichSelf_double
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:45:15.106565+00:00
-- url     : https://prove2.me/submissions/d141b9aa-5c94-40fb-b727-18c7fa567951

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralEndOfLadicActionLimitStatement
import Definitions.hex_4e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FrobeniusLiftEmbeddingsUnitStatement
import Definitions.hex_ca.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointTeichmullerEndSelfConjugatePlace
import Theorems.hex_e2.hex_a4.Thm_GlobalTheory_teichSelf_intS_mul
import Theorems.hex_8e.hex_2e.Thm_GlobalTheory_teichSelf_intS_X
import Theorems.hex_b9.hex_f5.Thm_GlobalTheory_teichSelf_intS_subst
import Theorems.hex_59.hex_b3.Thm_GlobalTheory_teichSelf_subst_mvExp
import Theorems.hex_a6.hex_af.Thm_GlobalTheory_teichSelf_mvExp_add
import Theorems.hex_05.hex_ed.Thm_GlobalTheory_teichSelf_cc_endP
import Theorems.hex_b9.hex_c0.Thm_GlobalTheory_teichSelf_subst_endP
import Theorems.hex_2c.hex_22.Thm_GlobalTheory_teichSelf_cc_pair
import Theorems.hex_87.hex_a7.Thm_GlobalTheory_teichSelf_subst_hAt
import Theorems.hex_41.hex_01.Thm_GlobalTheory_teichSelf_endP_col
import Theorems.hex_40.hex_e4.Thm_GlobalTheory_teichSelf_hAt_col
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
import Theorems.hex_6a.hex_5b.Thm_GlobalTheory_ActLimit_TendsS_subst
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_symm_apply
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inl
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inr
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (dd d d' : ℕ) (I I' : Fin 2 → Type) (X : RawChart C d I (Fin dd)) (X' : RawChart C d' I' (Fin 2 × Fin dd)), (∀ i, MvPowerSeries.constantCoeff (X.lg i) = 0) → (∀ i, MvPowerSeries.constantCoeff (X.ex i) = 0) → MvPowerSeries.constantCoeff X.h = 0 → (X'.lg = fun x => inCol x.1 (X.lg x.2)) → (X'.ex = fun x => inCol x.1 (X.ex x.2)) → X'.h = ∑ col, hCol col X.h → ∀ M M' : Matrix (Fin dd) (Fin dd) C, IsEnd X V M M' → IsEnd X' V (fun x y => if x.1 = y.1 then M x.2 y.2 else 0) (fun x y => if x.1 = y.1 then M' x.2 y.2 else 0) := by
  intro C _ _ V dd d d' I I' X X' hlg hex hh e1 e2 e3 M M' ⟨h1, h2, h3⟩
  have one : ∀ T : Matrix (Fin dd) (Fin dd) C,
      (∀ i, IntS V (endP X T (MvPowerSeries.X : Fin dd → MvPowerSeries (Fin dd) C) i)) →
      ∀ x, IntS V (endP X' (fun x y => if x.1 = y.1 then T x.2 y.2 else 0)
        (MvPowerSeries.X : _ → MvPowerSeries (Fin 2 × Fin dd) C) x) := by
    intro T hT x
    rw [teichSelf_endP_col X X' hlg e1 e2 T _ (fun _ => MvPowerSeries.constantCoeff_X _)]
    have c : ∀ y : Fin dd, MvPowerSeries.constantCoeff
        (MvPowerSeries.X (x.1, y) : MvPowerSeries (Fin 2 × Fin dd) C) = 0 := fun _ => MvPowerSeries.constantCoeff_X _
    have := teichSelf_intS_subst _ c (fun _ => teichSelf_intS_X _) (hT x.2)
    rw [teichSelf_subst_endP X hlg T _ (fun _ => MvPowerSeries.constantCoeff_X _) _ c] at this
    simpa only [MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero c)] using this
  refine ⟨one M h1, one M' h2, ?_⟩
  have cg : ∀ (κ : Type) (j : Fin 2) (i : κ), MvPowerSeries.constantCoeff (gp C κ j i) = 0 :=
    fun _ _ _ => MvPowerSeries.constantCoeff_X _
  have hlg' : ∀ i, MvPowerSeries.constantCoeff (X'.lg i) = 0 := by
    intro i
    rw [e1]
    exact constantCoeff_subst_zero (fun _ => MvPowerSeries.constantCoeff_X _) (hlg _)
  have hex' : ∀ i, MvPowerSeries.constantCoeff (X'.ex i) = 0 := by
    intro i
    rw [e2]
    exact constantCoeff_subst_zero (fun _ => MvPowerSeries.constantCoeff_X _) (hex _)
  set D := hAt X (endP X M (gp C (Fin dd) (0 : Fin 2))) (gp C (Fin dd) 1) -
    hAt X (gp C (Fin dd) 0) (endP X M' (gp C (Fin dd) 1)) with hD
  have c1 := teichSelf_cc_endP X hlg hex M _ (cg (Fin dd) 0)
  have c2 := teichSelf_cc_endP X hlg hex M' _ (cg (Fin dd) 1)
  have cD : MvPowerSeries.constantCoeff D = 0 := by
    rw [hD, map_sub]
    unfold hAt
    rw [constantCoeff_subst_zero (teichSelf_cc_pair _ _ c1 (cg _ 1)) hh,
      constantCoeff_subst_zero (teichSelf_cc_pair _ _ (cg _ 0) c2) hh, sub_zero]
  let φ : Fin 2 → Fin 2 × Fin dd → MvPowerSeries (Fin 2 × (Fin 2 × Fin dd)) C :=
    fun col p => MvPowerSeries.X (p.1, (col, p.2))
  have cφ : ∀ col p, MvPowerSeries.constantCoeff (φ col p) = 0 := fun _ _ => MvPowerSeries.constantCoeff_X _
  have key : hAt X' (endP X' (fun x y => if x.1 = y.1 then M x.2 y.2 else 0) (gp C (Fin 2 × Fin dd) (0 : Fin 2)))
        (gp C (Fin 2 × Fin dd) 1) -
      hAt X' (gp C (Fin 2 × Fin dd) 0)
        (endP X' (fun x y => if x.1 = y.1 then M' x.2 y.2 else 0) (gp C (Fin 2 × Fin dd) 1)) =
      ∑ col, MvPowerSeries.subst (φ col) D := by
    rw [teichSelf_hAt_col X X' e3 _ _ (teichSelf_cc_endP X' hlg' hex' (fun x y => if x.1 = y.1 then M x.2 y.2 else 0) _ (cg _ 0)) (cg _ 1),
      teichSelf_hAt_col X X' e3 _ _ (cg _ 0) (teichSelf_cc_endP X' hlg' hex' (fun x y => if x.1 = y.1 then M' x.2 y.2 else 0) _ (cg _ 1)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun col _ => ?_
    have hφ := MvPowerSeries.hasSubst_of_constantCoeff_zero (cφ col)
    have eg : ∀ (j : Fin 2) (y : Fin dd), MvPowerSeries.subst (φ col) (gp C (Fin dd) j y) =
        gp C (Fin 2 × Fin dd) j (col, y) := fun j y => MvPowerSeries.subst_X hφ _
    rw [hD, ← MvPowerSeries.coe_substAlgHom hφ, map_sub, MvPowerSeries.coe_substAlgHom hφ,
      teichSelf_subst_hAt X _ _ c1 (cg _ 1) _ (cφ col), teichSelf_subst_hAt X _ _ (cg _ 0) c2 _ (cφ col)]
    simp only [teichSelf_subst_endP X hlg _ _ (cg _ _) _ (cφ col), eg,
      teichSelf_endP_col X X' hlg e1 e2 _ _ (cg _ _)]
  rw [key, Fin.sum_univ_two, teichSelf_mvExp_add (constantCoeff_subst_zero (cφ 0) cD)
    (constantCoeff_subst_zero (cφ 1) cD), ← teichSelf_subst_mvExp _ (cφ 0) cD, ← teichSelf_subst_mvExp _ (cφ 1) cD]
  exact teichSelf_intS_mul (teichSelf_intS_subst _ (cφ 0) (fun _ => teichSelf_intS_X _) h3)
    (teichSelf_intS_subst _ (cφ 1) (fun _ => teichSelf_intS_X _) h3)
end GlobalTheory
