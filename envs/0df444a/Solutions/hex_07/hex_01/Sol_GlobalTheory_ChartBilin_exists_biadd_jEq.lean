-- Prove2me | solution 1 for GlobalTheory.ChartBilin.exists_biadd_jEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:31:52.244605+00:00
-- url     : https://prove2.me/submissions/b30f8f07-4a37-4083-a56c-3f235fe11ef5

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_f5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalCompApplyEqMvPowerSeriesSubst
import Definitions.hex_fe.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PderivSecondEvFirstPointEqZero
import Definitions.hex_8e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetEqBilinearSeriesOfBiadditiveStatement
import Definitions.hex_21.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesJetEqCalculus
import Definitions.hex_ed.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalGroupLogEndomorphismLinear
import Definitions.hex_7a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsBiadditiveSeriesJetEqOfBiadditiveJet
import Theorems.hex_f5.hex_74.Thm_GlobalTheory_ChartBilin_nc1
import Theorems.hex_8a.hex_63.Thm_GlobalTheory_ChartBilin_nc2
import Theorems.hex_42.hex_aa.Thm_GlobalTheory_ChartBilin_nc3
import Theorems.hex_0d.hex_d5.Thm_GlobalTheory_ChartBilin_nc_add
import Theorems.hex_32.hex_f2.Thm_GlobalTheory_ChartBilin_germEv_germEv_two_points
import Theorems.hex_09.hex_b7.Thm_GlobalTheory_ChartBilin_evalPoints_comp
import Theorems.hex_12.hex_68.Thm_GlobalTheory_ChartBilin_evalPoints_formalGroupAdd
import Theorems.hex_2b.hex_b0.Thm_GlobalTheory_ChartBilin_evalPoints_coordinatePoint
import Theorems.hex_34.hex_13.Thm_P2M_GlobalTheory_ChartBilin_ev_add__9eaa01a7507f
import Theorems.hex_6e.hex_ae.Thm_GlobalTheory_ChartBilin_evalPoints_add
import Theorems.hex_83.hex_a6.Thm_GlobalTheory_ChartBilin_evalPoints_linear
import Theorems.hex_5b.hex_26.Thm_GlobalTheory_ChartBilin_ev_bilSer
import Theorems.hex_85.hex_bc.Thm_GlobalTheory_ChartBilin_ev_self2
import Theorems.hex_33.hex_7f.Thm_GlobalTheory_ChartBilin_germComp1_germComp1_eq_substitute
import Theorems.hex_15.hex_79.Thm_GlobalTheory_ChartBilin_germComp1_cancel_of_inverse
import Theorems.hex_83.hex_23.Thm_GlobalTheory_ChartBilin_germComp1_zero_of_noConstantCoeff
import Theorems.hex_55.hex_39.Thm_GlobalTheory_ChartBilin_bilSer_zero_left
import Theorems.hex_f5.hex_22.Thm_GlobalTheory_ChartBilin_bilSer_zero_right
import Theorems.hex_53.hex_cd.Thm_GlobalTheory_ChartBilin_bilSer_add_left
import Theorems.hex_af.hex_99.Thm_GlobalTheory_ChartBilin_bilSer_add_right
import Theorems.hex_2a.hex_b3.Thm_GlobalTheory_ChartBilin_bilSer_swap
import Theorems.hex_92.hex_4c.Thm_GlobalTheory_ChartBilin_bilSer_lin_right
import Theorems.hex_8c.hex_15.Thm_GlobalTheory_ChartBilin_bilSer_lin_left
import Theorems.hex_2e.hex_00.Thm_GlobalTheory_ChartBilin_eq_of_jEq_bilSer
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_ChartBilin_jEq_symm
import Theorems.hex_8c.hex_a2.Thm_GlobalTheory_ChartBilin_jEq_trans
import Theorems.hex_20.hex_7b.Thm_GlobalTheory_ChartBilin_jEq_of_eq
import Theorems.hex_98.hex_22.Thm_GlobalTheory_ChartBilin_jEq_ev
import Theorems.hex_3c.hex_09.Thm_GlobalTheory_ChartInv_exists_isInvPair
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_60.hex_3f.Thm_GlobalTheory_FormalLog_logSt
import Theorems.hex_8e.hex_c2.Thm_GlobalTheory_LogLinear_formalGroup_log_endomorphism_linear
import Theorems.hex_1c.hex_67.Thm_GlobalTheory_T_jetEq_bilinearSeries_of_biadditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_symm_apply
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inl
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inr



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin IsInvPair)
open GlobalTheory.ChartCmp GlobalTheory.FBMap
open GlobalTheory GlobalTheory.ChartBilin
variable {k : Type} [CommRing k] {d : ℕ}
namespace GlobalTheory.ChartBilin
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O) (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k] (m : ℕ), 2 ≤ m → ∀ g : PS k 2 d, Biadd m B k g → ∃ g' : PS k 2 d, (∀ m', Biadd m' B k g') ∧ JEq m g g' := by
  intro R _ d O _ _ B k _ _ _ m hm g hg
  set G : FGLaw k d := mapLaw (algebraMap R k) B.G with hG
  set A : OAct O G := mapAct (algebraMap R k) B.A with hA
  obtain ⟨ℓ, hℓ, hlin, hadd⟩ := GlobalTheory.FormalLog.logSt k d G
  obtain ⟨e, -, he, hle, hel⟩ := GlobalTheory.ChartInv.exists_isInvPair k d ℓ hℓ
    (by rw [hlin, Matrix.det_one]; exact isUnit_one)
  replace hℓ : NoConst ℓ := hℓ
  replace he : NoConst e := he
  have hF : NoConst (B.FK k) := G.const
  have hα : ∀ a, NoConst (B.actK k a) := A.const
  have hp : ∀ {n : ℕ} (j : Fin n), NoConst (pt k d j) := nc_pt
  have hlog : ∀ {n : ℕ} {u v : Pt k n d}, NoConst u → NoConst v →
      comp1 ℓ (addOf (B.FK k) u v) = comp1 ℓ u + comp1 ℓ v := by
    intro n u v hu hv
    have h0 : comp1 ℓ (addOf (B.FK k) (pt k (n := 2) d 0) (pt k (n := 2) d 1)) =
      comp1 ℓ (pt k (n := 2) d 0) + comp1 ℓ (pt k (n := 2) d 1) := hadd
    have hb := nc2 hu hv
    have h1 := congrArg (evP ![u, v]) h0
    rw [evalPoints_add hb, evalPoints_comp hb ℓ (nc_addOf hF (hp 0) (hp 1)), evalPoints_formalGroupAdd hb _ (hp 0) (hp 1),
      evalPoints_comp hb ℓ (hp 0), evalPoints_comp hb ℓ (hp 1), evalPoints_coordinatePoint hb, evalPoints_coordinatePoint hb] at h1
    exact h1
  have hexp : ∀ {n : ℕ} {u v : Pt k n d}, NoConst u → NoConst v →
      addOf (B.FK k) (comp1 e u) (comp1 e v) = comp1 e (u + v) := by
    intro n u v hu hv
    have h1 := hlog (nc_comp1 he hu) (nc_comp1 he hv)
    rw [germComp1_cancel_of_inverse he hle hu, germComp1_cancel_of_inverse he hle hv] at h1
    rw [← h1, germComp1_cancel_of_inverse hℓ hel (nc_addOf hF (nc_comp1 he hu) (nc_comp1 he hv))]
  have hact : ∀ (a : O) {n : ℕ} {u : Pt k n d}, NoConst u →
      comp1 ℓ (comp1 (B.actK k a) u) = lin (dLin (B.actK k a)) (comp1 ℓ u) := by
    intro a n u hu
    have h0 : comp1 ℓ (B.actK k a) = lin (dLin (B.actK k a)) ℓ :=
      funext (GlobalTheory.LogLinear.formalGroup_log_endomorphism_linear k d G ℓ (B.actK k a) hℓ hlin hadd (hα a) (A.hom a))
    rw [germComp1_germComp1_eq_substitute ℓ (hα a) hu, h0, evalPoints_linear (nc1 hu)]
    rfl
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : PS k 2 d, ∀ {n : ℕ} {u v : Pt k n d}, NoConst u → NoConst v →
      ev ![u, v] g₀ = ev ![comp1 e u, comp1 e v] g := by
    refine ⟨ev (n := 2) ![comp1 e (pt k d 0), comp1 e (pt k d 1)] g, ?_⟩
    intro n u v hu hv
    have hb := nc2 hu hv
    rw [germEv_germEv_two_points hb (nc_comp1 he (hp 0)) (nc_comp1 he (hp 1)), evalPoints_comp hb e (hp 0), evalPoints_comp hb e (hp 1),
      evalPoints_coordinatePoint hb, evalPoints_coordinatePoint hb]
    rfl
  have hb3 := nc3 (nc_comp1 he (hp (n := 3) 0)) (nc_comp1 he (hp (n := 3) 1)) (nc_comp1 he (hp (n := 3) 2))
  obtain ⟨β, hβ⟩ : ∃ β : Matrix (Fin d) (Fin d) k, JEq m g₀ (bilSer β (pt k (n := 2) d 0) (pt k d 1)) := by
    refine ⟨_, GlobalTheory.T.jetEq_bilinearSeries_of_biadditive k d m g₀ ?_ ?_⟩
    · have h1 := jEq_ev hb3 hg.add1
      rw [ev_add' hb3, germEv_germEv_two_points hb3 (nc_addOf hF (hp 0) (hp 1)) (hp 2), germEv_germEv_two_points hb3 (hp 0) (hp 2),
        germEv_germEv_two_points hb3 (hp 1) (hp 2), evalPoints_formalGroupAdd hb3 _ (hp 0) (hp 1), evalPoints_coordinatePoint hb3, evalPoints_coordinatePoint hb3, evalPoints_coordinatePoint hb3] at h1
      rw [hg₀ (nc_add (hp 0) (hp 1)) (hp 2), hg₀ (hp 0) (hp 2), hg₀ (hp 1) (hp 2), ← hexp (hp 0) (hp 1)]
      exact h1
    · have h1 := jEq_ev hb3 hg.add2
      rw [ev_add' hb3, germEv_germEv_two_points hb3 (hp 0) (nc_addOf hF (hp 1) (hp 2)), germEv_germEv_two_points hb3 (hp 0) (hp 1),
        germEv_germEv_two_points hb3 (hp 0) (hp 2), evalPoints_formalGroupAdd hb3 _ (hp 1) (hp 2), evalPoints_coordinatePoint hb3, evalPoints_coordinatePoint hb3, evalPoints_coordinatePoint hb3] at h1
      rw [hg₀ (hp 0) (nc_add (hp 1) (hp 2)), hg₀ (hp 0) (hp 1), hg₀ (hp 0) (hp 2), ← hexp (hp 1) (hp 2)]
      exact h1
  have hmain : ∀ {n : ℕ} {u v : Pt k n d}, NoConst u → NoConst v →
      JEq m (ev ![u, v] g) (bilSer β (comp1 ℓ u) (comp1 ℓ v)) := by
    intro n u v hu hv
    have hb := nc2 (nc_comp1 hℓ hu) (nc_comp1 hℓ hv)
    have h1 := jEq_ev hb hβ
    rw [hg₀ (nc_comp1 hℓ hu) (nc_comp1 hℓ hv), germComp1_cancel_of_inverse hℓ hel hu, germComp1_cancel_of_inverse hℓ hel hv,
      ev_bilSer hb, evalPoints_coordinatePoint hb, evalPoints_coordinatePoint hb] at h1
    exact h1
  have he0 := nc_comp1 he (hp (n := 2) 0)
  have he1 := nc_comp1 he (hp (n := 2) 1)
  have hb2 := nc2 he0 he1
  have hsym : β.transpose = β := by
    have h1 := jEq_ev hb2 hg.sym
    rw [germEv_germEv_two_points hb2 (hp 1) (hp 0), evalPoints_coordinatePoint hb2, evalPoints_coordinatePoint hb2] at h1
    have h2 := jEq_trans (jEq_symm (hmain he1 he0)) (jEq_trans h1 (hmain he0 he1))
    rw [germComp1_cancel_of_inverse he hle (hp 0), germComp1_cancel_of_inverse he hle (hp 1), bilSer_swap] at h2
    exact eq_of_jEq_bilSer hm h2
  have hbal : ∀ a : O, (dLin (B.actK k a)).transpose * β = β * dLin (B.actK k (star a)) := by
    intro a
    have h1 := jEq_ev hb2 (hg.bal a)
    rw [germEv_germEv_two_points hb2 (nc_comp1 (hα a) (hp 0)) (hp 1), germEv_germEv_two_points hb2 (hp 0) (nc_comp1 (hα _) (hp 1)),
      evalPoints_comp hb2 _ (hp 0), evalPoints_comp hb2 _ (hp 1), evalPoints_coordinatePoint hb2, evalPoints_coordinatePoint hb2] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have h2 := jEq_trans (jEq_symm (hmain (nc_comp1 (hα a) he0) he1))
      (jEq_trans h1 (hmain he0 (nc_comp1 (hα (star a)) he1)))
    rw [hact a he0, hact _ he1, germComp1_cancel_of_inverse he hle (hp 0), germComp1_cancel_of_inverse he hle (hp 1), bilSer_lin_left,
      bilSer_lin_right] at h2
    exact eq_of_jEq_bilSer hm h2
  have hg' : ∀ {n : ℕ} {u v : Pt k n d}, NoConst u → NoConst v →
      ev ![u, v] (bilSer β (comp1 ℓ (pt k (n := 2) d 0)) (comp1 ℓ (pt k d 1))) = bilSer β (comp1 ℓ u) (comp1 ℓ v) := by
    intro n u v hu hv
    have hb := nc2 hu hv
    rw [ev_bilSer hb, evalPoints_comp hb ℓ (hp 0), evalPoints_comp hb ℓ (hp 1), evalPoints_coordinatePoint hb, evalPoints_coordinatePoint hb]
    rfl
  refine ⟨bilSer β (comp1 ℓ (pt k (n := 2) d 0)) (comp1 ℓ (pt k d 1)), fun m' => ⟨jEq_of_eq ?_, jEq_of_eq ?_,
    jEq_of_eq ?_, jEq_of_eq ?_, jEq_of_eq ?_, fun a => jEq_of_eq ?_⟩, ?_⟩
  · rw [hg' nc_zero (hp 0), germComp1_zero_of_noConstantCoeff hℓ, bilSer_zero_left]
  · rw [hg' (hp 0) nc_zero, germComp1_zero_of_noConstantCoeff hℓ, bilSer_zero_right]
  · rw [hg' (nc_addOf hF (hp 0) (hp 1)) (hp 2), hg' (hp 0) (hp 2), hg' (hp 1) (hp 2), hlog (hp 0) (hp 1),
      bilSer_add_left]
  · rw [hg' (hp 0) (nc_addOf hF (hp 1) (hp 2)), hg' (hp 0) (hp 1), hg' (hp 0) (hp 2), hlog (hp 1) (hp 2),
      bilSer_add_right]
  · rw [hg' (hp 1) (hp 0), bilSer_swap, hsym]
  · rw [hg' (nc_comp1 (hα a) (hp 0)) (hp 1), hg' (hp 0) (nc_comp1 (hα _) (hp 1)), hact a (hp 0), hact _ (hp 1),
      bilSer_lin_left, bilSer_lin_right, hbal]
  · have h1 := hmain (hp (n := 2) 0) (hp 1)
    rwa [ev_self2] at h1
end GlobalTheory.ChartBilin
