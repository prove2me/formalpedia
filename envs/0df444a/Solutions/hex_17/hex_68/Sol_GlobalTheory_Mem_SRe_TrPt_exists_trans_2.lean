-- Prove2me | solution 2 for GlobalTheory.Mem.SRe.TrPt.exists_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:50:15.951768+00:00
-- url     : https://prove2.me/submissions/0c44d96c-f6e7-408a-bd0d-a1aaed654c0c

import Mathlib
import Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodAtOfFixRed
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodAtReductionConjugatedUnitaryElement
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_1d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateMaximalCompactMemParahoricLevel
import Definitions.hex_e5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteUnitarySelfDualFrameToBaseLatticeFra
import Definitions.hex_1f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubOneIffEntries
import Definitions.hex_f1.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CrdLatEqLatFrame
import Definitions.hex_23.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceCoverProd
import Definitions.hex_0d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRadicalSpanGMul
import Definitions.hex_e0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperLeftBlockEqOneIffOfFullRank
import Theorems.hex_ab.hex_cb.Thm_P2M_GlobalTheory_Mem_SRe_TrPt_kap_mem__d3e9443438ae
import Theorems.hex_a8.hex_1c.Thm_GlobalTheory_Mem_SRe_TrPt_fixRed_redK
import Theorems.hex_c4.hex_03.Thm_GlobalTheory_Mem_SRe_TrPt_redK_mul
import Theorems.hex_d1.hex_c3.Thm_GlobalTheory_Mem_SRe_TrPt_redK_eq_one_iff
import Theorems.hex_7b.hex_d7.Thm_GlobalTheory_Mem_SRe_TrPt_redK_onto
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_38.hex_59.Thm_GlobalTheory_Mem_SRe_goodAt_of_fixRed
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_bd.hex_d7.Thm_GlobalTheory_SeeMatchOnto_castGA_snd_Kset
import Theorems.hex_ad.hex_0c.Thm_GlobalTheory_SeeMatchOnto_conj_mem_St
import Theorems.hex_68.hex_86.Thm_GlobalTheory_SeeMatchOnto_iota_snd_mem_Kset
import Theorems.hex_16.hex_1b.Thm_GlobalTheory_SeeMatchOnto_real_one
import Theorems.hex_16.hex_cb.Thm_GlobalTheory_SelfDualFrameConj_frame_conj
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b9.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.TrPt
open Formalism.L2.SG.RowsJoinPinned (castGA)
namespace GlobalTheory.Mem.SRe.TrPt
theorem _root_.solution : ∀ (D : D7) (G' : Type) [Group G'] [Fintype G'] (Pl0 T : Type) (A : FamIn D.what₂.LL G' Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (X : HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D) (eR : G' ≃* G0g D.nd) (plg : (Σ k : Fin 2, D.nd.PlG k) ≃ R.Pg) (iso : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), ZMod (D.host.g kv.1) ≃+* kP (plg kv).1), (∀ x : X.B.I.E, HEq (X.ιE x) x) → R.toLevCh.Is A.μ0 → (∀ kv, ((plg kv : R.Pg) : Pl D.host.E) = D.naut.plGw kv.1 kv.2) → (∀ kv, R.C.P.Div kv.1 (plg kv).1) → (∀ g kv, R.eG g (plg kv) = Formalism.UG.bc (iso kv : ZMod (D.host.g kv.1) →+* kP (plg kv).1) (eR g kv)) → ∃ t₀ : GA D (D.sp.Y 0), t₀ ∈ GfC (Yc D 0) ∧ ∃ (red : X.B.I.Gf → G0g D.nd) (b : (Σ k : Fin 2, D.nd.PlG k) → Fin D.R.r → Fin X.B.I.n → X.B.I.E), IsRedHom X red ∧ FixRed X red b ∧ (∀ k ∈ X.B.I.Kset, IsLevelLift (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG (eR.symm (red k))) (kap X h t₀ k)) ∧ ∀ y ∈ levG (Yc D 0) (R.βY 0) (flagL (R.dat0 R.triv)), ∃ k ∈ X.B.I.Kset, y = kap X h t₀ k := by
  intro D G' _ _ Pl0 T A Ks _ _ _ R X h eR plg iso hιE hLev hplw _ hpe
  have hm : 0 < D.R.m := lt_of_lt_of_le (by norm_num) D.R.two_le_m
  obtain ⟨t, ht, hF⟩ := GlobalTheory.SelfDualFrameConj.frame_conj (Yc D 0) (R.βY 0) (R.ΛY 0) _ (hLev.βY 0 hm)
  obtain ⟨b, hb⟩ := fixRed_redK R X h hιE eR plg iso hplw hpe t hF
  refine ⟨t, ht, redK R X h eR t, b, ⟨goodAt_of_fixRed hb, fun k hk k' hk' => redK_mul R X h eR t ht hF k hk k' hk',
    fun γ => redK_onto R X h eR hLev t ht hF γ, fun k hk => redK_eq_one_iff R X h eR plg hplw t hF k hk⟩, hb,
    fun k hk => ?_, fun y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := kap_mem' R X h t ht hF k hk
    exact ⟨h1, h2, (R.eG.apply_symm_apply _).symm.trans (congrArg R.eG (eR.symm_apply_apply _).symm)⟩
  · have hyG : y ∈ GfC (Yc D 0) := hy.1
    have hyS : finE (Yc D 0) y ∈ Formalism.L2.DIV.St (R.βY 0) := Formalism.L2.DIV.parLev_St hy.2.1
    set y' : GA D (Yc D 0) := t * y * t⁻¹ with hydef
    have hy'G : y' ∈ GfC (Yc D 0) := (GfC _).mul_mem ((GfC _).mul_mem ht hyG) ((GfC _).inv_mem ht)
    have h1 := GlobalTheory.SeeMatchOnto.real_one X h y' hy'G
    have hy' : (iotaX X h).symm (1, (iotaX X h y').2) = y' := by
      rw [← h1]; exact (iotaX X h).symm_apply_apply y'
    refine ⟨(iotaX X h y').2, ?_, ?_⟩
    · have hS : finE (Yc D 0) y' ∈ Formalism.L2.DIV.St (finE (Yc D 0) t * R.βY 0) := by
        rw [hydef, map_mul, map_mul, map_inv]
        exact GlobalTheory.SeeMatchOnto.conj_mem_St hyS
      exact GlobalTheory.SeeMatchOnto.castGA_snd_Kset h.symm _ (GlobalTheory.SeeMatchOnto.iota_snd_mem_Kset _ hF y' hS)
    · unfold kap
      rw [hy']
      show y = (t⁻¹ * (t * y * t⁻¹) * t : GA D (Yc D 0))
      group
end GlobalTheory.Mem.SRe.TrPt
