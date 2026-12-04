-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.DecInf.pmProp_succ_of_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:49:32.181925+00:00
-- url     : https://prove2.me/submissions/1dec0012-da9c-439e-8862-8d71ec6c808d

import Definitions.hex_63.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_ProjectionSquareIntegrable
import Definitions.hex_88.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_PsiForPosGelfand
import Definitions.hex_b9.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SquareIntegrableGeneratedVectors
import Theorems.hex_85.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_one_le_q_zero
import Theorems.hex_95.hex_2c.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_standard_gap_data
import Theorems.hex_01.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_tensor_inner_single_coef
import Theorems.hex_7f.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_tensor_inner_sum_eq
import Theorems.hex_17.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_regular_term_bound
import Theorems.hex_b4.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_single_mem_tensSub
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_ff.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_cns_data__770c300f1d42
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_89.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_projection_square_integrable
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
import Theorems.hex_51.hex_10.Thm_ReciprocityTheory_ChartRestriction_DS_cc_gk_singular
import Theorems.hex_cf.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_cns_shift_gap
import Theorems.hex_f0.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_cns_sing
import Theorems.hex_4e.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_casimir
import Theorems.hex_9a.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_isKIrrHW
import Theorems.hex_9d.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_kStable
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_ca.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_mem_smD_iff
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
theorem _root_.solution {ε : Fin n → Bool} (hp : 1 ≤ pOf ε) (hq : 1 ≤ qOf ε) (m : ℕ)
    (IH : ∀ {lam : Fin n → ℝ}, S7.IsHCParam lam → ∀ {h : ℝ}, GapAtLeast ε lam h → thrStar ε + m < h →
      ∀ (T : S7.KType ε (lowK ε lam)) (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)) (v₀ : T.V),
        IsPsiFor ε lam T Ψ → v₀ ≠ 0 → PmProp ε m T Ψ v₀)
    {lam : Fin n → ℝ} (hlam : S7.IsHCParam lam) {h : ℝ} (hgap : GapAtLeast ε lam h)
    (hm : thrStar ε + ((m + 1 : ℕ) : ℝ) < h) {T : S7.KType ε (lowK ε lam)}
    {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V} (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0) :
    PmProp ε (m + 1) T Ψ v₀ := by
  have hq0 := one_le_q_zero hp hq
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast at hm
  have hth : thrStar ε < h := by linarith
  obtain ⟨hstd, hpos, hW, hG⟩ := standard_gap_data hlam hgap hth hq0 hP hv₀
  obtain ⟨P, hPG, hPz, hP1, hP0, hsum, hPN⟩ := projection_square_integrable hlam hstd hP hv₀ hW hG
  have hσ := rreg_isURepOn ε
  have hD : IsDerivedOn ε (rreg ε) (smD ε (rreg ε)) (smE ε (rreg ε)) := isDerivedOn_smE hσ
  have hsm : ∀ v : smD ε (rreg ε), IsSmoothVecU ε (rreg ε) (v : _) := fun v => (mem_smD_iff ε (rreg ε) _).1 v.2
  have hterm : ∀ s, ∃ C : ℝ, ∀ x ∈ genSub (smE ε (rreg ε)) (datumV ε Ψ v₀),
      ∀ y ∈ genSub (smE ε (rreg ε)) (datumV ε Ψ v₀), ∀ g ∈ UJset ε, ∀ a b : Fin n,
      ∀ idx : Fin m → Fin n × Fin n,
        ‖∑ c, (if ε c then (1 : ℂ) else -1) *
            inner ℂ ((((Pi.single a y : Fin n → smD ε (rreg ε)) c) : smD ε (rreg ε)) : L2 ε)
            (tensGrp false (rreg ε) g (fun d => ((P s (Pi.single b x) d : smD ε (rreg ε)) : L2 ε)) c)‖ *
          ∏ t, ‖g (idx t).1 (idx t).2‖ ≤
        C * NE (smE ε (rreg ε)) ((m + 1) * (n - 1)) x * NE (smE ε (rreg ε)) ((m + 1) * (n - 1)) y := by
    intro s
    by_cases hs : S7.IsHCParam (shiftF false lam s)
    · have hg' := ReciprocityTheory.ChartRestriction.DS.cns_shift_gap false hgap s
      obtain ⟨T', Ψ', hok⟩ := ReciprocityTheory.ChartRestriction.DS.cns_data' hq0 hs hg' (by linarith)
      exact regular_term_bound hP hv₀ hstd hgap hth hpos hW hG s (hPG s) (hPz s) (hP1 s) (hP0 s) (hPN s) hok m
        (IH hs hg' (by linarith) T' Ψ' T'.w hok.2.2.1 hok.2.2.2.1)
    · refine ⟨0, fun x hx y hy g hg a b idx => ?_⟩
      have hfx := single_mem_tensSub b hx
      have h0 : P s (Pi.single b x) = 0 :=
        cc_gk_singular false hσ hD hsm hstd (datumV_isKIrrHW hP hv₀) (datumV_casimir hP v₀)
          (datumV_kStable hP v₀) hW hG s (ReciprocityTheory.ChartRestriction.DS.cns_sing false hlam hs) _ ((hPG s).1 _ hfx)
          (hPz s _ hfx)
      rw [h0]
      simp [tensGrp]
  choose Cs hCs using hterm
  refine ⟨∑ s, Cs s, fun x hx y hy g hg idx => ?_⟩
  have hfx := single_mem_tensSub (idx 0).2 hx
  have key := tensor_inner_single_coef (ε := ε) (rreg ε) g (idx 0).1 (idx 0).2 x y
  rw [hsum _ hfx, tensor_inner_sum_eq] at key
  have hsgn : ‖(if ε (idx 0).1 then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
  rw [Fin.prod_univ_succ]
  calc ‖inner ℂ ((y : smD ε (rreg ε)) : L2 ε) (rreg ε g ((x : smD ε (rreg ε)) : L2 ε))‖ *
        (‖g (idx 0).1 (idx 0).2‖ * ∏ t : Fin m, ‖g (idx t.succ).1 (idx t.succ).2‖)
      = ‖(if ε (idx 0).1 then (1 : ℂ) else -1) * (g (idx 0).1 (idx 0).2 *
          inner ℂ ((y : smD ε (rreg ε)) : L2 ε) (rreg ε g ((x : smD ε (rreg ε)) : L2 ε)))‖ *
          ∏ t : Fin m, ‖g (idx t.succ).1 (idx t.succ).2‖ := by
        rw [norm_mul, norm_mul, hsgn]; ring
    _ ≤ (∑ s, ‖∑ c, (if ε c then (1 : ℂ) else -1) *
            inner ℂ ((((Pi.single (idx 0).1 y : Fin n → smD ε (rreg ε)) c) : smD ε (rreg ε)) : L2 ε)
            (tensGrp false (rreg ε) g
              (fun d => ((P s (Pi.single (idx 0).2 x) d : smD ε (rreg ε)) : L2 ε)) c)‖) *
          ∏ t : Fin m, ‖g (idx t.succ).1 (idx t.succ).2‖ := by
        rw [← key]
        exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (prod_nonneg fun _ _ => norm_nonneg _)
    _ = ∑ s, ‖∑ c, (if ε c then (1 : ℂ) else -1) *
            inner ℂ ((((Pi.single (idx 0).1 y : Fin n → smD ε (rreg ε)) c) : smD ε (rreg ε)) : L2 ε)
            (tensGrp false (rreg ε) g
              (fun d => ((P s (Pi.single (idx 0).2 x) d : smD ε (rreg ε)) : L2 ε)) c)‖ *
          ∏ t : Fin m, ‖g (idx t.succ).1 (idx t.succ).2‖ := Finset.sum_mul _ _ _
    _ ≤ ∑ s, Cs s * NE (smE ε (rreg ε)) ((m + 1) * (n - 1)) x * NE (smE ε (rreg ε)) ((m + 1) * (n - 1)) y :=
        Finset.sum_le_sum fun s _ => hCs s x hx y hy g hg (idx 0).1 (idx 0).2 (fun t => idx t.succ)
    _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]
end ReciprocityTheory.ChartRestriction.DS.DecInf
