-- Prove2me | solution 2 for GlobalTheory.BigTrdeg.trdeg_ratios_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:04:09.584973+00:00
-- url     : https://prove2.me/submissions/cc76893c-a9c5-480d-97be-d03efa7475c7

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_47.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ESecPfA
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
import Definitions.hex_18.hex_6f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_CurvatureStatementHolds
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_dc.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitRecord
import Definitions.hex_89.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CuspEqZeroOfGenericValues
import Definitions.hex_b3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenFrExAndGenFromTest
import Definitions.hex_e3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CptDifferentiable
import Definitions.hex_4a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BoundOfIneqs
import Definitions.hex_f3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfDefinite
import Definitions.hex_c6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EqZeroOfDetFderivNeZero
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Definitions.hex_52.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExtendByZeroStrictAntiOfPositiveGaps
import Definitions.hex_cf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_TranscendenceDegreeRatiosCuspFormsComponents
import Theorems.hex_b9.hex_fd.Thm_GlobalTheory_BigTrdeg_exists_mem_dom
import Theorems.hex_cc.hex_d7.Thm_GlobalTheory_BigTrdeg_ratiosFree_of_proper
import Theorems.hex_b0.hex_ed.Thm_GlobalTheory_BigTrdeg_ratiosFree_of_definite
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_BigTrdeg_exists_rdU_ne_zero
import Theorems.hex_bb.hex_12.Thm_GlobalTheory_BigTrdeg_isSec_rd
import Theorems.hex_22.hex_06.Thm_GlobalTheory_BigTrdeg_evC_ne_zero_of_nonZeroComp
import Theorems.hex_c7.hex_e2.Thm_GlobalTheory_BigTrdeg_trdeg_of_ratiosFree
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_18.hex_a7.Thm_GlobalTheory_CompModel_comp_read_on_model
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_05.hex_85.Thm_GlobalTheory_ProperFromMinimum_exists_compact
import Theorems.hex_4e.hex_b5.Thm_GlobalTheory_RunWts_weights_of_run
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigTrdeg
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.BigRec
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.BigTrdeg
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (c : ℝ) (large₂ : SizeData₂ D) (CK C1 A1 h0 : ℝ) (Tn nP nW : ℕ), SetC large₂ (recPlus h j hj) CK C1 A1 ka wL wF Tn nP nW h0 → NoCommonZero (T.Q.Xo j) T.Q.c (fun i => (G.w i).1) → (j < D.R.m → 0 < G.iet ∧ (recPlus h j hj).NonZeroComp _ G.et ∧ ∃ σ, GoodEmb T.Q.c σ ∧ PhRec h j σ G.w G.iet G.et c) → 0 ≤ c → 2 * c * g0 D ≤ 1 → ∀ Z : Comp (T.Q.Xo j) T.Q.c, ∃ k₀, evC hG Z (G.w k₀).1 ≠ 0 ∧ Algebra.trdeg T.Q.c.F (IntermediateField.adjoin T.Q.c.F (Set.range fun k => evC hG Z (G.w k).1 / evC hG Z (G.w k₀).1)) = WeightFamilies.dimY D j := by
  intro D T h j hj hG ka wL wF G c large₂ CK C1 A1 h0 Tn nP nW hS hN hrun hc hc2 Z
  by_cases hjm : j < D.R.m
  · obtain ⟨hiet, hnz, σ, hσ, hph⟩ := hrun hjm
    obtain ⟨k, hk⟩ := (GlobalTheory.CompModel.comp_read_on_model D T h j hj hG σ hσ).1 Z
    obtain ⟨hnd, -, hdomE, -⟩ :=
      GlobalTheory.RunWts.weights_of_run D T h j hj ka wL wF large₂ CK C1 A1 h0 Tn nP nW hS σ hσ k
    refine trdeg_of_ratiosFree h hj hG hσ G.w Z k hk hnd ?_
    obtain ⟨ph, -, hphla, hI2⟩ := hph k
    obtain ⟨x1, hx1⟩ := exists_mem_dom ((T.U j σ).X k)
    obtain ⟨i1, hi1⟩ := exists_rdU_ne_zero (T.U j σ) k hN x1 hx1
    have hg : evC hG Z (G.w i1).1 ≠ 0 := fun h0' => hi1 ((hk _ _).mp h0' x1 hx1)
    have het : evC hG Z G.et.1 ≠ 0 := evC_ne_zero_of_nonZeroComp h hj hG G.et hnz Z (G.w i1) hg
    have het0 : ∃ x ∈ ((T.U j σ).X k).dom, rdU (T.U j σ) G.et.1 k x ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact het ((hk _ _).mpr hcon)
    have hr : 0 < g0 D := by
      have hr0 : 0 < D.R.r := by
        have h1 := D.R.two_le_m
        have h2 := D.R.m_add_three_le_k
        show 0 < D.R.k + D.R.m - 1
        omega
      unfold g0
      positivity
    have hac : ((G.iet * g0 D : ℕ) : ℝ) * c < (G.iet : ℝ) := by
      have hi : (0 : ℝ) < G.iet := by exact_mod_cast hiet
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hc2 hi.le]
    exact ratiosFree_of_proper _ _ _ (G.iet * g0 D) (fun m => rdU (T.U j σ) (G.w m).1 k) (rdU (T.U j σ) G.et.1 k)
      (Nat.mul_pos hiet hr) (fun m => isSec_rd h hj hσ (G.w m) k) (exists_rdU_ne_zero _ k hN)
      (isSec_rd h hj hσ G.et k) het0 (hdomE G.iet hiet)
      (GlobalTheory.ProperFromMinimum.exists_compact _ _ _ _ _ _ _ _ _ _ _ ph hphla hI2 hac)
  · have hjm' : j = D.R.m := by
      unfold InR at hj
      omega
    have hσ := T.good_σ₀
    obtain ⟨k, hk⟩ := (GlobalTheory.CompModel.comp_read_on_model D T h j hj hG T.σ₀ hσ).1 Z
    obtain ⟨hnd, hdomL, -, hdef⟩ :=
      GlobalTheory.RunWts.weights_of_run D T h j hj ka wL wF large₂ CK C1 A1 h0 Tn nP nW hS T.σ₀ hσ k
    refine trdeg_of_ratiosFree h hj hG hσ G.w Z k hk hnd ?_
    exact ratiosFree_of_definite _ _ (fun m => rdU (T.U j T.σ₀) (G.w m).1 k)
      (fun m => isSec_rd h hj hσ (G.w m) k) (exists_rdU_ne_zero _ k hN) hdomL (hdef hjm')
end GlobalTheory.BigTrdeg
