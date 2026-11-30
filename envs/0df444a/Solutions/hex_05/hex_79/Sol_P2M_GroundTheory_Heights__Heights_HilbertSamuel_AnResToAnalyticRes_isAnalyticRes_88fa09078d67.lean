-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_isAnalyticRes_88fa09078d67
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:34.619127+00:00
-- url     : https://prove2.me/submissions/24506bae-48ba-4bdd-aa4d-de659b663b6a

import Mathlib
import Definitions.hex_99.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResToAnalyticRes
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_0d.hex_45.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntB
import Definitions.hex_c2.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResToAnalyticRes
import Theorems.hex_2c.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_sameOrbit_iff_3e557fbd8f06
import Theorems.hex_36.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_sameOrbit_symm_9194be8d135d
import Theorems.hex_0f.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_sameOrbit_trans_72491b7147db
import Theorems.hex_4b.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_mem_pts_iff_c141d76b276e
import Theorems.hex_56.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_mem_mcPts_iff_gens_8365827ba6a6
import Theorems.hex_83.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_differentiable_evalPoly_5f5371409ab0
import Theorems.hex_e9.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_lift_mdiff_5e8ad912ff69
import Theorems.hex_f9.hex_39.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_mem_U_idx_7bce474f1bea
import Theorems.hex_c6.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_liftF_orbit_b205ff2d724a
import Theorems.hex_55.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_liftF_mem_b6bf1e0db4d4
import Theorems.hex_c4.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_measurable_liftF_527f692a7bc1
import Theorems.hex_81.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_exists_gens_23b327a08234
import Theorems.hex_34.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_isAnalyticSubset_A_e369661b06b4
import Theorems.hex_5a.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_dense_compl_A_9b94b8d6c80b
import Theorems.hex_c3.hex_36.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_pts_subset_closure_8708aa1765d9
import Theorems.hex_4c.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_liftF_onto_53789ed30ed3
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_b4.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_smul_mem_pts_coord
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ]
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMDatum D Ω κ)
attribute [local instance] cs
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
theorem _root_.solution (hND : NonvanishingDense.Statement) :
    IndefiniteRowSideFullHecke.HilbertSamuel.IsAnalyticRes (coordIdeal ℤ d.x) D (liftF d) where
  mem q := mem_pts_iff.2 (liftF_mem d q)
  meas := measurable_liftF d
  holo q := by
    classical
    have hc : ∀ q' ∈ d.R.U q, ∃ c : ℂ, c ≠ 0 ∧ d.R.lift q q' = c • liftF d q' := fun q' hq' =>
      sameOrbit_iff.1 (d.R.compat q _ q' ⟨hq', mem_U_idx d q'⟩)
    refine ⟨fun q' => if h : q' ∈ d.R.U q then (hc q' h).choose else 1, ?_, ?_⟩
    · filter_upwards [(d.R.isOpen_U q).mem_nhds (d.R.mem_U q)] with q' hq'
      rw [dif_pos hq']
      exact (hc q' hq').choose_spec.1
    · refine (lift_mdiff d q q (d.R.mem_U q)).congr_of_eventuallyEq ?_
      filter_upwards [(d.R.isOpen_U q).mem_nhds (d.R.mem_U q)] with q' hq'
      simp only [dif_pos hq']
      exact ((hc q' hq').choose_spec.2).symm
  onto := liftF_onto d hND
  exc := by
    obtain ⟨r, g, hg⟩ := exists_gens d
    refine ⟨{q | liftF d q ∈ mcPts (ι := GlobalTheory κ) d.J}, pts (coordIdeal ℤ d.x) ∩ mcPts (ι := GlobalTheory κ) d.J,
      isAnalyticSubset_A d, dense_compl_A d, ⟨Set.inter_subset_left, fun z hz c hc => ?_, fun z _ => ?_⟩,
      pts_subset_closure d hND, fun q hq h => hq h.2, fun q q' hq hq' c hc => ?_, fun z hz hzB => ?_⟩
    · exact ⟨smul_mem_pts_coord d.x hz.1 hc, mcPts_smul d.R.homog (fun _ => c) (fun _ => hc) hz.2⟩
    · refine ⟨Set.univ, Filter.univ_mem, r, fun j w => eval w (map (Int.castRingHom ℂ) (g j)),
        fun j => (differentiable_evalPoly _).differentiableOn, ?_⟩
      ext w
      simp only [Set.mem_inter_iff, Set.mem_univ, and_true, true_and, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hw, hJ⟩
        exact ⟨hw, (mem_mcPts_iff_gens hg hw.1).1 hJ⟩
      · rintro ⟨hw, h⟩
        exact ⟨hw, (mem_mcPts_iff_gens hg hw.1).2 h⟩
    ·
      have hq1 : d.R.lift q q ∉ mcPts (ι := GlobalTheory κ) d.J := fun h =>
        hq (mem_mcPts_of_sameOrbit d.R.homog (liftF_orbit d q) h)
      have hne : liftF d q' ≠ 0 := (mem_pts_iff.2 (liftF_mem d q')).1
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        exact hne hc
      have h1 : SameOrbit (ι := GlobalTheory κ) (d.R.lift q q) (d.R.lift q' q') :=
        sameOrbit_trans (sameOrbit_symm (liftF_orbit d q))
          (sameOrbit_trans (sameOrbit_symm (sameOrbit_iff.2 ⟨c, hc0, hc⟩)) (liftF_orbit d q'))
      exact (d.R.inj q q' hq1 h1).symm
    ·
      have hzJ : z ∉ mcPts (ι := GlobalTheory κ) d.J := fun h => hzB ⟨hz, h⟩
      obtain ⟨x, hx⟩ := d.R.surj z (mem_pts_iff.1 hz) hzJ
      have ho : SameOrbit (ι := GlobalTheory κ) z (liftF d x) :=
        sameOrbit_trans (sameOrbit_symm hx) (sameOrbit_symm (liftF_orbit d x))
      obtain ⟨c, hc, hzc⟩ := sameOrbit_iff.1 ho
      refine ⟨x, fun h => hzJ (mem_mcPts_of_sameOrbit d.R.homog ho h), c, hc, hzc⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
