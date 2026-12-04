-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsSemiPosMassFinite_proof_2de66f0805b7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:48:02.686243+00:00
-- url     : https://prove2.me/submissions/f3b7196e-7dae-423f-9709-4891c0f6cc8a

import Mathlib
import Definitions.hex_8f.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsSemiPosMassFinite
import Definitions.hex_b9.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsSegreChartFibreSum
import Definitions.hex_74.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartAbsIntegrable
import Definitions.hex_06.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartProjFinite
import Definitions.hex_d2.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreCoordGoodProj
import Definitions.hex_1f.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSheetHessPSD
import Definitions.hex_fb.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSemiPosMassFinite
import Theorems.hex_b5.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_PtsSemiPosMassFinite_chartDens_le_chartAbsDens_dbc3b0b7f9dc
import Theorems.hex_6d.hex_60.Thm_P2M_GroundTheory_Heights__Heights_PtsSemiPosMassFinite_sheetDensity_nonneg_55969338355e
import Theorems.hex_b1.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_ConeAvoidsFinite_proof_1e0c84911ab6
import Theorems.hex_32.hex_16.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FiniteProjHomInjective_proof_a56a3c2f38d9
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_ef.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemiPosTwist_proof_9e1542759b69
import Theorems.hex_71.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Inter_SheetHessPSD_proof_1d484ef0894d
import Theorems.hex_65.hex_af.Thm_P2M_GroundTheory_Heights__Heights_SegreChartDim_proof_4e503d72b794
import Theorems.hex_2f.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_SegreChartProjFinite_proof_48dcd630c989
import Theorems.hex_60.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_SegreCoordGoodProj_proof_79a55a21643b
import Theorems.hex_95.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_isDegZeroSmooth_const_9ac4e995dbbc
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory
open scoped ComplexOrder
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm IsArithVar IsGoodProj pot sheetDensity fibre mcPts segre
  maDensity cxHessian IsSheet)
namespace GroundTheory.Heights₂.Heights
namespace PtsSemiPosMassFinite
theorem _root_.solution (hI : PtsPosPartProjIndep.Statement) (hF : PtsSegreChartFibreSum.Statement)
    (hA : SegreChartAbsIntegrable.Statement) : PtsSemiPosMassFinite.Statement := by
  intro K _ ι _ P e Ψ N hP hΨ hNs hNp
  classical
  by_cases hZ : (mcPts P).Nonempty
  · obtain ⟨z0, hz0⟩ := hZ
    choose i hi using hz0.1
    have hsi : segre z0 i ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hi k
    obtain ⟨Ψ', hΨ', hΨ'0⟩ := SegreCoordGoodProj.proof K ι P e i hP ⟨z0, hz0, hsi⟩
    rw [hI K ι P e Ψ Ψ' N (fun _ => 1) hP hΨ hΨ' hNs measurable_const (fun _ _ _ => rfl)]
    set σ : Fin (Fintype.card ((k : K) → ι k)) ≃ ((k : K) → ι k) := (Fintype.equivFin _).symm
    have hfs := hF K ι P e _ σ i N (fun _ => 1) Ψ' hP hNs (isDegZeroSmooth_const 1) hΨ' hΨ'0
    have hint : Integrable (fun y => ∑ J ∈ segreChartComponents P σ i,
        chartAbsDens J (chartProjMatrix σ Ψ') (chartWeight σ i (fun _ => 1)) (chartPot σ i N) y) :=
      integrable_finsetSum _ fun J hJ =>
        hA K ι P e _ σ i N (fun _ => 1) hP hNs (isDegZeroSmooth_const 1) J hJ _
          (SegreChartProjFinite.proof K ι P e _ σ i Ψ' hP hΨ' hΨ'0 J hJ)
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top
    filter_upwards [hfs] with y hy
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos : ptsPosDens P Ψ' (pot N) (fun _ => 1) y =
        ∑ᶠ w ∈ fibre P Ψ' y, sheetDensity P Ψ' (pot N) (fun _ => 1) y w := by
      unfold ptsPosDens
      exact finsum_congr fun w => finsum_congr fun _ =>
        max_eq_left (PtsSemiPosMassFinite.sheetDensity_nonneg hNs hNp y w)
    rw [hpos, hy]
    exact Finset.sum_le_sum fun J _ => PtsSemiPosMassFinite.chartDens_le_chartAbsDens _ _ _ _ _
  · have h0 : ∀ y, ptsPosDens P Ψ (pot N) (fun _ => 1) y = 0 := by
      intro y
      have hf : fibre P Ψ y = ∅ := by
        ext w
        simp only [fibre, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨z, hz, -⟩
        exact hZ ⟨z, hz⟩
      simp [ptsPosDens, hf]
    simp [h0]
end PtsSemiPosMassFinite
end GroundTheory.Heights₂.Heights
