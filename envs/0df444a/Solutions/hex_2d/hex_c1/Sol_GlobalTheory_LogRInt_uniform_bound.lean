-- Prove2me | solution 1 for GlobalTheory.LogRInt.uniform_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:48:33.865667+00:00
-- url     : https://prove2.me/submissions/9ce20e4d-86fa-481a-9f44-ff6abe927253

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_d2.hex_bf.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointDimensionLtProjectiveLine_f9cea2a23bf32842
import Definitions.hex_d5.hex_d0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LogResolutionProjectiveLine_09840aae280abe50
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
import Definitions.hex_3d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnNhdOffBoundary
import Definitions.hex_6e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPshExhaustionWeights
import Definitions.hex_2d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSumIntegralLeMongeAmpere
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection
import Definitions.hex_46.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereExhaustionLimit
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBound
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_5b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularIntegralBoundaryPotential
import Theorems.hex_e4.hex_4d.Thm_GlobalTheory_FubiniStudyPot_exists_posPot
import Theorems.hex_82.hex_ff.Thm_GlobalTheory_LogResCurv_listForm_add
import Theorems.hex_39.hex_e7.Thm_GlobalTheory_LogResCurv_logNormSec_nonpos
import Theorems.hex_5a.hex_02.Thm_GlobalTheory_LogResCurv_psh_mono
import Theorems.hex_60.hex_17.Thm_GlobalTheory_LogResCurv_pullback_add_ofFun
import Theorems.hex_cb.hex_e8.Thm_GlobalTheory_LogResCurv_smooth_comp_holo
import Theorems.hex_7d.hex_ba.Thm_GlobalTheory_LogResCurv_sum_log_le
import Theorems.hex_a7.hex_67.Thm_GlobalTheory_Mean4O_LogTail_tail
import Theorems.hex_22.hex_69.Thm_GlobalTheory_PshPull_isPsh_pullback
import Theorems.hex_8f.hex_fd.Thm_GlobalTheory_ShellMass_isPsh_of_isPosPot
import Theorems.hex_86.hex_75.Thm_GlobalTheory_isBd_pullback_boundary
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_35.hex_3d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_exists_psh_chern_bound
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open ReciprocityTheory.AnForm.P GlobalTheory.Mean4O GlobalTheory.LogResCurv
open scoped ENNReal
open GlobalTheory GlobalTheory.LogRInt
namespace GlobalTheory.LogRInt
theorem _root_.solution (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ)
    (hS : IsBoundarySetting A α Λ σ c)
    (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas n Y)
    (hB : IsProjective B) (μ : Y → X) (hμ : HoloMap B A μ)
    (hint : ∀ i, interior {y | σ i (μ y) (μ y) = 0} = ∅)
    (w : ℕ → X → ℝ) (K : ℝ) (hw : ∀ R, A.Smooth (w R)) (hwp : ∀ R, IsPsh A (α + LocPot.ofFun (w R)))
    (hwb : ∀ R x, x ∉ boundary σ →
        -(K * (1 + ∑ i, Real.log (GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions.rFun (Λ i) (σ i) x))) ≤ w R x ∧ w R x ≤ 0) :
    ∃ C : ℝ, ∀ R, MIntegrable B (fun _ => (α + LocPot.ofFun (w R)).pullback μ hμ.1)
        (GlobalTheory.Mean4O.cut (μ ⁻¹' boundary σ) Set.univ
          fun y => Real.log (Real.exp 1 - 2 * ∑ i, logNormSec (Λ i) (σ i) (μ y))) ∧
      mInt B (fun _ => (α + LocPot.ofFun (w R)).pullback μ hμ.1)
        (GlobalTheory.Mean4O.cut (μ ⁻¹' boundary σ) Set.univ
          fun y => Real.log (Real.exp 1 - 2 * ∑ i, logNormSec (Λ i) (σ i) (μ y))) ≤ C := by
  obtain ⟨hα, hαp, hσ, -⟩ := hS
  obtain ⟨Om, hO, hOpos⟩ := GlobalTheory.FubiniStudyPot.exists_posPot n Y B hB
  have hOp := TailBoundAlt.isPsh_of_isPosPot B Om hOpos
  have hBd := GlobalTheory.isBd_pullback_boundary d X A m Λ σ (fun i => ⟨(hσ i).1, (hσ i).2.1, (hσ i).2.2.2⟩) n Y B μ hμ hint
    Om hO hOpos
  set Z := μ ⁻¹' boundary σ with hZ
  set ρ : Y → ℝ := fun y => Real.exp 1 - 2 * ∑ i, logNormSec (Λ i) (σ i) (μ y) with hρ
  have hα' := isPotentialPullback A B μ hμ α hα
  obtain ⟨K₂, hK₂, ha1, ha2⟩ := TailBoundAlt.exists_psh_chern_bound B Om _ hO hOpos hα'
  have hKm : 0 ≤ max K 0 * (1 + (m : ℝ)) := by positivity
  set K' := K₂ + max K 0 * (1 + (m : ℝ)) with hK'
  have hρe := hBd.2.2.2.2.2.1
  obtain ⟨C, hC⟩ := GlobalTheory.Mean4O.LogTail.tail n Y B Z ρ Om hBd K'
  have ha1' := psh_mono B hO hOp hα' ha1 (C' := K') (by linarith)
  have ha2' := psh_mono B hO hOp (isPotentialRsmul B _ _ hα') ha2 (C' := K') (by linarith)
  refine ⟨C * Real.log (Real.exp 1) ^ (n + 1) / Real.exp 1, fun R => ?_⟩
  have hg := smooth_comp_holo A B μ hμ _ (hw R)
  have hgb : ∀ y, y ∉ Z → -(K' * Real.log (ρ y)) ≤ w R (μ y) ∧ w R (μ y) ≤ 0 := fun y hy => by
    obtain ⟨h1, h2⟩ := hwb R (μ y) hy
    refine ⟨le_trans ?_ h1, h2⟩
    obtain ⟨h3, h4⟩ := sum_log_le (fun i => logNormSec (Λ i) (σ i) (μ y))
      fun i => logNormSec_nonpos ((hσ i).2.2.2 _)
    have h5 : 0 ≤ Real.log (ρ y) := Real.log_nonneg ((Real.one_le_exp zero_le_one).trans (hρe y hy))
    have h6 := mul_le_mul (le_max_left K 0) h4 h3 (le_max_right K 0)
    have h7 := mul_nonneg hK₂ h5
    have h8 : K' * Real.log (ρ y) =
        K₂ * Real.log (ρ y) + max K 0 * ((1 + (m : ℝ)) * Real.log (ρ y)) := by rw [hK']; ring
    rw [h8]
    exact neg_le_neg (h6.trans (le_add_of_nonneg_left h7))
  have hwR := isPotentialAdd A _ _ hα (isPotential_ofFun A _ (hw R))
  have hl : ListForm B Z ρ Om K' ((α + LocPot.ofFun (w R)).pullback μ hμ.1) := by
    have hp := GlobalTheory.PshPull.isPsh_pullback d X A n Y B μ hμ _ hwR (hwp R)
    rw [pullback_add_ofFun] at hp ⊢
    exact listForm_add B hα' ha1' ha2' hg hgb hp
  obtain ⟨hI, -, htail⟩ := hC (fun _ => (α + LocPot.ofFun (w R)).pullback μ hμ.1) fun _ => hl
  have h1 := htail (Real.exp 1) le_rfl
  have hcut : (GlobalTheory.Mean4O.cut Z {x | Real.exp 1 ≤ ρ x} fun x => Real.log (ρ x)) =
      GlobalTheory.Mean4O.cut Z Set.univ fun x => Real.log (ρ x) := by
    unfold GlobalTheory.Mean4O.cut
    congr 1
    ext x
    exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨hρe x h.2, h.2⟩⟩
  rw [hcut] at h1
  exact ⟨hI, h1⟩
end GlobalTheory.LogRInt
