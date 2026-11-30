-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.tmC_good_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:28:34.139454+00:00
-- url     : https://prove2.me/submissions/dbea9006-3c66-493c-b1f2-364276755fd7

import Definitions.hex_92.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmAContDiffMulLeft
import Definitions.hex_2d.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmDSingleMulVec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b0.hex_d2.Thm_Formalism_REAL_smooth_on_group_congr
import Theorems.hex_e3.hex_ab.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_eword_congr
import Theorems.hex_a4.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_eword_left
import Theorems.hex_a6.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_frob_trans
import Theorems.hex_9b.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_inUJ_inv
import Theorems.hex_af.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_inUJ_mul
import Theorems.hex_61.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_one_le_frob
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_sm_left
import Theorems.hex_75.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_smooth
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
noncomputable section
open Matrix MeasureTheory
open scoped ContDiff InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mat k r → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution {lam : Fin (2 * r + k + 1) → ℝ} {V : Submodule ℂ D} {T : S7.KType ε (lowK ε lam)}
    {μ : Fin (2 * r + k + 1) → ℤ} {ι : V ≃ₗ[ℂ] T.V} (hμ : S7.IsMu lam μ)
    (hcoef : ∀ g ∈ UJset ε, ∀ v v' : V,
      ⟪((v' : D) : H), σ g ((v : D) : H)⟫_ℂ = ⟪ι v', S7.PsiM T μ g (ι v)⟫_ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (hdec : ∀ (wd : List (Fin (2 * r + k + 1) × Fin (2 * r + k + 1))) (v₁ v₂ : T.V), ∃ C : ℝ, ∀ g ∈ UJset ε,
      ‖Formalism.REAL.Eword ε wd (fun y => ⟪v₂, S7.PsiM T μ y v₁⟫_ℂ) g‖ ≤ C * frob g ^ (-a))
    {x₀ : Mat k r} (hx₀ : x₀ ∈ UJset ε) (w v : V) : TmGood ε σ x₀ ((w : D) : H) a ((v : D) : H) := by
  set ψ : Mat k r → ℂ := fun y => ⟪ι w, S7.PsiM T μ y (ι v)⟫_ℂ with hψdef
  have e : ∀ g, Formalism.REAL.inUJ ε g → coefX σ x₀ ((w : D) : H) ((v : D) : H) g = ψ (x₀⁻¹ * g) :=
    fun g hg => hcoef _ (tmA_inUJ_mul (tmA_inUJ_inv hx₀) hg) v w
  have hψ : Formalism.REAL.SmoothOnG ε ψ := by
    intro g₀ hg₀
    obtain ⟨U, F, hU, hgU, hF, hfF⟩ := S7.psiM_smooth T μ hμ g₀ hg₀
    set Lc : (T.V →L[ℂ] T.V) →L[ℂ] ℂ := (innerSL ℂ (ι w)).comp (ContinuousLinearMap.apply ℂ T.V (ι v))
    refine ⟨U, fun z => Lc (F z), hU, hgU, (Lc.restrictScalars ℝ).contDiff.comp_contDiffOn hF, ?_⟩
    intro g hg hgJ
    simp [hψdef, Lc, hfF g hg hgJ, innerSL_apply_apply]
  refine ⟨Formalism.REAL.smooth_on_group_congr (tmA_sm_left hψ (tmA_inUJ_inv hx₀)) (fun g hg => (e g hg).symm),
    fun wd => ?_⟩
  obtain ⟨C, hC⟩ := hdec wd (ι v) (ι w)
  obtain ⟨a₀⟩ : Nonempty (Fin (2 * r + k + 1)) := ⟨0⟩
  refine ⟨max C 0 * frob x₀ ^ a, fun g hg => ?_⟩
  have hy : x₀⁻¹ * g ∈ UJset ε := tmA_inUJ_mul (tmA_inUJ_inv hx₀) hg
  rw [tmA_eword_congr (h := fun g => ψ (x₀⁻¹ * g)) e wd g hg,
    congrFun (tmA_eword_left x₀⁻¹ ψ wd) g]
  have h1 := hC _ hy
  have h2 := tmA_frob_trans hx₀ hg a₀ ha
  have h3 : 0 ≤ frob (x₀⁻¹ * g) ^ (-a) := Real.rpow_nonneg (le_trans zero_le_one (tmA_one_le_frob hy a₀)) _
  calc ‖Formalism.REAL.Eword ε wd ψ (x₀⁻¹ * g)‖ ≤ max C 0 * frob (x₀⁻¹ * g) ^ (-a) :=
        h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h3)
    _ ≤ max C 0 * (frob x₀ ^ a * frob g ^ (-a)) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
    _ = max C 0 * frob x₀ ^ a * frob g ^ (-a) := by ring
end ReciprocityTheory.ChartRestriction.DS.Lap
