-- Prove2me | solution 1 for GlobalTheory.BdExtend.local_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:39:10.418482+00:00
-- url     : https://prove2.me/submissions/ea2ca44d-9632-4f0a-b46e-3d3c2a42efe6

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
import Definitions.hex_e6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicLogSingularExtendStatement
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedPluriharmonicExtendsSmoothly
import Theorems.hex_c1.hex_03.Thm_GlobalTheory_BdExtend_levi_zero_compat
import Theorems.hex_a9.hex_07.Thm_GlobalTheory_BdExtend_log_growth
import Theorems.hex_1d.hex_1f.Thm_GlobalTheory_BdExtend_local_shape
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9f.hex_fa.Thm_GlobalTheory_ChernCompare_pot_contDiffAt
import Theorems.hex_2c.hex_68.Thm_GlobalTheory_Mean4O_IsBdSec_exp_le
import Theorems.hex_a1.hex_7f.Thm_GlobalTheory_T_pluriharmonic_log_singular_extend
import Theorems.hex_0e.hex_69.Thm_ReciprocityTheory_AnForm_M_PLAux_contDiffOn_compat
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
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
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.BdExtend
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.BdExtend
theorem _root_.solution {Z : Set X} (hZ : IsClosed Z) {r : X → ℝ} {L : LocPot X} {s : X → X → ℂ} (hs : IsBdSec A Z r L s)
    {n : ℕ} {W : Fin n → Set X} (hW : IsSNC A L s (fun _ => 1) W) {Θ : LocPot X} {u : X → ℝ} {C : ℝ}
    (hΘ : IsPotential A Θ) (hu : A.SmoothOn Zᶜ u)
    (hL : ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∉ Z → ∀ w, leviAt A (Θ + LocPot.ofFun u) j y w = 0)
    (hC : ∀ x, x ∉ Z → |u x| ≤ C * Real.log (r x)) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ g : X → ℝ, A.SmoothOn V g ∧ ∀ y ∈ V, y ∉ Z → g y = u y := by
  obtain ⟨ψ, hψ, hx, S, hS, B, hB⟩ := local_shape hs hW x
  have hm := ψ.map_source hx
  have hl := ψ.left_inv hx
  have hφc : ContinuousAt (Θ.φ x ∘ ψ.symm) (ψ x) :=
    (GlobalTheory.ChernCompare.pot_contDiffAt hΘ hψ x hm (by rw [hl]; exact Θ.mem_U x)).continuousAt
  have h1 : ∀ᶠ z in 𝓝 (ψ x), ψ.symm z ∈ Θ.U x :=
    mem_of_superset ((ψ.isOpen_inter_preimage_symm (Θ.isOpen_U x)).mem_nhds
      ⟨hm, by simpa [hl] using Θ.mem_U x⟩) inter_subset_right
  have h2 : ∀ᶠ z in 𝓝 (ψ x), |(Θ.φ x ∘ ψ.symm) z| < |(Θ.φ x ∘ ψ.symm) (ψ x)| + 1 :=
    hφc.abs.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨R₀, hR₀, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hB.and (h1.and h2))
  have hb' : ∀ z ∈ ball (ψ x) (min R₀ 1), _ := fun z hz => hb z (ball_subset_ball (min_le_left _ _) hz)
  obtain ⟨ρ, hρ, hρR, g, hg, hgf⟩ := GlobalTheory.T.pluriharmonic_log_singular_extend e S (ψ x) (min R₀ 1) ((fun y => Θ.φ x y + u y) ∘ ψ.symm)
    (lt_min hR₀ one_pos) (min_le_right _ _) hS
    (by
      refine ContDiffOn.add (f := Θ.φ x ∘ ψ.symm) (g := u ∘ ψ.symm) ?_ ?_
      · exact (PLAux.contDiffOn_compat hψ (Θ.isOpen_U x) (hΘ.1 x)).mono fun z hz =>
          ⟨(hb' z hz.1).1.1, (hb' z hz.1).2.1⟩
      · exact (PLAux.contDiffOn_compat hψ hZ.isOpen_compl hu).mono fun z hz =>
          ⟨(hb' z hz.1).1.1, (hb' z hz.1).1.2.1.2 hz.2⟩)
    (fun z hz hz0 w => levi_zero_compat hZ hΘ hu hL hψ x (hb' z hz).1.1 (hb' z hz).2.1 ((hb' z hz).1.2.1.2 hz0) w)
    (fun ε hε => by
      obtain ⟨K, hK⟩ := log_growth C B ε hε
      refine ⟨|(Θ.φ x ∘ ψ.symm) (ψ x)| + 1 + K, fun z hz hz0 => ?_⟩
      have hzZ := (hb' z hz).1.2.1.2 hz0
      have h3 := hK _ _ _ (hs.exp_le _ _ _ _ hzZ) (hC _ hzZ) ((hb' z hz).1.2.2 hzZ)
      have h4 := (hb' z hz).2.2
      have h5 := abs_add_le (Θ.φ x (ψ.symm z)) (u (ψ.symm z))
      simp only [Function.comp_apply] at h4 ⊢
      linarith)
  have hV : ∀ y ∈ ψ.source ∩ ψ ⁻¹' ball (ψ x) ρ, ψ y ∈ ball (ψ x) (min R₀ 1) := fun y hy =>
    ball_subset_ball hρR hy.2
  refine ⟨ψ.source ∩ ψ ⁻¹' ball (ψ x) ρ, ψ.isOpen_inter_preimage isOpen_ball, ⟨hx, mem_ball_self hρ⟩,
    fun y => g (ψ y) - Θ.φ x y, fun j => ?_, fun y hy hyZ => ?_⟩
  · refine ContDiffOn.sub (f := g ∘ (ψ ∘ (A.chart j).symm)) (g := Θ.φ x ∘ (A.chart j).symm) ?_ ?_
    · refine hg.comp (fun z hz => ?_) fun z hz => hz.2.2
      exact (((hψ j).1 z ⟨hz.1, hz.2.1⟩).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
    · refine (hΘ.1 x j).mono fun z hz => ⟨hz.1, ?_⟩
      have := (hb' _ (hV _ hz.2)).2.1
      rwa [ψ.left_inv hz.2.1] at this
  · have h3 := (hb' _ (hV y hy)).1.2.1
    rw [ψ.left_inv hy.1] at h3
    have h4 := hgf _ hy.2 (h3.1 hyZ)
    simp only [Function.comp_apply, ψ.left_inv hy.1] at h4
    simp only [h4]
    ring
end GlobalTheory.BdExtend
