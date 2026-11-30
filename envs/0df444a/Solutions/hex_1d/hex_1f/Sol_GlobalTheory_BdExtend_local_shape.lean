-- Prove2me | solution 1 for GlobalTheory.BdExtend.local_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:10:44.493443+00:00
-- url     : https://prove2.me/submissions/9c752311-4130-46ed-a607-b23d6cff5520

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
import Definitions.hex_e6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicLogSingularExtendStatement
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedPluriharmonicExtendsSmoothly
import Theorems.hex_99.hex_b2.Thm_GlobalTheory_BdExtend_prod_match
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9f.hex_fa.Thm_GlobalTheory_ChernCompare_pot_contDiffAt
import Theorems.hex_3b.hex_bf.Thm_ReciprocityTheory_AnForm_M_PLAux_analyticAt_compat_fun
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
theorem _root_.solution {Z : Set X} {r : X → ℝ} {L : LocPot X} {s : X → X → ℂ} (hs : IsBdSec A Z r L s) {n : ℕ}
    {W : Fin n → Set X} (hW : IsSNC A L s (fun _ => 1) W) (x : X) :
    ∃ ψ : OpenPartialHomeomorph X (Fin e → ℂ), IsCompatChart A ψ ∧ x ∈ ψ.source ∧ ∃ S : Finset (Fin e),
      (∀ i ∈ S, ψ x i = 0) ∧ ∃ B : ℝ, ∀ᶠ z in 𝓝 (ψ x), z ∈ ψ.target ∧ (ψ.symm z ∉ Z ↔ ∀ i ∈ S, z i ≠ 0) ∧
        (ψ.symm z ∉ Z → r (ψ.symm z) ≤ B - 2 * ∑ i ∈ S, Real.log ‖z i‖) := by
  classical
  obtain ⟨hL, hsec, -, hZ, -, hr⟩ := hs
  obtain ⟨ψ, hψ, hx, hU, σ, hσ, -, v, hv, hv0, hsv⟩ := hW x
  set T : Finset (Fin e) := Finset.univ.filter fun i => ∃ k, σ k = some i with hT
  set S : Finset (Fin e) := T.filter fun i => ψ x i = 0 with hS
  set S' : Finset (Fin e) := T.filter fun i => ¬ ψ x i = 0 with hS'
  set h : (Fin e → ℂ) → ℂ := fun z => (v ∘ ψ.symm) z * ∏ i ∈ S', z i with hh
  have hm := ψ.map_source hx
  have hl := ψ.left_inv hx
  have hhc : ContinuousAt h (ψ x) :=
    (PLAux.analyticAt_compat_fun hψ hv hm (by rw [hl]; exact hx)).continuousAt.mul
      (continuous_finset_prod _ fun i _ => continuous_apply i).continuousAt
  have hh0 : h (ψ x) ≠ 0 := by
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun i hi => (Finset.mem_filter.1 hi).2)
    simpa [hl] using hv0 x hx
  have hfac : ∀ z ∈ ψ.target, s x (ψ.symm z) = h z * ∏ i ∈ S, z i := by
    intro z hz
    rw [hsv _ (ψ.map_target hz), hh, mul_assoc, mul_comm (∏ i ∈ S', z i), hS, hS',
      Finset.prod_filter_mul_prod_filter_not, ← prod_match σ hσ z T (by simp [hT])]
    refine congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
    cases σ k with
    | none => rfl
    | some a => simp [ψ.right_inv hz]
  have hφc : ContinuousAt (L.φ x ∘ ψ.symm) (ψ x) :=
    (GlobalTheory.ChernCompare.pot_contDiffAt hL hψ x hm (by rw [hl]; exact L.mem_U x)).continuousAt
  set H : (Fin e → ℂ) → ℝ := fun z => Real.exp 1 - 2 * Real.log ‖h z‖ + 2 * (L.φ x ∘ ψ.symm) z with hH
  have hHc : ContinuousAt H (ψ x) :=
    (continuousAt_const.sub (continuousAt_const.mul (hhc.norm.log (norm_ne_zero_iff.2 hh0)))).add
      (continuousAt_const.mul hφc)
  refine ⟨ψ, hψ, hx, S, fun i hi => (Finset.mem_filter.1 hi).2, H (ψ x) + 1, ?_⟩
  filter_upwards [ψ.open_target.mem_nhds hm, hhc.eventually_ne hh0,
    hHc.eventually (gt_mem_nhds (lt_add_one (H (ψ x))))] with z hz hz0 hzH
  have hnorm := hsec.2 (ψ.symm z) x (ψ.symm z) ⟨L.mem_U _, hU (ψ.map_target hz)⟩
  have hiff : ψ.symm z ∉ Z ↔ ∀ i ∈ S, z i ≠ 0 := by
    rw [← Finset.prod_ne_zero_iff, hZ, P.bdry, mem_setOf_eq, ← norm_eq_zero,
      ← mul_eq_zero_iff_right (Real.exp_pos (-L.φ (ψ.symm z) (ψ.symm z))).ne', hnorm,
      mul_eq_zero_iff_right (Real.exp_pos _).ne', norm_eq_zero, hfac z hz, mul_eq_zero_iff_left hz0]
  refine ⟨hz, hiff, fun hzZ => ?_⟩
  have hS0 := hiff.1 hzZ
  rw [hr _ hzZ, P.rW, logNormSec, hnorm, hfac z hz, norm_mul, norm_prod,
    Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 hz0)
      (Finset.prod_ne_zero_iff.2 fun i hi => norm_ne_zero_iff.2 (hS0 i hi))) (Real.exp_pos _).ne',
    Real.log_mul (norm_ne_zero_iff.2 hz0) (Finset.prod_ne_zero_iff.2 fun i hi => norm_ne_zero_iff.2 (hS0 i hi)),
    Real.log_prod fun i hi => norm_ne_zero_iff.2 (hS0 i hi), Real.log_exp]
  simp only [hH, Function.comp_apply] at hzH ⊢
  linarith
end GlobalTheory.BdExtend
