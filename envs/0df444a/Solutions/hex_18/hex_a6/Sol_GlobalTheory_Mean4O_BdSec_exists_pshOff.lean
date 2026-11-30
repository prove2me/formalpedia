-- Prove2me | solution 1 for GlobalTheory.Mean4O.BdSec.exists_pshOff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:10:26.853351+00:00
-- url     : https://prove2.me/submissions/1f3432e9-db62-4592-9fed-c74ad7fc05dd

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableOnOfNormLeSumAbsLogAddLogLog
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Theorems.hex_31.hex_b4.Thm_GlobalTheory_Mean4O_BdSec_levi_log_norm
import Theorems.hex_69.hex_b7.Thm_GlobalTheory_Mean4O_BdSec_contDiffAt_log_norm
import Theorems.hex_fa.hex_78.Thm_GlobalTheory_Mean4O_BdSec_contDiffAt_pot
import Theorems.hex_69.hex_68.Thm_GlobalTheory_Mean4O_BdSec_local_eventuallyEq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0c.hex_a1.Thm_ReciprocityTheory_AnForm_M_two_le_infty
import Theorems.hex_fd.hex_14.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_levi_sub_const
import Theorems.hex_35.hex_3d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_exists_psh_chern_bound
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot
import Theorems.hex_15.hex_8a.Thm_ReciprocityTheory_AnForm_P_TailChernBound_levi_lin
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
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
open Filter Topology MeasureTheory
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.BdSec
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ}
variable {r : X → ℝ}
namespace GlobalTheory.Mean4O.BdSec
theorem _root_.solution [CompactSpace X] [T2Space X] {Om : LocPot X} (hO : IsPotential A Om) (hP : IsPosPot A Om)
    (hL : IsPotential A L) (hS : IsSection A L s) (hr : ∀ x, x ∉ bdry s → r x = rW L s x) :
    ∃ c : ℝ, 0 < c ∧ PshOff A (bdry s) (Om + LocPot.ofFun fun x => -c * r x) := by
  obtain ⟨C, hC, -, hpsh⟩ := TailBoundAlt.exists_psh_chern_bound A Om L hO hP hL
  refine ⟨1 / (2 * (C + 1)), by positivity, fun j y hy h0 w => ?_⟩
  set c := 1 / (2 * (C + 1)) with hc
  set x := (A.chart j).symm y with hx
  have hm : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' L.U x := ⟨hy, L.mem_U _⟩
  have hm' : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' Om.U x := ⟨hy, Om.mem_U _⟩
  have c1 := (contDiffAt_pot hO x j hm').of_le two_le_infty
  have c2 := (contDiffAt_pot hL x j hm).of_le two_le_infty
  have c3 := (contDiffAt_log_norm (hS.1 x j y hm) h0).of_le two_le_infty
  have e1 : (Om + LocPot.ofFun fun x => -c * r x).φ x ∘ (A.chart j).symm =ᶠ[𝓝 y] fun z =>
      ((Om.φ x ∘ (A.chart j).symm) z + (-2 * c) * (L.φ x ∘ (A.chart j).symm) z +
        (2 * c) * Real.log ‖(s x ∘ (A.chart j).symm) z‖) - c * Real.exp 1 := by
    filter_upwards [local_eventuallyEq hS hr j hy h0] with z hz
    show Om.φ x _ + -c * r _ = _
    rw [hz]
    simp only [Function.comp_apply]
    ring
  have h1 := hpsh x j y ⟨hy, Om.mem_U _, L.mem_U _⟩ w
  have h2 := TailBoundAlt.isPsh_of_isPosPot A Om hP x j y hm' w
  have e2 := TailChernBound.levi_lin C (-1) c1 c2 w
  have h3 : 0 ≤ C * levi (Om.φ x ∘ (A.chart j).symm) y w + (-1) * levi (L.φ x ∘ (A.chart j).symm) y w :=
    e2 ▸ h1
  rw [leviAt, ← hx, levi_congr e1, levi_sub_const, levi_add_smul _ (c1.add (contDiffAt_const.mul c2)) c3,
    levi_add_smul _ c1 c2, levi_log_norm (hS.1 x j y hm) h0]
  generalize levi (Om.φ x ∘ (A.chart j).symm) y w = a at *
  generalize levi (L.φ x ∘ (A.chart j).symm) y w = b at *
  have e3 : a + -2 * c * b + 2 * c * 0 = (a + (C * a + -1 * b)) / (C + 1) := by
    rw [hc]
    field_simp
    ring
  rw [e3]
  positivity
end GlobalTheory.Mean4O.BdSec
