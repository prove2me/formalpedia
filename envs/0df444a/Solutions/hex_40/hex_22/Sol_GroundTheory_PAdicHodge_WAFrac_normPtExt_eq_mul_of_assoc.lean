-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.normPtExt_eq_mul_of_assoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:12:21.129683+00:00
-- url     : https://prove2.me/submissions/99e46b30-9aa6-4e58-b519-62ba37eb46b8

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_9d.hex_01.Thm_GroundTheory_PAdicHodge_TeichLift_normPt_eq_mul_of_assoc
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_92.hex_98.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__tail_mul_vInv_5a59d57feff1
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {P Q : (𝓣).Pt} {u : (𝓣).int} (hu : IsUnit u)
    (h : (Q.1 : WC p) = u * P.1) (ρ0 : Set.Ioo (0 : ℝ) 1) :
    ∃ w w' : (𝓣).RobbaExt ρ0, (𝓣).normPtExt P.2 ρ0 = (𝓣).normPtExt Q.2 ρ0 * w ∧ w * w' = 1 := by
  set v : (𝓣).int := ((hu.unit⁻¹ : (𝓣).intˣ) : (𝓣).int)
  have hv : (u : WC p) * (v : WC p) = 1 := by
    have h' : ((u * v : (𝓣).int) : WC p) = ((1 : (𝓣).int) : WC p) := by rw [hu.mul_val_inv]
    rwa [Subring.coe_mul, Subring.coe_one] at h'
  set a : WC p := ((𝓣).ξtail Q.1 : WC p) * (v : WC p) * ((𝓣).vInv P.2 : WC p)
  set b : WC p := ((𝓣).vInv Q.2 : WC p) * (u : WC p) * ((𝓣).ξtail P.1 : WC p)
  have ha : a ∈ (𝓣).int := (𝓣).int.mul_mem ((𝓣).int.mul_mem ((𝓣).ξtail Q.1).2 v.2) ((𝓣).vInv P.2).2
  have hb : b ∈ (𝓣).int := (𝓣).int.mul_mem ((𝓣).int.mul_mem ((𝓣).vInv Q.2).2 u.2) ((𝓣).ξtail P.1).2
  have hab : a * b = 1 := by
    have e1 := (𝓣).ξtail_mul_vInv Q.2
    have e2 := (𝓣).ξtail_mul_vInv P.2
    simp only [a, b]
    linear_combination ((𝓣).ξtail Q.1 : WC p) * ((𝓣).vInv Q.2 : WC p) * (v : WC p) * (u : WC p) * e2 +
      ((𝓣).ξtail Q.1 : WC p) * ((𝓣).vInv Q.2 : WC p) * hv + e1
  refine ⟨(((⟨algebraMap _ (𝓣).B a, (𝓣).algebraMap_int_mem_Econ ha ρ0⟩ : (𝓣).Econ ρ0)) : (𝓣).RobbaExt ρ0),
    (((⟨algebraMap _ (𝓣).B b, (𝓣).algebraMap_int_mem_Econ hb ρ0⟩ : (𝓣).Econ ρ0)) : (𝓣).RobbaExt ρ0),
    ?_, ?_⟩
  · rw [normPtExt, normPtExt, ← Completion.coe_mul]
    congr 1
    exact Subtype.ext ((𝓣).normPt_eq_mul_of_assoc P.2 Q.2 hu h)
  · rw [← Completion.coe_mul, ← Completion.coe_one]
    congr 1
    exact Subtype.ext (by simp only [Subring.coe_mul, Subring.coe_one]; rw [← map_mul, hab, map_one])
end GroundTheory.PAdicHodge.WAFrac
