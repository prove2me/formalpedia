-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.isUnit_annRes_of_mult_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:18:37.253276+00:00
-- url     : https://prove2.me/submissions/4c12512e-2892-40e1-bdc7-f64369cb7a15

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Theorems.hex_28.hex_44.Thm_GroundTheory_PAdicHodge_TeichLift_isUnit_of_annNorm_sub_lt
import Theorems.hex_0b.hex_4c.Thm_GroundTheory_PAdicHodge_TeichLift_monoB_mul_monoB
import Theorems.hex_38.hex_7e.Thm_GroundTheory_PAdicHodge_TeichLift_monoB_zero_one
import Theorems.hex_73.hex_ce.Thm_GroundTheory_PAdicHodge_TeichLift_monoB_mem_Econ
import Theorems.hex_0e.hex_2a.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_monoB
import Theorems.hex_57.hex_bd.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_sub_monoB_lt
import Theorems.hex_98.hex_59.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ne_zero_of_annNorm_sub_lt
import Theorems.hex_00.hex_e9.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_eq_of_sub_lt
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_a9.hex_3a.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_mem
import Theorems.hex_d9.hex_66.Thm_GroundTheory_PAdicHodge_Laurent_ne_zero_of_mem_domSet
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_70.hex_83.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_annRes
import Theorems.hex_18.hex_5b.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_coeAnn
import Theorems.hex_a2.hex_3d.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annIoc
import Theorems.hex_77.hex_9c.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annRadOf
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b1.hex_f7.Thm_GroundTheory_PAdicHodge_TeichLift_coreVal_coreOf
import Theorems.hex_a0.hex_99.Thm_GroundTheory_PAdicHodge_TeichLift_eq_zero_of_mul_pow
import Theorems.hex_d4.hex_af.Thm_GroundTheory_PAdicHodge_TeichLift_idx_coe
import Theorems.hex_f3.hex_c6.Thm_GroundTheory_PAdicHodge_TeichLift_sum_mult_breaksR
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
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
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annIoc
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annRadOf
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coreVal_coreOf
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (v : T.Ann ρ0 σ0) (c : T.Econ ρ0)
    (hc : ∀ r, T.annNorm ρ0 σ0 r (v - T.coeAnn c) < T.annNorm ρ0 σ0 r v)
    {ρ1 : Set.Ioo (0 : ℝ) 1} {σ1 : Set.Ioc (0 : ℝ) ρ1} (h : (ρ1 : ℝ) < ρ0) (hs : (σ0 : ℝ) ≤ σ1)
    (hm : ∀ s : ℝ, (σ1 : ℝ) ≤ s → s ≤ ρ1 → T.mult (c : T.RobbaExt ρ0) s = 0) :
    IsUnit (T.annRes h.le hs v) := by
  have hc0 : (c : T.RobbaExt ρ0) ≠ 0 := T.coe_ne_zero_of_annNorm_sub_lt (annIn ρ0 σ0) (hc _)
  have ha : (0 : ℝ) < σ1 := σ1.2.1
  have hab : (σ1 : ℝ) ≤ ρ1 := σ1.2.2

  have hsum := T.sum_mult_breaksR hc0 ha hab h
  have h0 : ∑ ρ ∈ (T.breaksR_finite hc0 ha hab h).toFinset, T.mult (c : T.RobbaExt ρ0) ρ = 0 :=
    Finset.sum_eq_zero fun ρ hρ => by
      simp only [Set.Finite.mem_toFinset, breaksR, Set.mem_ofPred_eq] at hρ
      exact hm ρ hρ.1.1 hρ.1.2
  have hma := hm σ1 le_rfl hab
  have hmb := hm ρ1 hab le_rfl
  rw [mult] at hma hmb
  have hia := T.idx_coe hc0 ⟨ha, hab.trans_lt h⟩
  have hib := T.idx_coe hc0 ⟨ha.trans_le hab, h⟩
  set a := T.coeffB (c : T.B)
  have hA : ConvergesAt a σ1 := T.convergesAt_rad ρ0 c ⟨σ1, ha, hab.trans h.le⟩
  have hB : ConvergesAt a ρ1 := T.convergesAt_rad ρ0 c ⟨ρ1, ha.trans_le hab, h.le⟩
  have ha0 : a ≠ 0 := by
    intro h0'
    apply hc0
    have : (c : T.B) = 0 := by
      obtain ⟨N, y, hy⟩ := IsLocalization.Away.surj T.π (c : T.B)
      have hy0 : y = 0 := by
        refine (T.zcoeff_eq_zero_iff y).1 (funext fun k => ?_)
        have := congrFun h0' (k - N)
        rw [show a = T.coeffB (c : T.B) from rfl, T.coeffB_eq hy] at this
        simpa using this
      rw [hy0, map_zero] at hy
      exact T.eq_zero_of_mul_pow hy
    rw [show c = 0 from Subtype.ext this, Completion.coe_zero]
  have e1 : lowIndex a σ1 = highIndex a σ1 := by rw [← hia.1, ← hia.2]; omega
  have e2 : lowIndex a ρ1 = highIndex a ρ1 := by rw [← hib.1, ← hib.2]; omega
  have e3 : lowIndex a ρ1 = lowIndex a σ1 := by rw [← hib.1, ← hia.1]; omega
  set i := lowIndex a σ1
  set d : T.Econ ρ0 := ⟨T.monoB i (a i), T.monoB_mem_Econ _ _ _⟩
  set dinv : T.Econ ρ0 := ⟨T.monoB (-i) (a i)⁻¹, T.monoB_mem_Econ _ _ _⟩
  have hai : a i ≠ 0 := ne_zero_of_mem_domSet ha hA ha0 (lowIndex_mem ha hA ha0)
  have hdd : d * dinv = 1 := Subtype.ext (by
    show T.monoB i (a i) * T.monoB (-i) (a i)⁻¹ = 1
    rw [monoB_mul_monoB, add_neg_cancel, mul_inv_cancel₀ hai, monoB_zero_one])

  have hlt1 := T.gaussNorm_sub_monoB_lt ha hA ha0 e1
  have hlt2 := T.gaussNorm_sub_monoB_lt (ha.trans_le hab) hB ha0 e2
  rw [e3] at hlt2
  have hdn : ∀ s : ℝ, 0 < s → gaussNorm (T.coeffB (d : T.B)) s = ‖a i‖ * s ^ i := fun s hs =>
    T.gaussNorm_monoB i (a i) hs
  have hcn1 : gaussNorm a σ1 = ‖a i‖ * (σ1 : ℝ) ^ i := (lowIndex_mem ha hA ha0).symm
  have hcn2 : gaussNorm a ρ1 = ‖a i‖ * (ρ1 : ℝ) ^ i := by
    have := (lowIndex_mem (ha.trans_le hab) hB ha0).symm
    rw [e3] at this; exact this

  set C := T.annRes h.le hs (T.coeAnn c)
  set D := T.annRes h.le hs (T.coeAnn d)
  have hD : IsUnit D := IsUnit.of_mul_eq_one (T.annRes h.le hs (T.coeAnn dinv)) (by
    rw [← map_mul, ← map_mul, hdd, map_one, map_one])
  have hnC : ∀ r : AnnRad ρ1 σ1, T.annNorm ρ1 σ1 r C = gaussNorm a r := fun r => by
    rw [T.annNorm_annRes, annNorm_coeAnn]; rfl
  have hnD : ∀ r : AnnRad ρ1 σ1, T.annNorm ρ1 σ1 r D = gaussNorm (T.coeffB (d : T.B)) r := fun r => by
    rw [T.annNorm_annRes, annNorm_coeAnn]; rfl
  have hnCD : ∀ r : AnnRad ρ1 σ1, T.annNorm ρ1 σ1 r (C - D) =
      gaussNorm (T.coeffB ((c : T.B) - T.monoB i (a i))) r := fun r => by
    rw [← map_sub, ← map_sub, T.annNorm_annRes, annNorm_coeAnn]; rfl
  have hCu : IsUnit C := by
    refine T.isUnit_of_annNorm_sub_lt hD ?_ ?_
    · rw [hnCD, hnD, coe_annIn, hdn _ ha, ← hcn1]; exact hlt1
    · rw [hnCD, hnD, coe_annOut, hdn _ (ha.trans_le hab), ← hcn2]; exact hlt2
  refine T.isUnit_of_annNorm_sub_lt hCu ?_ ?_
  all_goals
    rw [← map_sub, T.annNorm_annRes, T.annNorm_annRes, annRadOf]
    refine (hc _).trans_le (le_of_eq ?_)
    exact (T.annNorm_eq_of_sub_lt (hc _)).symm
end GroundTheory.PAdicHodge.TeichLift
