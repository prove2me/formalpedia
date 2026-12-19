-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_factor_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:24:48.013655+00:00
-- url     : https://prove2.me/submissions/11d499ef-afd0-4659-ba19-a201c5f8aa57

import Mathlib
import Definitions.hex_49.hex_4a.Def_GroundTheory_PAdicHodge_PtEvalPtProdEqZeroOfMem
import Definitions.hex_08.hex_0b.Def_GroundTheory_PAdicHodge_ExistsFactorAnn
import Theorems.hex_0a.hex_bd.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_annRes__Ann_fc1dcd7b4c74
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_db.hex_45.Thm_GroundTheory_PAdicHodge_TeichLift_annEval_eq_zero_iff
import Theorems.hex_c2.hex_5b.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_mul
import Theorems.hex_a2.hex_3d.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annIoc
import Theorems.hex_77.hex_9c.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annRadOf
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b1.hex_f7.Thm_GroundTheory_PAdicHodge_TeichLift_coreVal_coreOf
import Theorems.hex_b4.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_exists_coeAnn_near
import Theorems.hex_e3.hex_3d.Thm_GroundTheory_PAdicHodge_TeichLift_exists_pos_le_annNorm
import Theorems.hex_64.hex_c6.Thm_GroundTheory_PAdicHodge_TeichLift_exists_zero_ann
import Theorems.hex_34.hex_0a.Thm_GroundTheory_PAdicHodge_TeichLift_isUnit_annRes_of_mult_eq_zero
import Theorems.hex_78.hex_a9.Thm_GroundTheory_PAdicHodge_TeichLift_length_le_of_prod_dvd
import Theorems.hex_97.hex_26.Thm_GroundTheory_PAdicHodge_TeichLift_mult_nonneg
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_f4.hex_04.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_annNorm_list_prod__Ann_fee80aa6ab40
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
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0} [CompleteSpace L] [IsAlgClosed L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (w : T.Ann ρ0 σ0) (hw : ∀ r, 0 < T.annNorm ρ0 σ0 r w)
    {ρ1 : Set.Ioo (0 : ℝ) 1} {σ1 : Set.Ioc (0 : ℝ) ρ1} (h : (ρ1 : ℝ) < ρ0) (hs : (σ0 : ℝ) < σ1) :
    ∃ (l : List T.Pt) (u : T.Ann ρ1 σ1), (∀ P ∈ l, (σ1 : ℝ) ≤ T.ptRad P.1 ∧ T.ptRad P.1 ≤ ρ1) ∧
      IsUnit u ∧ T.annRes h.le hs.le w = (l.map fun P => T.ξAnn P.1).prod * u := by
  classical
  set a : AnnRad ρ0 σ0 := annIn ρ0 σ0
  set b : AnnRad ρ0 σ0 := ⟨σ1, hs.le, σ1.2.2.trans h.le⟩
  set c : AnnRad ρ0 σ0 := ⟨ρ1, hs.le.trans σ1.2.2, h.le⟩
  set d : AnnRad ρ0 σ0 := annOut ρ0 σ0
  set M : ℝ :=
    (Real.log (T.annNorm ρ0 σ0 d w) - Real.log (T.annNorm ρ0 σ0 c w)) / (Real.log d - Real.log c) -
      (Real.log (T.annNorm ρ0 σ0 b w) - Real.log (T.annNorm ρ0 σ0 a w)) / (Real.log b - Real.log a)
  set Good : ℕ → Prop := fun n => ∃ l : List T.Pt, l.length = n ∧
    (∀ P ∈ l, (σ1 : ℝ) ≤ T.ptRad P.1 ∧ T.ptRad P.1 ≤ ρ1) ∧ (l.map fun P => T.ξAnn P.1).prod ∣ w
  have hbound : ∀ n, Good n → n ≤ ⌊M⌋₊ := by
    rintro n ⟨l, rfl, hl, hdvd⟩
    have := T.length_le_of_prod_dvd w hw a b c d hs σ1.2.2 h l hl hdvd
    exact Nat.le_floor this
  have hG0 : Good 0 := ⟨[], rfl, by simp, by simp⟩
  set N := Nat.findGreatest Good ⌊M⌋₊
  have hGN : Good N := Nat.findGreatest_spec (P := Good) (Nat.zero_le _) hG0
  have hnot : ¬ Good (N + 1) := by
    intro hG
    by_cases hle : N + 1 ≤ ⌊M⌋₊
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self N) hle hG
    · exact hle (hbound _ hG)
  obtain ⟨l, hlen, hl, v, hwv⟩ := hGN
  set P := (l.map fun P => T.ξAnn P.1).prod
  have hPpos : ∀ r, 0 < T.annNorm ρ0 σ0 r P := fun r => by
    rw [T.annNorm_list_prod_ξAnn]
    exact List.prod_pos fun x hx => by
      obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hx
      exact lt_of_lt_of_le (T.ptRad_pos' Q.2) (le_max_left _ _)
  have hv : ∀ r, 0 < T.annNorm ρ0 σ0 r v := fun r => by
    have h1 := hw r
    rw [hwv, annNorm_mul] at h1
    exact pos_of_mul_pos_right h1 (hPpos r).le

  have hnozero : ∀ (ξ : T.int) (hξ : T.IsPrimOne ξ) (hr : T.ptRad ξ ∈ Set.Icc (σ0 : ℝ) ρ0),
      (σ1 : ℝ) ≤ T.ptRad ξ → T.ptRad ξ ≤ ρ1 → T.annEval hξ hr v ≠ 0 := by
    intro ξ hξ hr h1 h2 h0
    obtain ⟨y, hy⟩ := (T.annEval_eq_zero_iff hξ hr v).1 h0
    refine hnot ⟨⟨ξ, hξ⟩ :: l, by rw [List.length_cons, hlen], fun Q hQ => ?_, ⟨y, ?_⟩⟩
    · rcases List.mem_cons.1 hQ with rfl | hQ
      · exact ⟨h1, h2⟩
      · exact hl Q hQ
    · rw [List.map_cons, List.prod_cons, hwv, hy]; ring

  obtain ⟨μ, hμ, hμle⟩ := T.exists_pos_le_annNorm v hv
  obtain ⟨e, he⟩ := T.exists_coeAnn_near v (half_pos hμ)
  have hgood : ∀ s, T.annNorm ρ0 σ0 s (v - T.coeAnn e) < T.annNorm ρ0 σ0 s v := fun s =>
    (he s).trans_le ((half_le_self hμ.le).trans (hμle s))
  have hm : ∀ s : ℝ, (σ1 : ℝ) ≤ s → s ≤ ρ1 → T.mult (e : T.RobbaExt ρ0) s = 0 := by
    intro s h1 h2
    by_contra hne
    have hpos : 1 ≤ T.mult (e : T.RobbaExt ρ0) s := by
      have := T.mult_nonneg (e : T.RobbaExt ρ0) s; omega
    set rs : AnnRad ρ0 σ0 := ⟨s, hs.le.trans h1, h2.trans h.le⟩
    obtain ⟨ξ, hξ, hrad, hz⟩ := T.exists_zero_ann v hv rs (hs.trans_le h1) (h2.trans_lt h) e hgood hpos
    exact hnozero ξ hξ _ (by rw [hrad]; exact h1) (by rw [hrad]; exact h2) hz
  have hu := T.isUnit_annRes_of_mult_eq_zero v e hgood h hs.le hm
  refine ⟨l, T.annRes h.le hs.le v, hl, hu, ?_⟩
  rw [hwv, map_mul, map_list_prod, List.map_map]
  congr 2
  exact List.map_congr_left fun Q _ => T.annRes_ξAnn h.le hs.le Q.1
end GroundTheory.PAdicHodge.TeichLift
