-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.exists_eigen_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:36:45.226056+00:00
-- url     : https://prove2.me/submissions/ee0f24a1-3c89-4cfc-8592-6e8975609b19

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_ac.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_map_prod
import Theorems.hex_8a.hex_8b.Thm_GroundTheory_PAdicHodge_WAFrac_fInf_g
import Theorems.hex_42.hex_5c.Thm_GroundTheory_PAdicHodge_WAFrac_res_normPtExt
import Theorems.hex_f9.hex_dd.Thm_GroundTheory_PAdicHodge_WAFrac_exists_fProd_gal
import Theorems.hex_72.hex_ba.Thm_GroundTheory_PAdicHodge_WAFrac_normPt_ne_zero
import Theorems.hex_63.hex_a1.Thm_GroundTheory_PAdicHodge_WAFrac_fTilde_ne_zero
import Theorems.hex_f1.hex_c7.Thm_GroundTheory_PAdicHodge_WAFrac_fTilde_eq
import Theorems.hex_25.hex_fd.Thm_P2M_GroundTheory_PAdicHodge_WAFrac__Tilde_eq_545582ffe199
import Theorems.hex_55.hex_7e.Thm_P2M_GroundTheory_PAdicHodge_WAFrac__Ext_extFrobSymm_7c376046003a
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_1c.hex_0c.Thm_GroundTheory_PAdicHodge_Robba_isUnit_iff
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_d1.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_res
import Theorems.hex_5c.hex_da.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_part_dvd_prod
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_87.hex_ae.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_edagEquiv_apply
import Theorems.hex_37.hex_67.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_toB_eq_mul
import Theorems.hex_08.hex_53.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_tendsto_radSeq
import Theorems.hex_d6.hex_12.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_tildeFrob_edagToTilde
import Theorems.hex_40.hex_b5.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_edagEquiv_apply
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_1b.hex_d2.Thm_GroundTheory_PAdicHodge_TeichLift_edagToTilde_apply
import Theorems.hex_a2.hex_54.Thm_GroundTheory_PAdicHodge_TeichLift_edagToTilde_injective
import Theorems.hex_ab.hex_a8.Thm_GroundTheory_PAdicHodge_TeichLift_isUnit_iff
import Theorems.hex_f7.hex_12.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_res
import Theorems.hex_9e.hex_bc.Thm_GroundTheory_PAdicHodge_WABridge_mem_allRad_of_tildeFrob_eq
import Theorems.hex_7a.hex_5b.Thm_GroundTheory_PAdicHodge_WAEval_rootRadius_coe
import Theorems.hex_43.hex_4c.Thm_GroundTheory_PAdicHodge_WAPeriodT_galIso_tildeMap_tTilde
import Theorems.hex_05.hex_29.Thm_GroundTheory_PAdicHodge_WAPeriodT_ofRad_tTildeExt
import Theorems.hex_29.hex_ae.Thm_GroundTheory_PAdicHodge_WAPeriodT_tTilde_ne_zero
import Theorems.hex_69.hex_26.Thm_GroundTheory_PAdicHodge_WAPeriodT_tildeFrob_tTilde
import Theorems.hex_12.hex_f1.Thm_GroundTheory_PAdicHodge_WittTilt_galIso_tildeMap_mul
import Theorems.hex_3d.hex_62.Thm_GroundTheory_PAdicHodge_WittTilt_galIso_tildeMap_one
import Theorems.hex_65.hex_53.Thm_GroundTheory_PAdicHodge_WittTilt_galIso_tildeMap_tildeFrob
import Theorems.hex_07.hex_af.Thm_GroundTheory_PAdicHodge_WittTilt_tildeFrob_eq_self_iff
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_6d.hex_80.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_edagToTilde__Edag_7a086a15d8bc
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_01.hex_e7.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_dvd__Ext_iff_normPtExt_0ba10d363bbc
import Theorems.hex_35.hex_7c.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_6dd0330659de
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
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
set_option maxHeartbeats 4000000
include hε hζ
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (H : Subgroup Gal(PadicAlgCl p/K)) {ξ' : (𝓣).int} (hξ' : (𝓣).IsPrimOne ξ')
    (hfix : ∀ σ ∈ H, ∃ u : (𝓣).int, IsUnit u ∧ ((galIso σ).ψ ξ' : WC p) = u * ξ') :
    ∃ (k : ℕ) (z : (𝓣).RobbaTilde), z ≠ 0 ∧
      (frob ℂ_[p] p).tildeFrob z = (p : (𝓣).RobbaTilde) ^ (k + 1) * z ∧
      (∀ σ ∈ H, ∃ q : ℚ_[p], q ≠ 0 ∧ (galIso σ).tildeMap z = padicToTilde p q * z) ∧
      (∀ ρ : Set.Ioo (0 : ℝ) 1, ∃ w : (𝓣).RobbaExt ρ, (𝓣).ofRad ρ w = z) ∧
      ∀ (ρ : Set.Ioo (0 : ℝ) 1) (hρ : (𝓣).ptRad ξ' < ρ) (w : (𝓣).RobbaExt ρ), (𝓣).ofRad ρ w = z →
        (𝓣).ptEval hξ' hρ.le w = 0 := by
  classical
  set P0 : (𝓣).Pt := ⟨ξ', hξ'⟩ with hP0
  have ha : 0 < (frob ℂ_[p] p).a := by rw [frob_a]; exact one_pos
  obtain ⟨y, hy, hy0, m, N, hyeq⟩ :=
    (frob ℂ_[p] p).exists_toB_eq_mul ha (normPt_mem_Edag P0) (normPt_ne_zero P0)
  set yE : (𝓣).Edag := ⟨y, hy⟩ with hyEdef
  set Y := (𝓣).edagToTilde yE with hYdef
  have hY0 : Y ≠ 0 := fun h =>
    hy0 (congrArg Subtype.val ((𝓣).edagToTilde_injective (h.trans (map_zero _).symm)))
  have hYu : IsUnit Y := ((𝓣).isUnit_iff Y).2 ⟨hY0, yE, rfl⟩
  have hp0 : (p : (𝓣).RobbaTilde) ≠ 0 := πTilde_eq (p := p) ▸ (𝓣).πTilde_ne_zero
  set c := (𝓣).edagToTilde (normPtE P0) with hcdef
  have hYeq : (p : (𝓣).RobbaTilde) ^ m * (frob ℂ_[p] p).tildeFrob Y =
      (p : (𝓣).RobbaTilde) ^ N * c * Y := by
    have e : TeichFrob.πEdag (𝓣) ^ m * (frob ℂ_[p] p).edagEquiv yE =
        TeichFrob.πEdag (𝓣) ^ N * normPtE P0 * yE :=
      Subtype.ext (by simpa [TeichFrob.πEdag, (frob ℂ_[p] p).edagEquiv_apply, normPtE] using hyeq)
    have := congrArg (𝓣).edagToTilde e
    simp only [map_mul, map_pow, TeichFrob.edagToTilde_πEdag] at this
    rw [← πTilde_eq, hYdef, (frob ℂ_[p] p).tildeFrob_edagToTilde]
    exact this
  set f := fTilde P0 with hfdef
  have hf : f = c * (frob ℂ_[p] p).tildeFrob f := fTilde_eq P0
  have hf0 : f ≠ 0 := fTilde_ne_zero P0
  set t := tTilde p ε with htdef
  have ht : (frob ℂ_[p] p).tildeFrob t = p * t := tildeFrob_tTilde hε hζ
  have ht0 : t ≠ 0 := tTilde_ne_zero hε hζ
  set z := t ^ (m + 1) * f * Y with hzdef
  have hz0 : z ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht0) hf0) hY0
  have hzφ : (frob ℂ_[p] p).tildeFrob z = (p : (𝓣).RobbaTilde) ^ (N + 1) * z := by
    apply mul_left_cancel₀ (pow_ne_zero m hp0)
    calc (p : (𝓣).RobbaTilde) ^ m * (frob ℂ_[p] p).tildeFrob z
        = (p * t) ^ (m + 1) * (frob ℂ_[p] p).tildeFrob f *
            ((p : (𝓣).RobbaTilde) ^ m * (frob ℂ_[p] p).tildeFrob Y) := by
          rw [hzdef, map_mul, map_mul, map_pow, ht]; ring
      _ = (p * t) ^ (m + 1) * (frob ℂ_[p] p).tildeFrob f * ((p : (𝓣).RobbaTilde) ^ N * c * Y) := by
          rw [hYeq]
      _ = (p : (𝓣).RobbaTilde) ^ m * ((p : (𝓣).RobbaTilde) ^ (N + 1) *
            (t ^ (m + 1) * (c * (frob ℂ_[p] p).tildeFrob f) * Y)) := by ring
      _ = (p : (𝓣).RobbaTilde) ^ m * ((p : (𝓣).RobbaTilde) ^ (N + 1) * z) := by rw [← hf]
  have hzsymm : (p : (𝓣).RobbaTilde) ^ (N + 1) * (frob ℂ_[p] p).tildeFrobSymm z = z := by
    have e := congrArg (frob ℂ_[p] p).tildeFrobSymm hzφ
    rw [(frob ℂ_[p] p).tildeFrobSymm_tildeFrob, map_mul, map_pow, map_natCast] at e
    exact e.symm
  refine ⟨N, z, hz0, hzφ, ?_, ?_, ?_⟩
  ·
    intro σ hσ
    obtain ⟨v, v', hv, hvv'⟩ := exists_fProd_gal σ P0 (rhoMid p) (hfix σ hσ)
    have hGf : (galIso σ).tildeMap f = f * (𝓣).ofRad (rhoMid p) v := by
      rw [hfdef, fTilde, TeichIso.tildeMap_ofRad, hv, map_mul]
    obtain ⟨χ, hχ⟩ : ∃ χ, χ = padicToTilde p ((cycloChar K σ : ℤ_[p]) : ℚ_[p]) := ⟨_, rfl⟩
    have hGt : (galIso σ).tildeMap t = χ * t := by
      rw [htdef, hχ]; exact galIso_tildeMap_tTilde hε hζ σ
    obtain ⟨Yi, hYi⟩ := hYu.exists_right_inv
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = χ ^ (m + 1) * (𝓣).ofRad (rhoMid p) v * (galIso σ).tildeMap Y * Yi :=
      ⟨_, rfl⟩
    have hGz : (galIso σ).tildeMap z = lam * z := by
      rw [hzdef, map_mul, map_mul, map_pow, hGt, hGf, hlam]
      linear_combination (-(χ ^ (m + 1) * (𝓣).ofRad (rhoMid p) v * (galIso σ).tildeMap Y * t ^ (m + 1) *
        f)) * hYi
    have hlamφ : (frob ℂ_[p] p).tildeFrob lam = lam := by
      have e1 : (frob ℂ_[p] p).tildeFrob ((galIso σ).tildeMap z) =
          (galIso σ).tildeMap ((frob ℂ_[p] p).tildeFrob z) := (galIso_tildeMap_tildeFrob σ z).symm
      have e2 : (frob ℂ_[p] p).tildeFrob ((galIso σ).tildeMap z) =
          (frob ℂ_[p] p).tildeFrob lam * ((p : (𝓣).RobbaTilde) ^ (N + 1) * z) := by
        rw [hGz, map_mul, hzφ]
      have e3 : (galIso σ).tildeMap ((frob ℂ_[p] p).tildeFrob z) =
          (p : (𝓣).RobbaTilde) ^ (N + 1) * (lam * z) := by
        rw [hzφ, map_mul, map_pow, map_natCast, hGz]
      have hne : (p : (𝓣).RobbaTilde) ^ (N + 1) * z ≠ 0 := mul_ne_zero (pow_ne_zero _ hp0) hz0
      exact mul_right_cancel₀ hne (by rw [← e2, e1, e3]; ring)
    obtain ⟨q, hq⟩ := (tildeFrob_eq_self_iff lam).1 hlamφ
    refine ⟨q, ?_, by rw [hGz, hq]⟩
    rintro rfl
    have hinj : Function.Injective (galIso σ).tildeMap := fun a b hab => by
      have := congrArg (galIso σ⁻¹).tildeMap hab
      rwa [← galIso_tildeMap_mul, ← galIso_tildeMap_mul, inv_mul_cancel, galIso_tildeMap_one,
        galIso_tildeMap_one] at this
    apply hz0
    apply hinj
    rw [hGz, hq, map_zero, zero_mul, map_zero]
  ·
    intro ρ
    have hall := mem_allRad_of_tildeFrob_eq (m := 1) (fun _ _ => (p : (𝓣).RobbaTilde) ^ (N + 1))
      (fun _ _ => pow_mem (natCast_mem _ p) _) (fun _ => z) (fun _ => by simp [hzφ]) 0
    exact mem_allRad.1 hall ρ
  ·
    set ρ0 := rhoMid p
    set ρs : Set.Ioo (0 : ℝ) 1 := ⟨min ((𝓣).edagRad yE) ρ0, lt_min ((𝓣).edagRad yE).2.1 ρ0.2.1,
      min_lt_of_left_lt ((𝓣).edagRad yE).2.2⟩ with hρsdef
    have hρs0 : (ρs : ℝ) ≤ ρ0 := min_le_right _ _
    have hys : y ∈ (𝓣).Econ ρs := (𝓣).Econ_anti (min_le_left _ _) ((𝓣).edagRad_spec yE)
    set ws : (𝓣).RobbaExt ρs := tTildeExt p ε ρs ^ (m + 1) * (𝓣).res hρs0 (fInf P0 ρ0).prod *
      (((⟨y, hys⟩ : (𝓣).Econ ρs)) : (𝓣).RobbaExt ρs) with hwsdef
    have hws : (𝓣).ofRad ρs ws = z := by
      rw [hwsdef, map_mul, map_mul, map_pow, ofRad_tTildeExt hε hζ, (𝓣).ofRad_res, hzdef]
      congr 1
      show (𝓣).econToTilde ρs ⟨y, hys⟩ = Y
      rw [hYdef, ← (𝓣).edagToTilde_apply hys]
    obtain ⟨n, hn⟩ : ∃ n, radSeq P0 n < ρs :=
      ((tendsto_radSeq P0).eventually (gt_mem_nhds ρs.2.1)).exists
    have hdiv : (𝓣).ξExt (ptSeq P0 n).1 ρs ∣ ws := by
      have h1 : (fInf P0 ρ0).part (n + 1) ∣ (fInf P0 ρ0).prod := (fInf P0 ρ0).part_dvd_prod _
      have h2 := map_dvd ((𝓣).res hρs0) h1
      have h3 : (𝓣).normPtExt (ptSeq P0 n).2 ρs ∣ (𝓣).res hρs0 ((fInf P0 ρ0).part (n + 1)) := by
        simp only [InfProd.part]
        rw [_root_.map_prod]
        refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.self_mem_range_succ n))
        rw [fInf_g, res_normPtExt]
      have h4 := ((𝓣).dvd_ξExt_iff_normPtExt (ptSeq P0 n).2 _).2 (h3.trans h2)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h4 _) _
    have key : ∀ (k : ℕ) (ρ : Set.Ioo (0 : ℝ) 1) (w : (𝓣).RobbaExt ρ),
        (𝓣).ptRad (ptSeq P0 k).1 < ρ → (𝓣).ofRad ρ w = z → (𝓣).ξExt (ptSeq P0 k).1 ρ ∣ w →
        ∃ (ρ' : Set.Ioo (0 : ℝ) 1) (w' : (𝓣).RobbaExt ρ'),
          (𝓣).ptRad ξ' < ρ' ∧ (𝓣).ofRad ρ' w' = z ∧ (𝓣).ξExt ξ' ρ' ∣ w' := by
      intro k
      induction k with
      | zero => intro ρ w h1 h2 h3; exact ⟨ρ, w, h1, h2, h3⟩
      | succ k ih =>
        intro ρ w h1 h2 h3
        rw [ptSeq_succ] at h1 h3
        set Q := ptSeq P0 k
        refine ih ((frob ℂ_[p] p).rootRadius ρ)
          ((p : (𝓣).RobbaExt _) ^ (N + 1) * (frob ℂ_[p] p).extFrobSymm ρ w) ?_ ?_ ?_
        · rw [rootRadius_coe]
          rw [ptRad_frobPt] at h1
          have hq0 := ((𝓣).ptRad_pos' Q.2).le
          calc (𝓣).ptRad Q.1 = ((𝓣).ptRad Q.1 ^ p) ^ ((p : ℝ)⁻¹) :=
                (Real.pow_rpow_inv_natCast hq0 hp.out.ne_zero).symm
            _ < (ρ : ℝ) ^ ((p : ℝ)⁻¹) :=
                Real.rpow_lt_rpow (pow_nonneg hq0 _) h1 (inv_pos.2 (Nat.cast_pos.2 hp.out.pos))
        · rw [map_mul, map_pow, map_natCast, ← (frob ℂ_[p] p).tildeFrobSymm_ofRad, h2, hzsymm]
        · obtain ⟨v, hv⟩ := h3
          refine Dvd.intro ((p : (𝓣).RobbaExt _) ^ (N + 1) * (frob ℂ_[p] p).extFrobSymm ρ v) ?_
          rw [hv, map_mul, ξExt_extFrobSymm Q ρ]
          ring
    obtain ⟨ρ', w', hρ', hw', hdw'⟩ := key n ρs ws (by rw [ptRad_ptSeq]; exact hn) hws hdiv
    intro ρ hρ w hw
    have hev' : (𝓣).ptEval hξ' hρ'.le w' = 0 := by
      obtain ⟨v, rfl⟩ := hdw'
      rw [map_mul, (𝓣).ptEval_ξExt, zero_mul]
    set μ : Set.Ioo (0 : ℝ) 1 := ⟨min ρ ρ', lt_min ρ.2.1 ρ'.2.1, min_lt_of_left_lt ρ.2.2⟩
    have hμ : (𝓣).ptRad ξ' ≤ μ := le_min hρ.le hρ'.le
    have hμρ : (μ : ℝ) ≤ ρ := min_le_left _ _
    have hμρ' : (μ : ℝ) ≤ ρ' := min_le_right _ _
    have heq : (𝓣).res hμρ w = (𝓣).res hμρ' w' :=
      (𝓣).ofRad_injective μ (by rw [(𝓣).ofRad_res, (𝓣).ofRad_res, hw, hw'])
    rw [← (𝓣).ptEval_res hξ' hμρ hμ w, heq, (𝓣).ptEval_res hξ' hμρ' hμ w', hev']
end GroundTheory.PAdicHodge.WAFrac
