-- Prove2me | solution 1 for GroundTheory.PAdicHodge.false_of_kummerC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:30:08.746527+00:00
-- url     : https://prove2.me/submissions/ade5de8b-096e-485a-845a-b4c7374ac68a

import Mathlib
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Theorems.hex_36.hex_f8.Thm_GroundTheory_PAdicHodge_exists_norm_le_of_norm_lt_one_finite
import Theorems.hex_8c.hex_b6.Thm_GroundTheory_PAdicHodge_gal_smul_untilt_iterate_of_eq_mul
import Theorems.hex_9a.hex_46.Thm_GroundTheory_PAdicHodge_norm_natCast_p_cp
import Theorems.hex_38.hex_b8.Thm_GroundTheory_PAdicHodge_norm_eq_one_of_pow_eq
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_e5.hex_3a.Thm_GroundTheory_LocalField_WeilGroup_coe_inertiaEquiv_apply
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_91.hex_9d.Thm_GroundTheory_LocalField_WeilGroup_toGal_mk
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_52.hex_80.Thm_GroundTheory_PAdicHodge_IntermediateField_norm_coe
import Theorems.hex_3b.hex_b0.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_norm_untilt_iterate_pow
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_68.hex_12.Thm_GroundTheory_PAdicHodge_WittTilt_norm_p_lt_one
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_7a.hex_b5.Thm_GroundTheory_PAdicHodge_coe_untilt_iterate_pow_eq_one
import Theorems.hex_99.hex_7a.Thm_GroundTheory_PAdicHodge_exists_eq_coe_of_forall_smul_eq
import Theorems.hex_c0.hex_fe.Thm_GroundTheory_PAdicHodge_galCp_apply
import Theorems.hex_f7.hex_40.Thm_GroundTheory_PAdicHodge_gal_smul_eq_pow_of_pow_eq_one
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_95.hex_fb.Thm_GroundTheory_PAdicHodge_tiltGal_eq_mul_epsPow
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
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.WeilGroup.coe_inertiaEquiv_apply
attribute [local simp] GroundTheory.LocalField.WeilGroup.toGal_mk
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.one_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.zero_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
attribute [local instance] GroundTheory.PAdicHodge.instNeZeroPowPrime'
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge
theorem _root_.solution [FiniteDimensional ℚ_[p] K] {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt (φi ε) ≠ 1) {n : ℕ} (f : Fin n → ℚ_[p]) (l : ℚ_[p]) (x : Fin n → 𝒪♭)
    (hx0 : ∀ i, x i ≠ 0)
    (hfix : ∀ i, ∀ σ : Gal(PadicAlgCl p/K),
      σ • ((PreTilt.untilt (x i) : 𝒪) : ℂ_[p]) = ((PreTilt.untilt (x i) : 𝒪) : ℂ_[p]))
    (hunit : ∀ i, ‖((PreTilt.untilt (x i) : 𝒪) : ℂ_[p])‖ = 1)
    (H : ∀ σ : Gal(PadicAlgCl p/K), (kummerC hε hζ σ : ℚ_[p]) =
      ∑ i, f i * (kummerCocycle hε hζ (hx0 i) (hfix i) σ : ℚ_[p]) +
        l * (((cycloChar K σ : ℤ_[p]) : ℚ_[p]) - 1)) : False := by

  have hpn : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hsc : ∀ q : ℚ_[p], ∃ e : ℕ, ∀ e' ≥ e, ‖(p : ℚ_[p]) ^ e' * q‖ ≤ 1 := by
    intro q
    obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < ‖q‖ + 1)) hpn
    refine ⟨e, fun e' he' => ?_⟩
    rw [norm_mul, norm_pow]
    have h1 : ‖(p : ℚ_[p])‖ ^ e' ≤ ‖(p : ℚ_[p])‖ ^ e :=
      pow_le_pow_of_le_one (norm_nonneg _) hpn.le he'
    have h2 := mul_lt_mul_of_pos_right he (by positivity : (0 : ℝ) < ‖q‖ + 1)
    rw [inv_mul_cancel₀ (by positivity)] at h2
    nlinarith [norm_nonneg q, pow_nonneg (norm_nonneg (p : ℚ_[p])) e']
  choose E hE using hsc
  set e : ℕ := ∑ i, E (f i) + E l with he
  have hef : ∀ i, ‖(p : ℚ_[p]) ^ e * f i‖ ≤ 1 := fun i => hE _ e (by
    have := Finset.single_le_sum (f := fun j => E (f j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega)
  have hel : ‖(p : ℚ_[p]) ^ e * l‖ ≤ 1 := hE _ e (by omega)
  set μ : Fin n → ℤ_[p] := fun i => ⟨(p : ℚ_[p]) ^ e * f i, hef i⟩ with hμ
  set ν : ℤ_[p] := ⟨(p : ℚ_[p]) ^ e * l, hel⟩ with hν
  set κ : Fin n → Gal(PadicAlgCl p/K) → ℤ_[p] := fun i => kummerCocycle hε hζ (hx0 i) (hfix i) with hκ
  have HZ : ∀ σ : Gal(PadicAlgCl p/K), (p : ℤ_[p]) ^ e * kummerC hε hζ σ + ν =
      ∑ i, μ i * κ i σ + ν * (cycloChar K σ : ℤ_[p]) := by
    intro σ
    apply PadicInt.ext
    have hs : ∑ i, ((μ i * κ i σ : ℤ_[p]) : ℚ_[p]) =
        ∑ i, (p : ℚ_[p]) ^ e * (f i * (κ i σ : ℚ_[p])) :=
      Finset.sum_congr rfl fun i _ => by rw [PadicInt.coe_mul]; ring
    have hνc : (ν : ℚ_[p]) = (p : ℚ_[p]) ^ e * l := rfl
    rw [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, H σ,
      PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_sum, hs, hνc, ← Finset.mul_sum]
    ring

  obtain ⟨δ, hδ1, hδ⟩ := exists_norm_le_of_norm_lt_one_finite K

  have hlevel : ∀ m : ℕ, ((p : ℝ)⁻¹) ^ p ^ e ≤ δ ^ p ^ m := by
    intro m
    set ζ : ℂ_[p] := ((PreTilt.untilt (φi^[m] ε) : 𝒪) : ℂ_[p]) with hζdef
    set π : ℂ_[p] := ((PreTilt.untilt (φi^[m] (pFlat p)) : 𝒪) : ℂ_[p]) with hπdef
    set u : Fin n → ℂ_[p] := fun i => ((PreTilt.untilt (φi^[m] (x i)) : 𝒪) : ℂ_[p]) with hudef
    have hζ1 : ζ ^ p ^ m = 1 := coe_untilt_iterate_pow_eq_one hε m
    have hζn : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq (pow_ne_zero _ hp.out.ne_zero) (by
      rw [← norm_pow, hζ1, norm_one])
    have hun : ∀ i, ‖u i‖ = 1 := fun i => norm_eq_one_of_pow_eq (pow_ne_zero _ hp.out.ne_zero) (by
      rw [hudef, IsPerfectoidField.norm_untilt_iterate_pow, hunit i])
    have hπn : ‖π‖ ^ p ^ m = (p : ℝ)⁻¹ := by
      rw [hπdef, IsPerfectoidField.norm_untilt_iterate_pow, coe_untilt_pFlat, norm_natCast_p_cp]
    have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    have hπ1 : ‖π‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg π) (pow_ne_zero _ hp.out.ne_zero)).1
      (by rw [hπn]; exact hpinv)
    set A : Fin n → ℕ := fun i => (PadicInt.toZModPow m (μ i)).val with hA
    set B : ℕ := (PadicInt.toZModPow m ν).val with hB
    set P : ℂ_[p] := ∏ i, u i ^ A i with hP
    have hζ0 : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hζn; exact zero_ne_one hζn
    have hPn : ‖P‖ = 1 := by rw [hP, norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, hun i, one_pow]
    have hP0 : P ≠ 0 := by intro h; rw [h, norm_zero] at hPn; exact zero_ne_one hPn
    set N : ℂ_[p] := ζ ^ B * P with hN
    set Y : ℂ_[p] := π ^ p ^ e * N⁻¹ with hY
    have hYfix : ∀ σ : Gal(PadicAlgCl p/K), σ • Y = Y := by
      intro σ
      set cm := (PadicInt.toZModPow m (kummerC hε hζ σ)).val with hcm
      set χm := (PadicInt.toZModPow m (cycloChar K σ : ℤ_[p])).val with hχm
      set κm : Fin n → ℕ := fun i => (PadicInt.toZModPow m (κ i σ)).val with hκm
      set S : ℕ := ∑ i, κm i * A i with hS
      have hπσ : σ • π = π * ζ ^ cm :=
        gal_smul_untilt_iterate_of_eq_mul hε
          (tiltGal_eq_mul_epsPow hε hζ pFlat_ne_zero gal_smul_coe_untilt_pFlat σ) m
      have huσ : ∀ i, σ • u i = u i * ζ ^ κm i := fun i =>
        gal_smul_untilt_iterate_of_eq_mul hε (tiltGal_eq_mul_epsPow hε hζ (hx0 i) (hfix i) σ) m
      have hζσ : σ • ζ = ζ ^ χm := gal_smul_eq_pow_of_pow_eq_one σ hζ1
      have hexp : ζ ^ (χm * B + S) = ζ ^ (p ^ e * cm + B) := by
        apply pow_eq_pow_of_mod_eq hζ1
        rw [← ZMod.natCast_eq_natCast_iff', hS]
        have h := congrArg (PadicInt.toZModPow m) (HZ σ)
        simp only [map_add, map_mul, map_pow, map_natCast, map_sum] at h
        push_cast
        simp only [hcm, hχm, hκm, hA, hB, ZMod.natCast_val, ZMod.cast_id', id]
        rw [h, Finset.sum_congr rfl fun i _ => mul_comm ((PadicInt.toZModPow m) (κ i σ)) _]
        ring
      have hσP : σ • P = P * ζ ^ S := by
        rw [hP, hS, ← galCp_apply, map_prod]
        simp only [map_pow, galCp_apply, huσ, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
          Finset.prod_pow_eq_pow_sum]
      have hσN : σ • N = ζ ^ (p ^ e * cm) * N := by
        rw [hN, ← galCp_apply, map_mul, map_pow, galCp_apply, galCp_apply, hζσ, hσP, ← pow_mul]
        have h2 : ζ ^ (χm * B) * ζ ^ S = ζ ^ (p ^ e * cm) * ζ ^ B := by
          rw [← pow_add, ← pow_add, hexp]
        linear_combination P * h2
      rw [hY, ← galCp_apply, map_mul, map_inv₀, map_pow, galCp_apply, galCp_apply, hπσ, hσN, mul_pow,
        ← pow_mul, mul_inv, mul_comm cm, ← mul_assoc, mul_assoc (π ^ p ^ e), mul_inv_cancel₀
          (pow_ne_zero _ hζ0), mul_one]
    obtain ⟨yK, hyK⟩ := exists_eq_coe_of_forall_smul_eq hYfix
    have hYn : ‖Y‖ = ‖π‖ ^ p ^ e := by
      simp only [hY, hN, norm_mul, norm_inv, norm_pow, hζn, hPn, one_pow, mul_one, inv_one]
    have hy1 : ‖(yK : PadicAlgCl p)‖ < 1 := by
      rw [← UniformSpace.Completion.norm_coe, hyK, hYn]
      exact pow_lt_one₀ (norm_nonneg _) hπ1 (pow_ne_zero _ hp.out.ne_zero)
    have hyδ := hδ _ yK.2 hy1
    rw [← UniformSpace.Completion.norm_coe, hyK, hYn] at hyδ
    calc ((p : ℝ)⁻¹) ^ p ^ e = (‖π‖ ^ p ^ e) ^ p ^ m := by rw [← pow_mul, mul_comm, pow_mul, hπn]
      _ ≤ δ ^ p ^ m := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hyδ _

  have ha : (0 : ℝ) < ((p : ℝ)⁻¹) ^ p ^ e :=
    pow_pos (inv_pos.2 (by exact_mod_cast hp.out.pos)) _
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · have h := hlevel 0
    rw [pow_zero, pow_one] at h
    linarith
  · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one ha hδ1
    have h1 : δ ^ p ^ m ≤ δ ^ m :=
      pow_le_pow_of_le_one hδ0.le hδ1.le (Nat.lt_pow_self hp.out.one_lt).le
    linarith [hlevel m]
end GroundTheory.PAdicHodge
