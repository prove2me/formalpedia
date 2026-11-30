-- Prove2me | solution 1 for GlobalTheory.SmoothCentral.smooth_of_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:30:29.615236+00:00
-- url     : https://prove2.me/submissions/8f08569a-c20c-4b8d-b998-0a8d885c8884

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_21.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothOnGroupOfSpecial
import Theorems.hex_2e.hex_06.Thm_GlobalTheory_SmoothCentral_contDiff_det_real
import Theorems.hex_b1.hex_01.Thm_GlobalTheory_SmoothCentral_norm_det_of_inUJ
import Theorems.hex_33.hex_46.Thm_GlobalTheory_SmoothCentral_inUJ_smul
import Theorems.hex_02.hex_b7.Thm_GlobalTheory_SmoothCentral_norm_eq_one_of_pow
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_32.hex_e8.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_pow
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SmoothCentral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.SmoothCentral
theorem _root_.solution : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : Fin n → Bool) (m : ℤ) (f f' : Matrix (Fin n) (Fin n) ℂ → ℂ),
    (∀ z : ℂ, ‖z‖ = 1 → ∀ g ∈ SUset ε, f (z • g) = z ^ m * f' g) → SmoothS ε f' → SmoothOnG ε f := by
  intro n hn ε m f f' hf hS g₀ hg₀
  have hn0 : n ≠ 0 := by omega
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  set d₀ := g₀.det with hd₀def
  have hd₀ : ‖d₀‖ = 1 := norm_det_of_inUJ hg₀
  have hd₀ne : d₀ ≠ 0 := by intro h; rw [h, norm_zero] at hd₀; exact zero_ne_one hd₀
  set z₀ := Complex.exp (Complex.log d₀ / n) with hz₀def
  have hz₀n : z₀ ^ n = d₀ := by
    rw [hz₀def, ← Complex.exp_nat_mul]
    have : (n : ℂ) * (Complex.log d₀ / n) = Complex.log d₀ := by field_simp
    rw [this, Complex.exp_log hd₀ne]
  have hz₀ne : z₀ ≠ 0 := Complex.exp_ne_zero _
  have hz₀norm : ‖z₀‖ = 1 := norm_eq_one_of_pow hn0 (by rw [← norm_pow, hz₀n, hd₀])
  set L : Matrix (Fin n) (Fin n) ℂ → ℂ := fun x => Complex.log (x.det / d₀) with hLdef
  set ζ : Matrix (Fin n) (Fin n) ℂ → ℂ := fun x => z₀ * Complex.exp (L x / n) with hζdef
  set ζi : Matrix (Fin n) (Fin n) ℂ → ℂ := fun x => z₀⁻¹ * Complex.exp (-(L x / n)) with hζidef
  set U : Set (Matrix (Fin n) (Fin n) ℂ) := {x | x.det / d₀ ∈ Complex.slitPlane} with hUdef
  have hUo : IsOpen U := Complex.isOpen_slitPlane.preimage ((contDiff_det_real.continuous).div_const _)
  have hg₀U : g₀ ∈ U := by
    show g₀.det / d₀ ∈ Complex.slitPlane
    rw [← hd₀def, div_self hd₀ne]; exact Complex.one_mem_slitPlane
  have hL : ContDiffOn ℝ ∞ L U := by
    intro x hx
    have h1 : ContDiffAt ℝ ∞ (fun x : Matrix (Fin n) (Fin n) ℂ => x.det / d₀) x :=
      (contDiff_det_real.div_const d₀).contDiffAt
    have h2 : ContDiffAt ℝ ∞ Complex.log (x.det / d₀) := (Complex.contDiffAt_log hx).restrict_scalars ℝ
    exact (h2.comp x h1).contDiffWithinAt
  have hζi : ContDiffOn ℝ ∞ ζi U := contDiffOn_const.mul ((hL.div_const _).neg.cexp)
  have hζ : ContDiffOn ℝ ∞ ζ U := contDiffOn_const.mul ((hL.div_const _).cexp)
  have hh : ContDiffOn ℝ ∞ (fun x => ζi x • x) U := hζi.smul contDiffOn_id
  have hζζi : ∀ x, ζ x * ζi x = 1 := by
    intro x
    simp only [hζdef, hζidef]
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hz₀ne, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hζne : ∀ x, ζ x ≠ 0 := fun x => left_ne_zero_of_mul_eq_one (hζζi x)
  have hζn : ∀ x ∈ U, ζ x ^ n = x.det := by
    intro x hx
    have hx0 : x.det / d₀ ≠ 0 := Complex.slitPlane_ne_zero hx
    simp only [hζdef]
    rw [mul_pow, hz₀n, ← Complex.exp_nat_mul]
    have : (n : ℂ) * (L x / n) = L x := by field_simp
    rw [this]
    simp only [hLdef]
    rw [Complex.exp_log hx0]
    field_simp
  have hζig₀ : ζi g₀ = z₀⁻¹ := by
    simp only [hζidef, hLdef]
    rw [← hd₀def, div_self hd₀ne, Complex.log_one, zero_div, neg_zero, Complex.exp_zero, mul_one]
  have hinvnorm : ‖z₀⁻¹‖ = 1 := by rw [norm_inv, hz₀norm, inv_one]
  have hg₁ : z₀⁻¹ • g₀ ∈ SUset ε := by
    refine ⟨inUJ_smul hg₀ hinvnorm, ?_⟩
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hz₀n, ← hd₀def, inv_mul_cancel₀ hd₀ne]
  obtain ⟨U', F', hU'o, hg₁U', hF', hF'eq⟩ := hS _ hg₁
  have hzpow : ContDiffOn ℝ ∞ (fun x => ζ x ^ m) U := by
    intro x hx
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · simpa only [zpow_natCast] using (hζ x hx).pow k
    · refine (((hζ x hx).pow k).inv (pow_ne_zero k (hζne x))).congr (fun y _ => ?_) ?_ <;>
        simp [_root_.zpow_neg]
  refine ⟨U ∩ (fun x => ζi x • x) ⁻¹' U', fun x => ζ x ^ m * F' (ζi x • x),
    hh.continuousOn.isOpen_inter_preimage hUo hU'o, ⟨hg₀U, ?_⟩, ?_, ?_⟩
  · show ζi g₀ • g₀ ∈ U'
    rw [hζig₀]; exact hg₁U'
  · exact (hzpow.mono Set.inter_subset_left).mul
      (hF'.comp (hh.mono Set.inter_subset_left) fun x hx => hx.2)
  · intro x hx hxU
    have hxdet : ‖x.det‖ = 1 := norm_det_of_inUJ hxU
    have hnorm : ‖ζ x‖ = 1 := norm_eq_one_of_pow hn0 (by rw [← norm_pow, hζn x hx.1, hxdet])
    have hζi_eq : ζi x = (ζ x)⁻¹ := eq_inv_of_mul_eq_one_right (hζζi x)
    have hinorm : ‖ζi x‖ = 1 := by rw [hζi_eq, norm_inv, hnorm, inv_one]
    have hdet0 : x.det ≠ 0 := by intro h; rw [h, norm_zero] at hxdet; exact zero_ne_one hxdet
    have hmem : ζi x • x ∈ SUset ε := by
      refine ⟨inUJ_smul hxU hinorm, ?_⟩
      rw [Matrix.det_smul, Fintype.card_fin, hζi_eq, inv_pow, hζn x hx.1, inv_mul_cancel₀ hdet0]
    calc f x = f (ζ x • (ζi x • x)) := by rw [smul_smul, hζζi, one_smul]
      _ = ζ x ^ m * f' (ζi x • x) := hf _ hnorm _ hmem
      _ = ζ x ^ m * F' (ζi x • x) := by rw [hF'eq _ hx.2 hmem]
end GlobalTheory.SmoothCentral
