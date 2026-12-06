-- Prove2me | Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T19:58:31.267558+00:00
-- url     : https://prove2.me/theorems/be16e3b9-815a-5a4d-a78b-6a3b39d6c326
-- title:
--   Exists Gen Is Unit Sub
-- statement:
--   Definitions and structural lemmas for Exists Gen Is Unit Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsGenIsUnitSub.lean

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_fc.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUltrametricDistFinExt
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAdicCompleteOfPowLe
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_e0.Thm_GlobalTheory_ArtinSchreierWitt_fixed_frob
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BKReal_PiSys_Kunr_le_field
import Theorems.hex_fe.hex_98.Thm_GlobalTheory_BKReal_PiSys_isUnit_inclW_ev_eis
import Theorems.hex_82.hex_df.Thm_GlobalTheory_BKReal_PiSys_isUnit_inclW_teich
import Theorems.hex_5e.hex_f1.Thm_GlobalTheory_BKReal_coeff_sigma_pow
import Theorems.hex_c0.hex_74.Thm_GlobalTheory_BKReal_exists_gen
import Theorems.hex_6e.hex_e8.Thm_GlobalTheory_BKReal_sigma_pow_eq_one
import Theorems.hex_1c.hex_e6.Thm_GlobalTheory_BKReal_span_teich
import Theorems.hex_b4.hex_c1.Thm_GlobalTheory_BKReal_wA_teich
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_37.hex_1e.Thm_GlobalTheory_BK_frob_mem_A
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_6a.hex_9c.Thm_GlobalTheory_Cyc_IoMap_algHom_exists
import Theorems.hex_54.hex_45.Thm_GlobalTheory_Cyc_IoMap_complete_teich
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_01.hex_68.Thm_GlobalTheory_HWL_TensorWitt_complete_tensor
import Theorems.hex_da.hex_1b.Thm_GlobalTheory_HWL_TensorWitt_inclW_injective
import Theorems.hex_d1.hex_27.Thm_GlobalTheory_HWL_TensorWitt_not_isUnit_teich
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_19.hex_4f.Thm_GlobalTheory_MemLoc_IsTiltOf_pow_eq_one
import Theorems.hex_30.hex_61.Thm_GlobalTheory_MemLoc_IsTiltOf_untilt_eq
import Theorems.hex_9b.hex_fa.Thm_GlobalTheory_Per_AinfComplete_eq_zero_of_haus
import Theorems.hex_e3.hex_ef.Thm_GlobalTheory_Per_AinfComplete_summ_of_precomplete
import Theorems.hex_ab.hex_3b.Thm_GlobalTheory_Prism_inclW_injective
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d7.hex_85.Thm_GlobalTheory_UnramIdem_exists_gen
import Theorems.hex_f2.hex_9c.Thm_GlobalTheory_UnramIdem_exists_lift
import Theorems.hex_a2.hex_bb.Thm_GlobalTheory_UnramIdem_hom_ext
import Theorems.hex_04.hex_17.Thm_GlobalTheory_UnramIdem_ringHom_eq
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK
open scoped Formalism.Per
namespace GlobalTheory.BKReal
section Glue
variable {O B R : Type} [CommRing O] [CommRing B] [CommRing R] [Algebra O B] [Algebra O R]
  {a : ℕ} [NeZero a] (c : (ZMod a → O) →ₐ[O] R) (f : B →ₐ[O] R)
def idem (τ : ZMod a) : R := c (Pi.single τ 1)
theorem idem_mul_self (τ : ZMod a) : idem c τ * idem c τ = idem c τ := by
  rw [idem, ← map_mul, ← Pi.single_mul, one_mul]
theorem idem_mul_of_ne {τ σ : ZMod a} (h : τ ≠ σ) : idem c τ * idem c σ = 0 := by
  rw [idem, idem, ← map_mul, ← map_zero c]
  congr 1
  ext ρ
  by_cases h1 : ρ = τ
  · simp [h1, h]
  · simp [h1]
theorem sum_idem : ∑ τ, idem c τ = 1 := by
  simp only [idem]
  rw [← map_sum, Finset.univ_sum_single (fun _ : ZMod a => (1 : O))]
  exact map_one c
theorem idem_mul_sum (x : ZMod a → R) (τ : ZMod a) : idem c τ * ∑ σ, idem c σ * x σ = idem c τ * x τ := by
  rw [Finset.mul_sum, Finset.sum_eq_single τ (fun σ _ h => by
    rw [← mul_assoc, idem_mul_of_ne c h.symm, zero_mul]) (by simp), ← mul_assoc, idem_mul_self]
def glue : (ZMod a → B) →ₐ[O] R where
  toFun x := ∑ τ, idem c τ * f (x τ)
  map_one' := by simp [sum_idem]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_mul' x y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [mul_right_comm, idem_mul_sum, Pi.mul_apply, map_mul]
    ring
  commutes' o := by
    simp only [Pi.algebraMap_apply, AlgHom.commutes]
    rw [← Finset.sum_mul, sum_idem, one_mul]
theorem glue_apply (x : ZMod a → B) : glue c f x = ∑ τ, idem c τ * f (x τ) := rfl
theorem idem_mul_glue (x : ZMod a → B) (τ : ZMod a) : idem c τ * glue c f x = idem c τ * f (x τ) :=
  idem_mul_sum c _ τ
variable {c f} in

theorem map_glue {B' R' : Type} [CommRing B'] [CommRing R'] [Algebra O B'] [Algebra O R']
    {c' : (ZMod a → O) →ₐ[O] R'} {f' : B' →ₐ[O] R'} (s : R →+* R') (k : ZMod a)
    (hs : ∀ τ, s (idem c τ) = idem c' (τ + k)) {x : ZMod a → B} {y : ZMod a → B'}
    (h : ∀ τ, s (f (x (τ - k))) = f' (y τ)) : s (glue c f x) = glue c' f' y := by
  rw [glue_apply, glue_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun τ => ?_
  rw [map_mul, hs, Equiv.coe_addRight, ← h, add_sub_cancel_right]
theorem tensor_hom_ext {Z W J : Type} [CommRing Z] [CommRing W] [Algebra Z O] [Algebra Z W] {v : J → W}
    (hv : Submodule.span Z (Set.range v) = ⊤) (f g : O ⊗[Z] W →ₐ[O] R)
    (h : ∀ i, f (1 ⊗ₜ v i) = g (1 ⊗ₜ v i)) : f = g := by
  have h1 : ∀ w, f (1 ⊗ₜ w) = g (1 ⊗ₜ w) := fun w => by
    have hw : w ∈ Submodule.span Z (Set.range v) := hv ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | zero => simp
    | add x y _ _ hx hy => simp only [tmul_add, map_add, hx, hy]
    | smul c x _ hx => rw [tmul_smul, ← algebraMap_smul O c, map_smul, map_smul, hx]
  ext1 x
  induction x with
  | zero => simp
  | tmul o w =>
    have : o ⊗ₜ[Z] w = o • ((1 : O) ⊗ₜ[Z] w) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, h1]
  | add x y hx hy => simp only [map_add, hx, hy]
theorem bijective_lift {Z W J I : Type} [CommRing Z] [CommRing W] [Algebra Z O] [Algebra Z W] [Fintype I]
    (emb : I → W →ₐ[Z] O) {v : J → W} (hv : Submodule.span Z (Set.range v) = ⊤) (t : W)
    (ht : ∀ j, v j = 0 ∨ ∃ k : ℕ, v j = t ^ k) (hu : ∀ i j, i ≠ j → IsUnit (emb i t - emb j t))
    (f : Polynomial Z) (hfm : f.Monic) (hfd : f.natDegree ≤ Fintype.card I) (h0 : Polynomial.aeval t f = 0)
    (hroot : ∀ i, Polynomial.aeval (emb i t) f = 0) :
    Function.Bijective (Algebra.TensorProduct.lift (Algebra.ofId O (I → O)) (AlgHom.pi emb)
      fun _ _ => Commute.all _ _) := by
  rcases subsingleton_or_nontrivial O with hO | hO
  · have := Module.subsingleton O (O ⊗[Z] W)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  set Φ := Algebra.TensorProduct.lift (Algebra.ofId O (I → O)) (AlgHom.pi emb) fun _ _ => Commute.all _ _
  obtain ⟨s, hs⟩ := GlobalTheory.UnramIdem.exists_lift (R := O ⊗[Z] W) hu (f.map (algebraMap Z O)) (hfm.map _)
    (by rwa [hfm.natDegree_map]) (fun τ => by rw [Polynomial.eval_map_algebraMap, hroot]) (1 ⊗ₜ t) (by
      rw [Polynomial.aeval_map_algebraMap]
      exact (Polynomial.aeval_algHom_apply (Algebra.TensorProduct.includeRight : W →ₐ[Z] O ⊗[Z] W) t f).trans
        (by rw [h0, map_zero]))
  have h2 : Φ (1 ⊗ₜ t) = fun τ => emb τ t := funext fun τ => by simp [Φ]
  have h3 : Φ.comp s = AlgHom.id _ _ :=
    GlobalTheory.UnramIdem.hom_ext hu _ _ (by rw [AlgHom.comp_apply, hs, h2]; rfl)
  have h4 : s.comp Φ = AlgHom.id _ _ := by
    refine tensor_hom_ext hv _ _ fun x => ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    rcases ht x with h | ⟨k, h⟩
    · rw [h, tmul_zero, map_zero, map_zero]
    · have h5 : (1 : O) ⊗ₜ[Z] (t ^ k) = ((1 : O) ⊗ₜ[Z] t) ^ k := by
        rw [Algebra.TensorProduct.tmul_pow, one_pow]
      rw [h, h5, map_pow, map_pow, h2, hs]
  exact ⟨Function.LeftInverse.injective (g := s) (AlgHom.congr_fun h4),
    Function.RightInverse.surjective (g := s) (AlgHom.congr_fun h3)⟩
end Glue
variable {l : ℕ} [hl : Fact l.Prime]
section Sigma
variable (a : ℕ) [NeZero a]
variable (l) in

def sigmaNeg (τ : ZMod a) : Wq l a ≃ₐ[ℤ_[l]] Wq l a := sigma l a ^ (-τ).val
theorem sigmaNeg_zero : sigmaNeg l a 0 = 1 := by simp [sigmaNeg]
theorem sigmaNeg_mul (τ : ZMod a) : sigmaNeg l a τ * sigma l a = sigmaNeg l a (τ - 1) := by
  rw [sigmaNeg, sigmaNeg, ← pow_succ]
  refine pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_) (sigma_pow_eq_one l a)
  simp only [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  ring
theorem mul_sigmaNeg (τ : ZMod a) : sigma l a * sigmaNeg l a τ = sigmaNeg l a (τ - 1) := by
  rw [← sigmaNeg_mul, sigmaNeg, ← pow_succ, ← pow_succ']
theorem exists_monic (t : Wq l a) : ∃ f : Polynomial ℤ_[l], f.Monic ∧ f.natDegree = a ∧
    ∀ τ, Polynomial.aeval (sigmaNeg l a τ t) f = 0 := by
  let P : Polynomial (Wq l a) := ∏ τ : ZMod a, (Polynomial.X - Polynomial.C (sigmaNeg l a τ t))
  have hPm : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hPσ : P.map (sigma l a : Wq l a →+* Wq l a) = P := by
    rw [Polynomial.map_prod]
    refine Fintype.prod_equiv (Equiv.subRight 1) _ _ fun τ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Equiv.subRight_apply, ← mul_sigmaNeg]
    rfl
  have hPl : P ∈ Polynomial.lifts (algebraMap ℤ_[l] (Wq l a)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨y, hy⟩ := GlobalTheory.ArtinSchreierWitt.fixed_frob l (Fq l a) (P.coeff n)
      ((Polynomial.coeff_map _ n).symm.trans (congrArg (Polynomial.coeff · n) hPσ))
    exact ⟨y, hy.symm⟩
  obtain ⟨f, hf, hfd, hfm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hPl hPm
  have hroot : ∀ τ, Polynomial.aeval (sigmaNeg l a τ t) f = 0 := fun τ => by
    rw [← Polynomial.eval_map_algebraMap, hf, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ τ) (by simp)
  refine ⟨f, hfm, ?_, hroot⟩
  rw [hfd, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  simp
theorem exists_gen_isUnit_sub : ∃ z : Fq l a, (∀ x : Fq l a, x ≠ 0 → ∃ k : ℕ, x = z ^ k) ∧
    ∀ τ σ : ZMod a, τ ≠ σ →
      IsUnit (sigmaNeg l a τ (WittVector.teichmuller l z) - sigmaNeg l a σ (WittVector.teichmuller l z)) := by
  obtain ⟨z, ω, hω, hz, h⟩ := exists_gen l a
  refine ⟨z, h, fun τ σ hne => WittVector.isUnit_of_coeff_zero_ne_zero _ fun he => ?_⟩
  rw [← WittVector.constantCoeff_apply, map_sub, sub_eq_zero, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, sigmaNeg, sigmaNeg, coeff_sigma_pow, coeff_sigma_pow,
    WittVector.teichmuller_coeff_zero] at he
  have h2 : ω ^ l ^ (-τ).val = ω ^ l ^ (-σ).val := (algebraMap (Om l) ℂ_[l]).injective (by
    have h5 := congrArg (fun y : Fq l a => (((Fq.val l a y).untilt : OC l) : ℂ_[l])) he
    simp only [map_pow, SubmonoidClass.coe_pow, GlobalTheory.MemLoc.IsTiltOf.untilt_eq hz] at h5 ⊢
    exact h5)
  have hvv : (-τ).val ≠ (-σ).val := fun h => hne (neg_injective (ZMod.val_injective _ h))
  have hlt : ∀ i < a, l ^ i < l ^ a - 1 := fun i hi => by
    have ha : 2 ≤ a := by have := ZMod.val_lt (-τ); have := ZMod.val_lt (-σ); omega
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
    have h3 : l ^ i ≤ l ^ (b + 1) := Nat.pow_le_pow_right hl.out.pos (by omega)
    have h4 : 1 < l ^ (b + 1) := Nat.one_lt_pow (by omega) hl.out.one_lt
    have h5 : l ^ (b + 1) * 2 ≤ l ^ (b + 2) := Nat.mul_le_mul_left _ hl.out.two_le
    omega
  exact hvv (Nat.pow_right_injective hl.out.two_le
    (hω.pow_inj (hlt _ (ZMod.val_lt _)) (hlt _ (ZMod.val_lt _)) h2))
end Sigma
section Coeff
variable {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O] (t : Wq l a →ₐ[ℤ_[l]] O)
def emb (τ : ZMod a) : Wq l a →ₐ[ℤ_[l]] O := t.comp (sigmaNeg l a τ).toAlgHom
def splitHom : O ⊗[ℤ_[l]] Wq l a →ₐ[O] (ZMod a → O) :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (AlgHom.pi (emb t)) fun _ _ => Commute.all _ _
theorem splitHom_bijective : Function.Bijective (splitHom t) := by
  obtain ⟨z, h, hu⟩ := exists_gen_isUnit_sub (l := l) a
  obtain ⟨f, hfm, hfd, hroot⟩ := exists_monic a (WittVector.teichmuller l z)
  have h2 := hroot 0
  rw [sigmaNeg_zero, AlgEquiv.one_apply] at h2
  refine bijective_lift (emb t) (span_teich l a) _ (fun x => ?_)
    (fun τ σ hne => by
      have := (hu τ σ hne).map t
      rw [map_sub] at this
      exact this) f hfm (by rw [hfd, ZMod.card]) h2
    fun τ => (Polynomial.aeval_algHom_apply t (sigmaNeg l a τ _) f).trans (by rw [hroot, map_zero])
  rcases eq_or_ne x 0 with rfl | h0
  · exact Or.inl (WittVector.teichmuller_zero l)
  · exact Or.inr ((h x h0).imp fun k hk => by rw [hk, map_pow])
def splitEquiv : O ⊗[ℤ_[l]] Wq l a ≃ₐ[O] (ZMod a → O) := AlgEquiv.ofBijective _ (splitHom_bijective t)
def galA (g : GQ l) : Ainf l →ₐ[ℤ_[l]] Ainf l where
  toRingHom := Per.σA g
  commutes' := fun r =>
    WittVector.map_injective (algebraMap (OCb l) (Cb l)) (IsFractionRing.injective (OCb l) (Cb l))
      ((galW_inclW g _).symm.trans (((congrArg (galW l g) ((inclWA l).commutes r)).trans
        ((galW l g).commutes r)).trans ((inclWA l).commutes r).symm))
variable (l O) in

abbrev OA : Type := O ⊗[ℤ_[l]] Ainf l
variable (l O) in

abbrev OW : Type := O ⊗[ℤ_[l]] WCb l
variable (l O) in

def inclO : OA l O →ₐ[O] OW l O := Algebra.TensorProduct.map (AlgHom.id _ _) (inclWA l)
variable (l O) in

def frobOW : OW l O →ₐ[O] OW l O := Algebra.TensorProduct.map (AlgHom.id _ _) (frobW l)
variable (l O) in

def frobOA : OA l O →ₐ[O] OA l O :=
  Algebra.TensorProduct.map (AlgHom.id _ _) (GlobalTheory.Cyc.IoMap.frobA l)
variable (O) in

def galOA (g : GQ l) : OA l O →ₐ[O] OA l O := Algebra.TensorProduct.map (AlgHom.id _ _) (galA g)
variable (O) in

def galOW (g : GQ l) : OW l O →ₐ[O] OW l O :=
  Algebra.TensorProduct.map (AlgHom.id _ _) (galW l g).toAlgHom
theorem inclO_injective [Module.Free ℤ_[l] O] : Function.Injective (inclO l O) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := O) (inclWA l).toLinearMap inclW_injective
def constA : (ZMod a → O) →ₐ[O] OA l O :=
  (Algebra.TensorProduct.map (AlgHom.id _ _) (wA l a)).comp (splitEquiv t).symm.toAlgHom
def constW : (ZMod a → O) →ₐ[O] OW l O := (inclO l O).comp (constA t)
theorem constA_splitHom (x : O ⊗[ℤ_[l]] Wq l a) :
    constA t (splitHom t x) = Algebra.TensorProduct.map (AlgHom.id O _) (wA l a) x :=
  congrArg (Algebra.TensorProduct.map (AlgHom.id O _) (wA l a)) ((splitEquiv t).symm_apply_apply x)
variable (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
variable {K} (l) in

def frobAc (f : ZMod a → A O K) : ZMod a → A O K :=
  fun τ => ⟨frob _ l (f (τ - 1)), frob_mem_A l (f (τ - 1)).2⟩
def toAc : (Wq l a)⟦X⟧ →+* (ZMod a → A O K) :=
  RingHom.pi fun τ => (equivA O K).toRingEquiv.toRingHom.comp
    (PowerSeries.map (emb t τ).toRingHom)
namespace PiSys
variable {e : ℕ} (ϖ : PiSys l e) (O)
def teichR : OA l O := 1 ⊗ₜ ϖ.teich
variable [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
theorem complete_teichR : IsAdicComplete (Ideal.span {ϖ.teichR O}) (OA l O) :=
  GlobalTheory.HWL.TensorWitt.complete_tensor (Module.Free.chooseBasis ℤ_[l] O) _ (h := ϖ.complete_teich)
theorem sep_teichR (x : OA l O) (h : ∀ n, ϖ.teichR O ^ n ∣ x) : x = 0 :=
  have := ϖ.complete_teichR O
  GlobalTheory.Per.AinfComplete.eq_zero_of_haus _ x fun n => Ideal.mem_span_singleton.2 (h n)
theorem exists_evO : ∃ f : O⟦X⟧ →ₐ[O] OA l O, f X = ϖ.teichR O :=
  have := ϖ.complete_teichR O
  GlobalTheory.Cyc.IoMap.algHom_exists _ (GlobalTheory.Per.AinfComplete.summ_of_precomplete _) (ϖ.sep_teichR O)
def evO : O⟦X⟧ →ₐ[O] OA l O := (ϖ.exists_evO O).choose
theorem evO_X : ϖ.evO O X = ϖ.teichR O := (ϖ.exists_evO O).choose_spec
def iA : A O K →ₐ[O] OA l O := (ϖ.evO O).comp (equivA O K).symm.toAlgHom
theorem iA_equivA (f : O⟦X⟧) : ϖ.iA O K (equivA _ _ f) = ϖ.evO O f :=
  congrArg (ϖ.evO O) ((equivA O K).symm_apply_apply f)
theorem iA_u : ϖ.iA O K (uIn _) = ϖ.teichR O := by
  rw [← evO_X, ← ϖ.iA_equivA O K]
  exact congrArg _ (Subtype.ext (PowerSeries.map_X _).symm)
variable (a) in

theorem iA_E : ϖ.iA O K (EIn l e _) = 1 ⊗ₜ ϖ.ev a (eis l a e) := by
  have : EIn l e (A O K) = uIn _ ^ e + (l : A O K) := Subtype.ext (by simp [E])
  rw [this, map_add, map_pow, iA_u, map_natCast, eis, map_add, map_pow, ev_X, map_natCast, tmul_add, teichR,
    Algebra.TensorProduct.tmul_pow, one_pow]
  exact congrArg _ (map_natCast (Algebra.TensorProduct.includeRight : Ainf l →ₐ[ℤ_[l]] OA l O) l).symm
variable {O}
def iTot : (ZMod a → A O K) →ₐ[O] OA l O := glue (constA t) (ϖ.iA O K)
variable [NeZero e]
variable (O)
omit [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] in

theorem isUnit_inclO_teichR : IsUnit (inclO l O (ϖ.teichR O)) :=
  ϖ.isUnit_inclW_teich.map (Algebra.TensorProduct.includeRight : WCb l →ₐ[ℤ_[l]] OW l O)
theorem isUnit_inclO_iA_E : IsUnit (inclO l O (ϖ.iA O K (EIn l e _))) := by
  rw [ϖ.iA_E 1 O K]
  exact (ϖ.isUnit_inclW_ev_eis 1).map (Algebra.TensorProduct.includeRight : WCb l →ₐ[ℤ_[l]] OW l O)
variable [NormedAlgebra ℚ_[l] K]
def iE : invE l e (A O K) →ₐ[O] OW l O where
  toRingHom := IsLocalization.Away.lift (EIn l e (A O K)) (g := ((inclO l O).comp (ϖ.iA O K)).toRingHom)
    (ϖ.isUnit_inclO_iA_E O K)
  commutes' o := (IsLocalization.Away.lift_eq (S := invE l e (A O K)) (EIn l e (A O K)) (ϖ.isUnit_inclO_iA_E O K)
    (algebraMap _ _ o)).trans (((inclO l O).comp (ϖ.iA O K)).commutes o)
theorem iE_of_mem {f : K⟦X⟧} (h : f ∈ A O K) (h' : f ∈ invE l e (A O K)) :
    ϖ.iE O K ⟨f, h'⟩ = inclO l O (ϖ.iA O K ⟨f, h⟩) :=
  IsLocalization.Away.lift_eq (S := invE l e (A O K)) (EIn l e (A O K)) (ϖ.isUnit_inclO_iA_E O K) ⟨f, h⟩
variable {O}
theorem iTot_injective : Function.Injective (ϖ.iTot t K) := by
  have hy : ∀ x : OA l O, ϖ.teichR O * x = 0 → x = 0 := fun x hx => inclO_injective (by
    rw [map_zero, ← (ϖ.isUnit_inclO_teichR O).mul_right_eq_zero, ← map_mul, hx, map_zero])
  have hn : ¬ IsUnit ϖ.flat := fun h => ϖ.not_isUnit_teich (h.map (WittVector.teichmuller l))
  let Q := OCb l ⧸ Ideal.span {ϖ.flat}
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.2 (by rwa [Ne, Ideal.span_singleton_eq_top])
  have : CharP Q l := (CharP.charP_iff_prime_eq_zero hl.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk _), CharP.cast_eq_zero, map_zero])
  let _ : Algebra ℤ_[l] (WittVector l Q) := (zlW l Q).toAlgebra
  let r : Ainf l →ₐ[ℤ_[l]] WittVector l Q :=
    { toRingHom := WittVector.map (Ideal.Quotient.mk _), commutes' := map_zlW l _ }
  have hr : Function.Injective (r.comp (wA l a)) := fun x y h => WittVector.ext fun n =>
    ((Ideal.Quotient.mk (Ideal.span {ϖ.flat})).comp (Fq.val l a)).injective
      (congrArg (WittVector.coeff · n) h)
  let R : OA l O →ₐ[O] O ⊗[ℤ_[l]] WittVector l Q := Algebra.TensorProduct.map (AlgHom.id _ _) r
  have hR : R (ϖ.teichR O) = 0 := by
    change (1 : O) ⊗ₜ[ℤ_[l]] WittVector.map (Ideal.Quotient.mk _) (WittVector.teichmuller l ϖ.flat) = 0
    rw [WittVector.map_teichmuller, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
      WittVector.teichmuller_zero, tmul_zero]
  have hc : ∀ c, R (constA t c) = 0 → c = 0 := fun c h => by
    obtain ⟨y, rfl⟩ := (splitHom_bijective t).2 c
    have h1 : (r.comp (wA l a)).toLinearMap.lTensor O y = R (constA t (splitHom t y)) := by
      rw [constA_splitHom]
      clear h
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul o w => rfl
      | add y y' h h' => simp only [map_add, h, h']
    rw [Module.Flat.lTensor_preserves_injective_linearMap (M := O) _ hr (h1.trans (h.trans (map_zero _).symm)),
      map_zero]
  have key : ∀ (τ : ZMod a) (n : ℕ) (f : O⟦X⟧), idem (constA t) τ * ϖ.evO O f = 0 → coeff n f = 0 := by
    intro τ n
    have h0 : ∀ f : O⟦X⟧, idem (constA t) τ * ϖ.evO O f = 0 → constantCoeff f = 0 := fun f hf => by
      have h2 : ϖ.evO O (C (constantCoeff f)) = algebraMap O _ (constantCoeff f) := (ϖ.evO O).commutes _
      rw [f.eq_X_mul_shift_add_const, map_add, map_mul, evO_X, mul_add, h2, mul_comm _ (algebraMap _ _ _),
        ← Algebra.smul_def, idem, ← map_smul] at hf
      have h1 := congrArg R hf
      rw [map_add, map_mul, map_mul, hR, zero_mul, mul_zero, zero_add, map_zero] at h1
      simpa using congrFun (hc _ h1) τ
    induction n with
    | zero => exact fun f hf => by simpa using h0 f hf
    | succ n ih =>
      intro f hf
      have h1 := h0 f hf
      rw [f.eq_X_mul_shift_add_const, h1, map_zero, add_zero, map_mul, evO_X, mul_left_comm] at hf
      simpa using ih _ (hy _ hf)
  refine (injective_iff_map_eq_zero _).2 fun f hf => funext fun τ => ?_
  obtain ⟨g, hg⟩ := (equivA O K).surjective (f τ)
  have h1 := idem_mul_glue (constA t) (ϖ.iA O K) f τ
  rw [show glue (constA t) (ϖ.iA O K) f = 0 from hf, mul_zero, ← hg, iA_equivA] at h1
  rw [← hg, show g = 0 from PowerSeries.ext fun n => key τ n g h1.symm, map_zero]
  rfl
def iW : (ZMod a → invE l e (A O K)) →ₐ[O] OW l O := glue (constW t) (ϖ.iE O K)
theorem iW_of_mem (f : ZMod a → A O K) :
    ϖ.iW t K (fun τ => ⟨f τ, le_away _ _ (f τ).2⟩) = inclO l O (ϖ.iTot t K f) :=
  (map_glue (inclO l O).toRingHom 0 (fun τ => by rw [add_zero]; rfl) fun τ => by
    rw [sub_zero]; exact (ϖ.iE_of_mem O K _ _).symm).symm
theorem iW_injective : Function.Injective (ϖ.iW t K) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  choose n hn using fun τ => (f τ).2
  let m := Finset.univ.sup n
  have h1 : ∀ τ, E K l e ^ m * (f τ : K⟦X⟧) ∈ A O K := fun τ => by
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (Finset.le_sup (f := n) (Finset.mem_univ τ))
    rw [show m = c + n τ from hc, pow_add, mul_assoc]
    exact mul_mem (pow_mem (E_mem l e _) c) (hn τ)
  have h2 := ϖ.iW_of_mem t K fun τ => ⟨_, h1 τ⟩
  have h3 : (fun τ => (⟨E K l e ^ m * (f τ : K⟦X⟧), le_away _ _ (h1 τ)⟩ : invE l e (A O K))) =
      (fun _ => EIn l e _) ^ m * f := rfl
  rw [h3, map_mul, hf, mul_zero, ← map_zero (inclO l O), ← map_zero (ϖ.iTot t K)] at h2
  have h4 := ϖ.iTot_injective t K (inclO_injective h2)
  refine funext fun τ => Subtype.ext (((isUnit_E l e).pow m).mul_right_eq_zero.1 ?_)
  exact (congrArg Subtype.val (congrFun h4 τ)).symm
end PiSys
end Coeff
section FinExt
variable (a : ℕ) [NeZero a]
class HasUnr (a : ℕ) (LL : FinExt l) : Prop where
  le : Kunr l a ≤ LL.1
instance : HasUnr a (unrExt l a) := ⟨le_rfl⟩
instance {e : ℕ} (ϖ : PiSys l e) : HasUnr a (ϖ.field a) := ⟨ϖ.Kunr_le_field a⟩
theorem intToOC_injective (LL : FinExt l) : Function.Injective (intToOC LL) := fun _ _ h =>
  Subtype.ext (Subtype.ext ((algebraMap (Om l) ℂ_[l]).injective (congrArg Subtype.val h)))
theorem intToOC_algebraMap (LL : FinExt l) (z : ℤ_[l]) :
    intToOC LL (algebraMap ℤ_[l] ↥(OL LL) z) = Per.θ l (algebraMap ℤ_[l] (Ainf l) z) :=
  Subtype.ext ((GlobalTheory.UnramIdem.ringHom_eq ((intToOC LL).comp (algebraMap ℤ_[l] ↥(OL LL))) z).trans
    (GlobalTheory.UnramIdem.ringHom_eq ((Per.θ l).comp (algebraMap ℤ_[l] (Ainf l))) z).symm)
variable (LL : FinExt l) [HasUnr a LL]
theorem exists_intToOC_eq (w : Wq l a) : ∃ y, intToOC LL y = Per.θ l (wA l a w) := by
  obtain ⟨z, ω, hω, hz, h⟩ := exists_gen l a
  have h1 := one_lt_pow_l l a
  have h2 : ω ∈ LL.1 := HasUnr.le (a := a) (IntermediateField.subset_adjoin _ _ (show ω ^ l ^ a = ω by
    rw [← Nat.sub_add_cancel h1.le, pow_succ, hω.pow_eq_one, one_mul]))
  have h3 : (⟨ω, h2⟩ : ↥LL.1) ∈ OL LL := IsIntegral.of_pow (n := l ^ a - 1) (by omega) (by
    rw [show (⟨ω, h2⟩ : ↥LL.1) ^ (l ^ a - 1) = 1 from Subtype.ext hω.pow_eq_one]; exact isIntegral_one)
  have h4 : intToOC LL ⟨_, h3⟩ = Per.θ l (wA l a (WittVector.teichmuller l z)) := by
    rw [wA_teich, WittVector.fontaineTheta_teichmuller]
    exact Subtype.ext (GlobalTheory.MemLoc.IsTiltOf.untilt_eq hz).symm
  have hw : w ∈ Submodule.span ℤ_[l] (Set.range (WittVector.teichmuller l : Fq l a → Wq l a)) :=
    span_teich l a ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    rcases eq_or_ne x 0 with rfl | h0
    · exact ⟨0, by rw [WittVector.teichmuller_zero, map_zero, map_zero, map_zero]⟩
    · obtain ⟨k, rfl⟩ := h x h0
      exact ⟨⟨_, h3⟩ ^ k, by rw [map_pow, h4, map_pow, map_pow, map_pow]⟩
  | zero => exact ⟨0, by rw [map_zero, map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    exact ⟨x' + y', by rw [map_add, map_add, map_add, hx, hy]⟩
  | smul c x _ hx =>
    obtain ⟨x', hx⟩ := hx
    exact ⟨algebraMap _ _ c * x', by
      rw [map_mul, hx, intToOC_algebraMap, Algebra.smul_def, map_mul, map_mul, AlgHom.commutes]⟩
def thetaW : Wq l a →ₐ[ℤ_[l]] ↥(OL LL) where
  toRingHom := liftInj ((Per.θ l).comp (wA l a).toRingHom) (intToOC LL) (intToOC_injective LL)
    (exists_intToOC_eq a LL)
  commutes' z := intToOC_injective LL ((liftInj_spec _ _ _ _ _).trans
    ((congrArg (Per.θ l) ((wA l a).commutes z)).trans (intToOC_algebraMap LL z).symm))
instance free_OL : Module.Free ℤ_[l] ↥(OL LL) := GlobalTheory.Decompl.free_OL LL
instance finite_OL : Module.Finite ℤ_[l] ↥(OL LL) := GlobalTheory.Decompl.finite_OL LL
example {e : ℕ} [NeZero e] (ϖ : PiSys l e) : Function.Injective (ϖ.iW (thetaW a LL) ↥LL.1) :=
  ϖ.iW_injective _ _
end FinExt
end GlobalTheory.BKReal


