-- Prove2me | Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
-- name    : Formalism_LocalToGlobal_Columns_PolyFn
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:49:38.155315+00:00
-- url     : https://prove2.me/theorems/b993e0f6-3a35-5d42-a549-bf1c88c432e3
-- title:
--   Poly Fn
-- statement:
--   Definitions and structural lemmas for Poly Fn, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFn.lean

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_7f.hex_17.Thm_Formalism_GradedWeylDivisibility_LFocks_C_mul_left
import Theorems.hex_3f.hex_75.Thm_Formalism_GradedWeylDivisibility_LFocks_C_mul_right
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial
open Formalism.L2.DIV (VV)
open scoped ComplexOrder
section Defs
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
def mapS {σ : Type} (s : K →+* ℂ) : MvPolynomial σ K →ₛₗ[s] MvPolynomial σ ℂ where
  toFun P := MvPolynomial.map s P
  map_add' P Q := map_add _ P Q
  map_smul' c P := by
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
def evFr (G : ι → Matrix (Fin n) (Fin n) ℂ) (sh : ι → ℤ) (s : K →+* ℂ) :
    MvPolynomial (ι × Fin n × Fin n) K →ₛₗ[s] (Frames G → ℂ) :=
  (fnOf G sh 1).comp (mapS s)
def deFr {G : ι → Matrix (Fin n) (Fin n) ℂ} (y : Frames G) (τ : ι) : ℂ := (y.1 τ).det
def stdFr : Frames (fun _ : ι => (1 : Matrix (Fin n) (Fin n) ℂ)) := ⟨fun _ => 1, fun _ => by simp⟩
def mulU {G : ι → Matrix (Fin n) (Fin n) ℂ} (o : Frames G) (u : ι → Matrix (Fin n) (Fin n) ℂ)
    (hu : ∀ τ, (u τ)ᴴ * u τ = 1) : Frames G :=
  ⟨fun τ => o.1 τ * u τ, fun τ => by
    rw [det_mul]; exact (o.2 τ).mul (Matrix.isUnit_det_of_left_inverse (hu τ))⟩
theorem isUnit_det_fr {G : ι → Matrix (Fin n) (Fin n) ℂ} (y : Frames G) (τ : ι) : IsUnit (y.1 τ).det := y.2 τ
end Defs
section Dense
variable {ι : Type} [Fintype ι] {n : ℕ}
def detAll (ι : Type) [Fintype ι] (n : ℕ) : MvPolynomial (ι × Fin n × Fin n) ℂ :=
  ∏ τ, (Matrix.of fun a b => (X (τ, a, b) : MvPolynomial (ι × Fin n × Fin n) ℂ)).det
theorem eval_detAll (y : ι → Matrix (Fin n) (Fin n) ℂ) :
    eval (fun x : ι × Fin n × Fin n => y x.1 x.2.1 x.2.2) (detAll ι n) = ∏ τ, (y τ).det := by
  simp only [detAll, map_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp
theorem detAll_ne_zero : detAll ι n ≠ 0 := by
  intro h
  have h1 := eval_detAll (ι := ι) (n := n) (fun _ => 1)
  rw [h, map_zero] at h1
  simp at h1
theorem eq_zero_of_forall_isUnit (P : MvPolynomial (ι × Fin n × Fin n) ℂ)
    (h : ∀ y : ι → Matrix (Fin n) (Fin n) ℂ, (∀ τ, IsUnit (y τ).det) →
      eval (fun x : ι × Fin n × Fin n => y x.1 x.2.1 x.2.2) P = 0) : P = 0 := by
  have h2 : P * detAll ι n = 0 := by
    apply MvPolynomial.funext
    intro x
    obtain ⟨y, hy⟩ : ∃ y : ι → Matrix (Fin n) (Fin n) ℂ,
        (fun z : ι × Fin n × Fin n => y z.1 z.2.1 z.2.2) = x := ⟨fun τ a b => x (τ, a, b), rfl⟩
    subst hy
    rw [map_mul, map_zero, eval_detAll]
    by_cases hy : ∀ τ, IsUnit (y τ).det
    · rw [h y hy, zero_mul]
    · push_neg at hy
      obtain ⟨τ, hτ⟩ := hy
      rw [Finset.prod_eq_zero (Finset.mem_univ τ) (by simpa [isUnit_iff_ne_zero] using hτ), mul_zero]
  exact (mul_eq_zero.mp h2).resolve_right detAll_ne_zero
end Dense
section Inj
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
theorem fnOf_injective (G : ι → Matrix (Fin n) (Fin n) ℂ) (sh : ι → ℤ) (M : ι → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ τ, IsUnit (M τ).det) (o : Frames G) : Function.Injective (fnOf G sh M) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro P hP
  apply eq_zero_of_forall_isUnit
  intro z hz
  have hy : ∀ τ, IsUnit ((M τ)⁻¹ * z τ).det := fun τ => by
    rw [det_mul]; exact (isUnit_nonsing_inv_det _ (hM τ)).mul (hz τ)
  have h1 := congrFun hP ⟨fun τ => (M τ)⁻¹ * z τ, hy⟩
  have hMz : ∀ τ, M τ * ((M τ)⁻¹ * z τ) = z τ := fun τ => by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ (hM τ), Matrix.one_mul]
  simp only [fnOf, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hMz] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exfalso
    rw [Finset.prod_eq_zero_iff] at h2
    obtain ⟨τ, -, hτ⟩ := h2
    exact (zpow_ne_zero _ (hz τ).ne_zero) hτ
  · exact h2
end Inj
section ESide
variable {E K : Type} [Field E] [Field K] {ι : Type} [Fintype ι] {n : ℕ}
def embAt (s : K →+* ℂ) (emb : ι → E →+* K) : ι → E →+* ℂ := fun τ => s.comp (emb τ)
def evV (emb : ι → E →+* K) (J : Matrix (Fin n) (Fin n) E) (lam : ι → DomWeight n) (s : K →+* ℂ) :
    VV K lam →ₛₗ[s] (Frames (gramC J (embAt s emb)) → ℂ) :=
  (evFr (gramC J (embAt s emb)) (shiftOf lam) s).domRestrict (VV K lam)
def stdFrC (emb : ι → E →+* ℂ) : Frames (gramC (1 : Matrix (Fin n) (Fin n) E) emb) :=
  ⟨fun _ => 1, fun τ => by simp⟩
theorem natW_anti (lam : DomWeight n) : Antitone lam.natW := by
  intro i j hij
  simp only [DomWeight.natW]
  exact Int.toNat_le_toNat (by linarith [lam.anti hij])
def extV (K : Type) [Field K] (lam : ι → DomWeight n) : VV K lam :=
  ⟨∏ τ, Formalism.GradedWeylDivisibility.blockEmb K τ (extremal K n (lam τ)),
    Submodule.subset_span ⟨_, fun τ => Formalism.GradedWeylDivisibility.hwMem K n n le_rfl _ (natW_anti (lam τ)), rfl⟩⟩
end ESide
section Metric
variable {ι : Type} [Fintype ι] {n : ℕ}
def nfL (lam : ι → DomWeight n) :
    MvPolynomial (ι × Fin n × Fin n) ℂ →ₗ⋆[ℂ] MvPolynomial (ι × Fin n × Fin n) ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun q p => nfAll lam p q)
    (by intro q q' p; simp only [nfAll, Formalism.REAL.fischerInner_add_right, add_div])
    (by
      intro c q p
      simp only [nfAll, MvPolynomial.smul_eq_C_mul, Formalism.GradedWeylDivisibility.LFocks_C_mul_right, smul_eq_mul, starRingEnd_apply, mul_div_assoc])
    (by intro q p p'; simp only [nfAll, Formalism.REAL.fischerInner_add_left, add_div])
    (by
      intro c q p
      simp only [nfAll, MvPolynomial.smul_eq_C_mul, Formalism.GradedWeylDivisibility.LFocks_C_mul_left, smul_eq_mul, RingHom.id_apply, mul_div_assoc])
def polOf (G : ι → Matrix (Fin n) (Fin n) ℂ) (sh : ι → ℤ) (o : Frames G) :
    (Frames G → ℂ) →ₗ[ℂ] MvPolynomial (ι × Fin n × Fin n) ℂ :=
  (LinearMap.exists_leftInverse_of_injective (fnOf G sh fun τ => (o.1 τ)⁻¹)
    (LinearMap.ker_eq_bot.mpr (fnOf_injective G sh _
      (fun τ => by rw [det_nonsing_inv]; exact (isUnit_det_fr o τ).ringInverse) o))).choose
def ipFr (G : ι → Matrix (Fin n) (Fin n) ℂ) (lam : ι → DomWeight n) (o : Frames G) :
    (Frames G → ℂ) →ₗ⋆[ℂ] (Frames G → ℂ) →ₗ[ℂ] ℂ :=
  ((nfL lam).comp (polOf G (shiftOf lam) o)).compl₂ (polOf G (shiftOf lam) o)
end Metric
end Formalism.L2.Col


