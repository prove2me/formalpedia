-- Prove2me | Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T10:27:35.837839+00:00
-- url     : https://prove2.me/theorems/49ee798f-07dd-49eb-b144-a9d64a589e8b
-- title:
--   Hasse Kp Algebra Map Kl
-- statement:
--   Definitions and structural lemmas for Hasse Kp Algebra Map Kl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
namespace Tay
open MvPowerSeries Finset.HasAntidiagonal
variable {σ : Type*} {A : Type*} [CommRing A]
def IsTay (τ : A →+* MvPowerSeries σ A) : Prop := ∀ x, constantCoeff (τ x) = x
def co (τ : A →+* MvPowerSeries σ A) (β : σ →₀ ℕ) : A →+ A :=
  (coeff β : MvPowerSeries σ A →ₗ[A] A).toAddMonoidHom.comp τ.toAddMonoidHom
theorem co_apply (τ : A →+* MvPowerSeries σ A) (β : σ →₀ ℕ) (x : A) : co τ β x = coeff β (τ x) := rfl
theorem co_zero {τ : A →+* MvPowerSeries σ A} (h : IsTay τ) (x : A) : co τ 0 x = x := by
  rw [co_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact h x
theorem co_mul [DecidableEq σ] (τ : A →+* MvPowerSeries σ A) (β : σ →₀ ℕ) (x y : A) :
    co τ β (x * y) = ∑ q ∈ antidiagonal β, co τ q.1 x * co τ q.2 y := by
  simp only [co_apply, map_mul, MvPowerSeries.coeff_mul]
def cw (d : A →+ A) : MvPowerSeries σ A →+ MvPowerSeries σ A where
  toFun f := fun n => d (coeff n f)
  map_zero' := by ext n; exact map_zero d
  map_add' f g := by ext n; exact map_add d _ _
theorem coeff_cw (d : A →+ A) (f : MvPowerSeries σ A) (n : σ →₀ ℕ) : coeff n (cw d f) = d (coeff n f) := rfl
theorem cw_mul (d : A →+ A) (hd : ∀ x y, d (x * y) = x * d y + y * d x) (f g : MvPowerSeries σ A) :
    cw d (f * g) = f * cw d g + g * cw d f := by
  classical
  ext n
  rw [mul_comm g (cw d f)]
  simp only [coeff_cw, MvPowerSeries.coeff_mul, map_add, map_sum, hd, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring
def dv (τ : A →+* MvPowerSeries σ A) (p : σ) : A →+ A := co τ (Finsupp.single p 1)
theorem dv_eq (τ : A →+* MvPowerSeries σ A) (p : σ) (x : A) : dv τ p x = constantCoeff (pderiv A p (τ x)) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv]
  simp [dv, co_apply]
theorem dv_mul {τ : A →+* MvPowerSeries σ A} (h : IsTay τ) (p : σ) (x y : A) :
    dv τ p (x * y) = x * dv τ p y + y * dv τ p x := by
  simp only [dv_eq, map_mul, Derivation.leibniz, map_add, smul_eq_mul, h x, h y]
def IterAt (τ : A →+* MvPowerSeries σ A) (p : σ) (x : A) : Prop := pderiv A p (τ x) = cw (dv τ p) (τ x)
theorem iterAt_iff (τ : A →+* MvPowerSeries σ A) (p : σ) (x : A) :
    IterAt τ p x ↔ ∀ β : σ →₀ ℕ, (β p + 1) • co τ (β + Finsupp.single p 1) x = dv τ p (co τ β x) := by
  unfold IterAt
  rw [MvPowerSeries.ext_iff]
  refine forall_congr' fun β => ?_
  rw [MvPowerSeries.coeff_pderiv, coeff_cw, co_apply, co_apply, nsmul_eq_mul, Nat.cast_succ]
  constructor <;> intro hh <;> linear_combination hh
theorem IterAt.add {τ : A →+* MvPowerSeries σ A} {p : σ} {x y : A} (hx : IterAt τ p x) (hy : IterAt τ p y) :
    IterAt τ p (x + y) := by
  unfold IterAt at hx hy ⊢
  simp only [map_add, hx, hy]
theorem IterAt.mul {τ : A →+* MvPowerSeries σ A} (h : IsTay τ) {p : σ} {x y : A} (hx : IterAt τ p x)
    (hy : IterAt τ p y) : IterAt τ p (x * y) := by
  unfold IterAt at hx hy ⊢
  rw [map_mul, Derivation.leibniz, hx, hy, smul_eq_mul, smul_eq_mul, cw_mul _ (dv_mul h p)]
theorem IterAt.of_mul {τ : A →+* MvPowerSeries σ A} (h : IsTay τ) {p : σ} {s y : A} (hs : IterAt τ p s)
    (hsy : IterAt τ p (s * y)) (hu : IsUnit s) : IterAt τ p y := by
  unfold IterAt at hs hsy ⊢
  have hu' : IsUnit (τ s) := hu.map τ
  rw [map_mul, Derivation.leibniz, cw_mul _ (dv_mul h p), hs, smul_eq_mul, smul_eq_mul] at hsy
  exact hu'.mul_left_cancel (add_right_cancel hsy)
def IsCst (τ : A →+* MvPowerSeries σ A) (c : A) : Prop := τ c = C c
theorem IsCst.co {τ : A →+* MvPowerSeries σ A} {c : A} (hc : IsCst τ c) {β : σ →₀ ℕ} (hβ : β ≠ 0) :
    Tay.co τ β c = 0 := by
  classical
  rw [co_apply, show τ c = C c from hc, MvPowerSeries.coeff_C, if_neg hβ]
theorem IsCst.co_mul {τ : A →+* MvPowerSeries σ A} {c : A} (hc : IsCst τ c) (β : σ →₀ ℕ) (x : A) :
    Tay.co τ β (c * x) = c * Tay.co τ β x := by
  classical
  rw [co_apply, co_apply, map_mul, show τ c = C c from hc, MvPowerSeries.coeff_C_mul]
theorem IsCst.dv {τ : A →+* MvPowerSeries σ A} {c : A} (hc : IsCst τ c) (p : σ) : Tay.dv τ p c = 0 := hc.co (Finsupp.single_ne_zero.mpr one_ne_zero)
theorem IsCst.iterAt {τ : A →+* MvPowerSeries σ A} {c : A} (hc : IsCst τ c) (p : σ) : IterAt τ p c := by
  classical
  unfold IterAt
  rw [show τ c = C c from hc]
  ext n
  rw [MvPowerSeries.coeff_pderiv, coeff_cw, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C,
    if_neg (fun h0 => by have := DFunLike.congr_fun h0 p; simp at this), zero_mul]
  split_ifs
  · exact (hc.dv p).symm
  · exact (map_zero _).symm
section Loc
variable (M : Submonoid A) (B : Type*) [CommRing B] [Algebra A B] [IsLocalization M B]
theorem loc_isUnit {τ : A →+* MvPowerSeries σ A} (h : IsTay τ) (y : M) :
    IsUnit (((MvPowerSeries.map (algebraMap A B)).comp τ) y) := by
  rw [RingHom.comp_apply, MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_map, h y]
  exact IsLocalization.map_units B y
def loc (τ : A →+* MvPowerSeries σ A) (h : IsTay τ) : B →+* MvPowerSeries σ B :=
  IsLocalization.lift (M := M) (g := (MvPowerSeries.map (algebraMap A B)).comp τ) (loc_isUnit M B h)
theorem loc_algebraMap (τ : A →+* MvPowerSeries σ A) (h : IsTay τ) (a : A) :
    loc M B τ h (algebraMap A B a) = MvPowerSeries.map (algebraMap A B) (τ a) := by
  exact IsLocalization.lift_eq (loc_isUnit M B h) a
theorem loc_isTay (τ : A →+* MvPowerSeries σ A) (h : IsTay τ) : IsTay (loc M B τ h) := by
  intro b
  have key : (MvPowerSeries.constantCoeff : MvPowerSeries σ B →+* B).comp (loc M B τ h) = RingHom.id B := by
    apply IsLocalization.ringHom_ext M
    ext a
    simp only [RingHom.comp_apply, loc_algebraMap, MvPowerSeries.constantCoeff_map, RingHom.id_apply, h a]
  exact RingHom.congr_fun key b
theorem loc_co (τ : A →+* MvPowerSeries σ A) (h : IsTay τ) (β : σ →₀ ℕ) (a : A) :
    co (loc M B τ h) β (algebraMap A B a) = algebraMap A B (co τ β a) := by
  rw [co_apply, co_apply, loc_algebraMap, MvPowerSeries.coeff_map]
theorem loc_dv (τ : A →+* MvPowerSeries σ A) (h : IsTay τ) (p : σ) (a : A) :
    dv (loc M B τ h) p (algebraMap A B a) = algebraMap A B (dv τ p a) := loc_co M B τ h (Finsupp.single p 1) a
theorem loc_isCst (τ : A →+* MvPowerSeries σ A) (h : IsTay τ) {c : A} (hc : IsCst τ c) :
    IsCst (loc M B τ h) (algebraMap A B c) := by
  show loc M B τ h (algebraMap A B c) = C (algebraMap A B c)
  rw [loc_algebraMap, show τ c = C c from hc, MvPowerSeries.map_C]
theorem loc_iterAt_algebraMap (τ : A →+* MvPowerSeries σ A) (h : IsTay τ) {p : σ} {a : A} (ha : IterAt τ p a) :
    IterAt (loc M B τ h) p (algebraMap A B a) := by
  rw [iterAt_iff] at ha ⊢
  intro β
  rw [loc_co, loc_co, loc_dv, ← ha β, map_nsmul]
theorem loc_iterAt (τ : A →+* MvPowerSeries σ A) (h : IsTay τ) {p : σ} (ha : ∀ a, IterAt τ p a) (b : B) :
    IterAt (loc M B τ h) p b := by
  obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj M b
  dsimp only at hxy
  have hy := loc_iterAt_algebraMap M B τ h (ha (y : A))
  have hx := loc_iterAt_algebraMap M B τ h (ha x)
  refine IterAt.of_mul (loc_isTay M B τ h) hy ?_ (IsLocalization.map_units B y)
  rw [mul_comm, hxy]
  exact hx
end Loc
section Lin
variable (R : Type*) [CommRing R] [Algebra R A]
def hs (τ : A →+* MvPowerSeries σ A) (hR : ∀ r : R, IsCst τ (algebraMap R A r)) (β : σ →₀ ℕ) : A →ₗ[R] A where
  toFun := co τ β
  map_add' := map_add _
  map_smul' r x := by rw [Algebra.smul_def, (hR r).co_mul, RingHom.id_apply, Algebra.smul_def]
def der (τ : A →+* MvPowerSeries σ A) (h : IsTay τ) (hR : ∀ r : R, IsCst τ (algebraMap R A r)) (p : σ) :
    Derivation R A A :=
  Derivation.mk' (hs R τ hR (Finsupp.single p 1)) fun x y => by
    simp only [smul_eq_mul]
    exact dv_mul h p x y
end Lin
section Poly
variable (σ) (R : Type*) [CommRing R]
def pol : MvPolynomial σ R →+* MvPowerSeries σ (MvPolynomial σ R) :=
  MvPolynomial.eval₂Hom ((C : MvPolynomial σ R →+* MvPowerSeries σ (MvPolynomial σ R)).comp MvPolynomial.C)
    (fun p => C (MvPolynomial.X p) + X p)
theorem pol_C (r : R) : pol σ R (MvPolynomial.C r) = C (MvPolynomial.C r) := by
  exact MvPolynomial.eval₂Hom_C _ _ r
theorem pol_X (p : σ) : pol σ R (MvPolynomial.X p) = C (MvPolynomial.X p) + X p := by
  exact MvPolynomial.eval₂_X _ _ p
theorem pol_isTay : IsTay (pol σ R) := by
  intro x
  have key : (MvPowerSeries.constantCoeff : MvPowerSeries σ (MvPolynomial σ R) →+* _).comp (pol σ R) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [pol_C]
    · intro p; simp [pol_X]
  exact RingHom.congr_fun key x
theorem pol_isCst (r : R) : IsCst (pol σ R) (algebraMap R (MvPolynomial σ R) r) := by
  unfold IsCst
  rw [MvPolynomial.algebraMap_eq]
  exact pol_C σ R r
theorem pol_iterAt (p : σ) (x : MvPolynomial σ R) : IterAt (pol σ R) p x := by
  classical
  have h1 : dv (pol σ R) p 1 = 0 := by
    rw [dv, co_apply, map_one, MvPowerSeries.coeff_one, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]
  have key : ∀ (n : σ) (γ : σ →₀ ℕ), co (pol σ R) γ (MvPolynomial.X n) =
      (if γ = 0 then MvPolynomial.X n else 0) + (if γ = Finsupp.single n 1 then 1 else 0) := by
    intro n γ
    rw [co_apply, pol_X, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
  have hX : ∀ n, IterAt (pol σ R) p (MvPolynomial.X n) := by
    intro n
    rw [iterAt_iff]
    intro β
    by_cases hb : β = 0
    · subst hb
      simp only [co_zero (pol_isTay σ R), zero_add, Finsupp.coe_zero, Pi.zero_apply, one_smul] <;> rfl
    · have hne0 : β + Finsupp.single p 1 ≠ 0 := fun h => by
        have := DFunLike.congr_fun h p; simp at this
      have hne : β + Finsupp.single p 1 ≠ Finsupp.single n 1 := by
        intro h
        by_cases hpn : p = n
        · subst hpn; exact hb (add_right_cancel (h.trans (zero_add _).symm))
        · have := DFunLike.congr_fun h p
          simp [Finsupp.single_apply, hpn, Ne.symm hpn] at this
      rw [key, key, if_neg hne0, if_neg hne, if_neg hb, add_zero, smul_zero, zero_add]
      split_ifs
      · exact h1.symm
      · exact (map_zero _).symm
  refine MvPolynomial.induction_on x (fun a => ?_) (fun f g hf hg => ?_) (fun f n hf => ?_)
  · exact IsCst.iterAt (τ := pol σ R) (pol_C σ R a) p
  · exact hf.add hg
  · exact hf.mul (pol_isTay σ R) (hX n)
end Poly
section Tens
open TensorProduct
variable (R : Type*) {K : Type*} (V : Type*) [CommRing R] [CommRing K] [CommRing V] [Algebra R K] [Algebra R V]
def alg (τ : K →+* MvPowerSeries σ K) (hR : ∀ r : R, IsCst τ (algebraMap R K r)) : K →ₐ[R] MvPowerSeries σ K :=
  { τ with commutes' := fun r => by rw [MvPowerSeries.algebraMap_apply]; exact hR r }
def tens (τ : K →+* MvPowerSeries σ K) (hR : ∀ r : R, IsCst τ (algebraMap R K r)) :
    K ⊗[R] V →ₐ[R] MvPowerSeries σ (K ⊗[R] V) :=
  Algebra.TensorProduct.lift
    ((MvPowerSeries.mapAlgHom (Algebra.TensorProduct.includeLeft : K →ₐ[R] K ⊗[R] V)).comp (alg R τ hR))
    (((Algebra.ofId (K ⊗[R] V) (MvPowerSeries σ (K ⊗[R] V))).restrictScalars R).comp
      (Algebra.TensorProduct.includeRight : V →ₐ[R] K ⊗[R] V))
    (fun _ _ => Commute.all _ _)
theorem tens_tmul (τ : K →+* MvPowerSeries σ K) (hR : ∀ r : R, IsCst τ (algebraMap R K r)) (k : K) (v : V) :
    tens R V τ hR (k ⊗ₜ v) =
      MvPowerSeries.map (Algebra.TensorProduct.includeLeft : K →ₐ[R] K ⊗[R] V).toRingHom (τ k) * C (1 ⊗ₜ v) := by
  first
    | (rw [tens, Algebra.TensorProduct.lift_tmul]; rfl)
    | simp [tens, alg, MvPowerSeries.algebraMap_apply]
theorem tens_co_tmul (τ : K →+* MvPowerSeries σ K) (hR : ∀ r : R, IsCst τ (algebraMap R K r)) (β : σ →₀ ℕ)
    (k : K) (v : V) : co (tens R V τ hR).toRingHom β (k ⊗ₜ v) = co τ β k ⊗ₜ v := by
  show MvPowerSeries.coeff β (tens R V τ hR (k ⊗ₜ v)) = _
  rw [tens_tmul, MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_map]
  simp [co_apply, Algebra.TensorProduct.tmul_mul_tmul]
theorem tens_isTay (τ : K →+* MvPowerSeries σ K) (h : IsTay τ) (hR : ∀ r : R, IsCst τ (algebraMap R K r)) :
    IsTay (tens R V τ hR).toRingHom := by
  intro x
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← co_apply]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul k v => rw [tens_co_tmul, co_zero h]
  | add x y hx hy => rw [map_add, hx, hy]
theorem tens_isCst_right (τ : K →+* MvPowerSeries σ K) (hR : ∀ r : R, IsCst τ (algebraMap R K r)) (v : V) :
    IsCst (tens R V τ hR).toRingHom ((1 : K) ⊗ₜ[R] v) := by
  show tens R V τ hR ((1 : K) ⊗ₜ v) = C ((1 : K) ⊗ₜ v)
  rw [tens_tmul, map_one, map_one, one_mul]
theorem tens_isCst_left (τ : K →+* MvPowerSeries σ K) (hR : ∀ r : R, IsCst τ (algebraMap R K r)) {c : K}
    (hc : IsCst τ c) : IsCst (tens R V τ hR).toRingHom (c ⊗ₜ[R] (1 : V)) := by
  show tens R V τ hR (c ⊗ₜ (1 : V)) = C (c ⊗ₜ (1 : V))
  rw [tens_tmul, show τ c = C c from hc, MvPowerSeries.map_C, ← Algebra.TensorProduct.one_def, map_one, mul_one] <;> rfl
theorem tens_isCst_algebraMap (τ : K →+* MvPowerSeries σ K) (hR : ∀ r : R, IsCst τ (algebraMap R K r)) (r : R) :
    IsCst (tens R V τ hR).toRingHom (algebraMap R (K ⊗[R] V) r) := by
  rw [Algebra.TensorProduct.algebraMap_apply]
  exact tens_isCst_left R V τ hR (hR r)
theorem tens_iterAt (τ : K →+* MvPowerSeries σ K) (h : IsTay τ) (hR : ∀ r : R, IsCst τ (algebraMap R K r)) {p : σ}
    (hi : ∀ k, IterAt τ p k) (x : K ⊗[R] V) : IterAt (tens R V τ hR).toRingHom p x := by
  induction x using TensorProduct.induction_on with
  | zero => unfold IterAt; simp only [map_zero]
  | tmul k v =>
    rw [iterAt_iff]
    intro β
    have hk := (iterAt_iff τ p k).mp (hi k) β
    have e : ∀ a : K, a ⊗ₜ[R] v = (TensorProduct.mk R K V).flip v a := fun _ => rfl
    rw [tens_co_tmul, tens_co_tmul, dv, tens_co_tmul, e, e, ← map_nsmul, hk] <;> rfl
  | add x y hx hy => exact hx.add hy
end Tens
section Iter
variable {τ : A →+* MvPowerSeries σ A}
theorem dv_co (hi : ∀ p x, IterAt τ p x) (p : σ) (β : σ →₀ ℕ) (x : A) :
    dv τ p (co τ β x) = (β p + 1) • co τ (β + Finsupp.single p 1) x := ((iterAt_iff τ p x).mp (hi p x) β).symm
theorem dv_comm (hi : ∀ p x, IterAt τ p x) (p q : σ) (x : A) : dv τ p (dv τ q x) = dv τ q (dv τ p x) := by
  have hsym : (Finsupp.single q 1) p = (Finsupp.single p 1) q := by
    by_cases h : p = q
    · subst h; rfl
    · simp [Finsupp.single_apply, h, Ne.symm h]
  change dv τ p (co τ (Finsupp.single q 1) x) = dv τ q (co τ (Finsupp.single p 1) x)
  rw [dv_co hi p (Finsupp.single q 1) x, dv_co hi q (Finsupp.single p 1) x, add_comm (Finsupp.single q 1), hsym]
variable (R : Type*) [CommRing R] [Algebra R A]
theorem hs_commute (hi : ∀ p x, IterAt τ p x) (hR : ∀ r : R, IsCst τ (algebraMap R A r)) (p q : σ) :
    Commute (hs R τ hR (Finsupp.single p 1)) (hs R τ hR (Finsupp.single q 1)) := LinearMap.ext fun x => dv_comm hi p q x
theorem itD_pairwise (hi : ∀ p x, IterAt τ p x) (hR : ∀ r : R, IsCst τ (algebraMap R A r)) (s : Finset σ)
    (β : σ →₀ ℕ) : (s : Set σ).Pairwise (Function.onFun Commute fun p => hs R τ hR (Finsupp.single p 1) ^ β p) := fun p _ q _ _ => (hs_commute R hi hR p q).pow_pow _ _
def itD (hi : ∀ p x, IterAt τ p x) (hR : ∀ r : R, IsCst τ (algebraMap R A r)) (s : Finset σ) (β : σ →₀ ℕ) :
    Module.End R A :=
  s.noncommProd (fun p => hs R τ hR (Finsupp.single p 1) ^ β p) (itD_pairwise R hi hR s β)
end Iter
end Tay
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Finset.HasAntidiagonal
section
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
def tayPol : Pol X la N →+* MvPowerSeries (Idx D j N) (Pol X la N) := Tay.pol (Idx D j N) (X.Ol la)
theorem tayPol_isTay : Tay.IsTay (tayPol X la N) := Tay.pol_isTay (Idx D j N) (X.Ol la)
theorem tayPol_iterAt (p : Idx D j N) (x : Pol X la N) : Tay.IterAt (tayPol X la N) p x := Tay.pol_iterAt (Idx D j N) (X.Ol la) p x
def tayOp : Op X la N →+* MvPowerSeries (Idx D j N) (Op X la N) :=
  Tay.loc (gI X la N).primeCompl (Op X la N) (tayPol X la N) (tayPol_isTay X la N)
theorem tayOp_isTay : Tay.IsTay (tayOp X la N) := Tay.loc_isTay (gI X la N).primeCompl (Op X la N) (tayPol X la N) (tayPol_isTay X la N)
theorem tayOp_iterAt (p : Idx D j N) (x : Op X la N) : Tay.IterAt (tayOp X la N) p x := Tay.loc_iterAt (gI X la N).primeCompl (Op X la N) (tayPol X la N) (tayPol_isTay X la N)
    (tayPol_iterAt X la N p) x
theorem tayOp_isCst (a : X.Ol la) : Tay.IsCst (tayOp X la N) (algebraMap (X.Ol la) (Op X la N) a) := by
  have e : algebraMap (X.Ol la) (Op X la N) a = algebraMap (Pol X la N) (Op X la N) (algebraMap (X.Ol la) (Pol X la N) a) := by
    first | exact IsScalarTower.algebraMap_apply _ _ _ _ | rfl
  rw [e]
  exact Tay.loc_isCst (gI X la N).primeCompl (Op X la N) (tayPol X la N) (tayPol_isTay X la N)
    (Tay.pol_isCst (Idx D j N) (X.Ol la) a)
def tayKp : Kp X la N →+* MvPowerSeries (Idx D j N) (Kp X la N) :=
  Tay.loc (nonZeroDivisors (Op X la N)) (Kp X la N) (tayOp X la N) (tayOp_isTay X la N)
theorem tayKp_isTay : Tay.IsTay (tayKp X la N) := Tay.loc_isTay (nonZeroDivisors (Op X la N)) (Kp X la N) (tayOp X la N) (tayOp_isTay X la N)
theorem tayKp_iterAt (p : Idx D j N) (x : Kp X la N) : Tay.IterAt (tayKp X la N) p x := Tay.loc_iterAt (nonZeroDivisors (Op X la N)) (Kp X la N) (tayOp X la N) (tayOp_isTay X la N)
    (tayOp_iterAt X la N p) x
theorem tayKp_isCst_Ol (a : X.Ol la) : Tay.IsCst (tayKp X la N) (algebraMap (X.Ol la) (Kp X la N) a) := by
  have e : algebraMap (X.Ol la) (Kp X la N) a = algebraMap (Op X la N) (Kp X la N) (algebraMap (X.Ol la) (Op X la N) a) := by
    first | exact IsScalarTower.algebraMap_apply _ _ _ _ | rfl
  rw [e]
  exact Tay.loc_isCst (nonZeroDivisors (Op X la N)) (Kp X la N) (tayOp X la N) (tayOp_isTay X la N)
    (tayOp_isCst X la N a)
theorem tayKp_isCst (c : X.Kl la) : Tay.IsCst (tayKp X la N) (algebraMap (X.Kl la) (Kp X la N) c) := by
  have key : (tayKp X la N).comp (algebraMap (X.Kl la) (Kp X la N)) =
      (MvPowerSeries.C : Kp X la N →+* MvPowerSeries (Idx D j N) (Kp X la N)).comp (algebraMap (X.Kl la) (Kp X la N)) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (X.Ol la))
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply]
    have e : algebraMap (X.Kl la) (Kp X la N) (algebraMap (X.Ol la) (X.Kl la) a) = algebraMap (X.Ol la) (Kp X la N) a := by
      first | exact IsFractionRing.lift_algebraMap _ _ | exact (IsScalarTower.algebraMap_apply _ _ _ _).symm
    rw [e]
    exact tayKp_isCst_Ol X la N a
  exact RingHom.congr_fun key c
def tayRp : Rp X la N →+* MvPowerSeries (Idx D j N) (Rp X la N) :=
  (Tay.tens (X.Kl la) (X.Vl la) (tayKp X la N) (tayKp_isCst X la N)).toRingHom
theorem tayRp_isTay : Tay.IsTay (tayRp X la N) := Tay.tens_isTay (X.Kl la) (X.Vl la) (tayKp X la N) (tayKp_isTay X la N) (tayKp_isCst X la N)
theorem tayRp_iterAt (p : Idx D j N) (x : Rp X la N) : Tay.IterAt (tayRp X la N) p x := Tay.tens_iterAt (X.Kl la) (X.Vl la) (tayKp X la N) (tayKp_isTay X la N) (tayKp_isCst X la N)
    (tayKp_iterAt X la N p) x
theorem tayRp_isCst (c : X.Kl la) : Tay.IsCst (tayRp X la N) (algebraMap (X.Kl la) (Rp X la N) c) := Tay.tens_isCst_algebraMap (X.Kl la) (X.Vl la) (tayKp X la N) (tayKp_isCst X la N) c
theorem tayRp_isCst_bcV (v : X.Vl la) : Tay.IsCst (tayRp X la N) (bcV X la N v) := Tay.tens_isCst_right (X.Kl la) (X.Vl la) (tayKp X la N) (tayKp_isCst X la N) v
end
section
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
abbrev Lc : Type := Localization.Away (sec X la w 0)
def tayLc : Lc X la w →+* MvPowerSeries (Idx D j N) (Lc X la w) :=
  Tay.loc (Submonoid.powers (sec X la w 0)) (Lc X la w) (tayRp X la N) (tayRp_isTay X la N)
theorem tayLc_isTay : Tay.IsTay (tayLc X la w) := Tay.loc_isTay (Submonoid.powers (sec X la w 0)) (Lc X la w) (tayRp X la N) (tayRp_isTay X la N)
theorem tayLc_iterAt (p : Idx D j N) (x : Lc X la w) : Tay.IterAt (tayLc X la w) p x := Tay.loc_iterAt (Submonoid.powers (sec X la w 0)) (Lc X la w) (tayRp X la N) (tayRp_isTay X la N)
    (tayRp_iterAt X la N p) x
theorem tayLc_isCst (c : X.Kl la) : Tay.IsCst (tayLc X la w) (algebraMap (X.Kl la) (Lc X la w) c) := by
  have e : algebraMap (X.Kl la) (Lc X la w) c = algebraMap (Rp X la N) (Lc X la w) (algebraMap (X.Kl la) (Rp X la N) c) := by
    first | exact IsScalarTower.algebraMap_apply _ _ _ _ | rfl
  rw [e]
  exact Tay.loc_isCst (Submonoid.powers (sec X la w 0)) (Lc X la w) (tayRp X la N) (tayRp_isTay X la N)
    (tayRp_isCst X la N c)
theorem tayLc_isCst_bcV (v : X.Vl la) : Tay.IsCst (tayLc X la w) (algebraMap (Rp X la N) (Lc X la w) (bcV X la N v)) := Tay.loc_isCst (Submonoid.powers (sec X la w 0)) (Lc X la w) (tayRp X la N) (tayRp_isTay X la N)
    (tayRp_isCst_bcV X la N v)
end
section
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
def pdOp (p : Idx D j N) : Derivation (X.Ol la) (Op X la N) (Op X la N) :=
  Tay.der (X.Ol la) (tayOp X la N) (tayOp_isTay X la N) (tayOp_isCst X la N) p
def pdKp (p : Idx D j N) : Derivation (X.Kl la) (Kp X la N) (Kp X la N) :=
  Tay.der (X.Kl la) (tayKp X la N) (tayKp_isTay X la N) (tayKp_isCst X la N) p
def pdRp (p : Idx D j N) : Derivation (X.Kl la) (Rp X la N) (Rp X la N) :=
  Tay.der (X.Kl la) (tayRp X la N) (tayRp_isTay X la N) (tayRp_isCst X la N) p
def hasseOp (β : Idx D j N →₀ ℕ) : Op X la N →ₗ[X.Ol la] Op X la N :=
  Tay.hs (X.Ol la) (tayOp X la N) (tayOp_isCst X la N) β
def hasseKp (β : Idx D j N →₀ ℕ) : Kp X la N →ₗ[X.Kl la] Kp X la N :=
  Tay.hs (X.Kl la) (tayKp X la N) (tayKp_isCst X la N) β
def hasseRp (β : Idx D j N →₀ ℕ) : Rp X la N →ₗ[X.Kl la] Rp X la N :=
  Tay.hs (X.Kl la) (tayRp X la N) (tayRp_isCst X la N) β
variable {N}
end
section
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ}
end
section
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
def pdLc (p : Idx D j N) : Derivation (X.Kl la) (Lc X la w) (Lc X la w) :=
  Tay.der (X.Kl la) (tayLc X la w) (tayLc_isTay X la w) (tayLc_isCst X la w) p
def hasse (β : Idx D j N →₀ ℕ) : Lc X la w →ₗ[X.Kl la] Lc X la w :=
  Tay.hs (X.Kl la) (tayLc X la w) (tayLc_isCst X la w) β
theorem pdLc_comm (p q : Idx D j N) (x : Lc X la w) :
    pdLc X la w p (pdLc X la w q x) = pdLc X la w q (pdLc X la w p x) := Tay.dv_comm (tayLc_iterAt X la w) p q x
@[instance_reducible] def Lc.algVl : Algebra (X.Vl la) (Lc X la w) :=
  ((algebraMap (Rp X la N) (Lc X la w)).comp (bcV X la N).toRingHom).toAlgebra
def hasseV (β : Idx D j N →₀ ℕ) :
    letI := Lc.algVl X la w
    Lc X la w →ₗ[X.Vl la] Lc X la w :=
  letI := Lc.algVl X la w
  Tay.hs (X.Vl la) (tayLc X la w) (tayLc_isCst_bcV X la w) β
def iterPd (β : Idx D j N →₀ ℕ) : Module.End (X.Kl la) (Lc X la w) :=
  Tay.itD (X.Kl la) (tayLc_iterAt X la w) (tayLc_isCst X la w) Finset.univ β
end
section
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
end
end Formalism.MainNotions.Gaps.EtaleWeightGaps


