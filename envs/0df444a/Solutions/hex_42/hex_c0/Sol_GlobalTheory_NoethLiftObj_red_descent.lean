-- Prove2me | solution 1 for GlobalTheory.NoethLiftObj.red_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:40:19.771688+00:00
-- url     : https://prove2.me/submissions/1e5d12ad-1e6e-4bdd-97ec-486c9f5d3563

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsToFinitelyGeneratedSubringStatement
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_1d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftOfNoetherianCase
import Theorems.hex_ed.hex_ca.Thm_GlobalTheory_NoethLiftObj_exists_frame
import Theorems.hex_40.hex_5d.Thm_GlobalTheory_NoethLiftObj_cor_of_span
import Theorems.hex_76.hex_79.Thm_GlobalTheory_NoethLiftObj_dual_frame
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b3.hex_84.Thm_GlobalTheory_powerSeriesPrimeX_asIdeal
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply
attribute [local simp] GlobalTheory.GroupRingConst.pt_single
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.powerSeriesPrimeX_asIdeal
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published
  GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NoethLiftObj
open Module
variable {S R S₀ R₀ : Type} [CommRing S] [CommRing R] [CommRing S₀] [CommRing R₀]
  {P P' P₀ P₀' : Type*} [AddCommGroup P] [Module S P] [AddCommGroup P'] [Module R P']
  [AddCommGroup P₀] [Module S₀ P₀] [AddCommGroup P₀'] [Module R₀ P₀']
namespace GlobalTheory.NoethLiftObj
theorem _root_.solution [Module.Projective S P] [Module.Finite R P'] [Module.Projective R P']
    {σ : S →+* R} {π₁ : S →+* S₀} {π : R →+* R₀} {ρ : S₀ →+* R₀} (hρ : Function.Injective ρ)
    (hπ₁ : Function.Surjective π₁) (hsq : ∀ a, ρ (π₁ a) = π (σ a))
    (f : P →ₛₗ[σ] P') (r₁ : P →ₛₗ[π₁] P₀) (r : P' →ₛₗ[π] P₀') (f₀ : P₀ →ₛₗ[ρ] P₀')
    (hc : ∀ c, r (f c) = f₀ (r₁ c))
    (hf : Submodule.span R (Set.range f) = ⊤) (hr₁ : Submodule.span S₀ (Set.range r₁) = ⊤)
    (ef : ∀ x : Dual S P, ∃ x' : Dual R P', ∀ c, x' (f c) = σ (x c))
    (er : ∀ x : Dual R P', ∃ x' : Dual R₀ P₀', ∀ c, x' (r c) = π (x c))
    (ef₀ : ∀ x : Dual S₀ P₀, ∃ x' : Dual R₀ P₀', ∀ c, x' (f₀ c) = ρ (x c))
    (e : Dual R P' →ₗ[R] Dual R P') (he : ∀ x, e (e x) = e x) (e₁ : Dual S P →ₗ[S] Dual S P)
    (hee : ∀ (x : Dual S P) (x' : Dual R P'), (∀ c, x' (f c) = σ (x c)) → ∀ c, e x' (f c) = σ (e₁ x c))
    (W₀ : Submodule S₀ P₀) (W : Submodule R₀ P₀') (hW : W = Submodule.span R₀ (f₀ '' W₀))
    (H : ∀ y, y ∈ W.dualAnnihilator ↔ ∃ x ∈ LinearMap.range e, ∀ c, y (r c) = π (x c)) (y : Dual S₀ P₀) :
    y ∈ W₀.dualAnnihilator ↔ ∃ x ∈ LinearMap.range e₁, ∀ c, y (r₁ c) = π₁ (x c) := by
  constructor
  · intro hy
    obtain ⟨y', hy'⟩ := ef₀ y
    have m : y' ∈ W.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator, hW]
      intro c hc
      refine (Submodule.span_le (p := LinearMap.ker y')).2 (fun c hc ↦ ?_) hc
      obtain ⟨c, hc, rfl⟩ := hc
      exact (hy' c).trans (by rw [(Submodule.mem_dualAnnihilator _).1 hy c hc, map_zero])
    obtain ⟨_, ⟨w, rfl⟩, hx'⟩ := (H y').1 m
    letI : Algebra S S₀ := π₁.toAlgebra
    let t : P →ₗ[S] S₀ :=
      { toFun c := y (r₁ c)
        map_add' := by simp
        map_smul' a c := by rw [LinearMap.map_smulₛₗ, map_smul]; rfl }
    obtain ⟨x, hx⟩ := Module.projective_lifting_property (Algebra.linearMap S S₀) t hπ₁
    have hx : ∀ c, π₁ (x c) = y (r₁ c) := fun c ↦ LinearMap.congr_fun hx c
    obtain ⟨x', hxx⟩ := ef x
    have k : ∀ c, y' (r c) = π (x' c) := cor_of_span hf r fun c ↦ by rw [hc, hy', ← hx, hsq, hxx]
    obtain ⟨n, p, l, hp⟩ := exists_frame (S := R) (P := P')
    have z : ∀ c, π (e (x' - e w) c) = 0 := fun c ↦ by
      rw [← dual_frame hp (x' - e w)]
      simp [← k, ← hx']
    refine ⟨_, ⟨x, rfl⟩, fun c ↦ hρ ?_⟩
    have := z (f c)
    rw [map_sub, he, LinearMap.sub_apply, map_sub, sub_eq_zero] at this
    rw [hsq, ← hee x x' hxx, this, ← hx', hc, hy']
  · rintro ⟨_, ⟨x, rfl⟩, hx⟩
    obtain ⟨x', hxx⟩ := ef x
    obtain ⟨y', hy'⟩ := er (e x')
    have m := (H y').2 ⟨_, ⟨x', rfl⟩, hy'⟩
    have k : ∀ c, y' (f₀ c) = ρ (y c) := cor_of_span hr₁ f₀ fun c ↦ by
      rw [← hc, hy', hee x x' hxx, hx, hsq]
    refine (Submodule.mem_dualAnnihilator _).2 fun c hc ↦ hρ ?_
    rw [← k, map_zero]
    exact (Submodule.mem_dualAnnihilator _).1 m _ (hW ▸ Submodule.subset_span ⟨c, hc, rfl⟩)
end GlobalTheory.NoethLiftObj
