-- Prove2me | solution 1 for GlobalTheory.Degen.sections_pw_are_forms_of_closed_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:31:31.298967+00:00
-- url     : https://prove2.me/submissions/38027300-23bc-4f58-b0b5-16cff532cd7f

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_a7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionsBasisBaseChangeH1VanishingStatement
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionPull
import Definitions.hex_7c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionsPowVeryAmpleAreFormsOfClosedFibre
import Theorems.hex_36.hex_37.Thm_GlobalTheory_Degen_FormOnto_exists_lift
import Theorems.hex_5e.hex_a6.Thm_GlobalTheory_Degen_FormOnto_cst_specMap
import Theorems.hex_a9.hex_08.Thm_GlobalTheory_Degen_FormOnto_gw_pwIso
import Theorems.hex_3f.hex_b1.Thm_GlobalTheory_Degen_FormOnto_pgen_pwIso
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_df.hex_52.Thm_GlobalTheory_Degen_FormOnto_selfIso_isGen
import Theorems.hex_fe.hex_4a.Thm_GlobalTheory_Degen_FormOnto_rel_self
import Theorems.hex_ea.hex_f6.Thm_GlobalTheory_Degen_FormOnto_gs_cst
import Theorems.hex_35.hex_56.Thm_GlobalTheory_Degen_FormOnto_gs_comb
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_13.hex_af.Thm_GlobalTheory_SecBasis_gs_comb
import Theorems.hex_a6.hex_ac.Thm_GlobalTheory_SecPullIso_exists_pull
import Theorems.hex_e5.hex_98.Thm_GlobalTheory_T_exists_sections_basis_baseChange_h1Vanishing
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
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
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory.Degen.FormOnto
namespace GlobalTheory.Degen
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of A)), Flat f → ∀ (H : LB X) (n : ℕ) (s : Fin (n + 1) → LB.Sec H), H.IsLB → VeryAmpleBy f H s → ∀ (K : Type) [Field K] (g₀ : A →+* K), Function.Surjective g₀ → ∀ (X₀ : Scheme.{0}) (π : X₀ ⟶ X) (f₀ : X₀ ⟶ Spec (CommRingCat.of K)), IsPullback π f₀ f (Spec.map (CommRingCat.ofHom g₀)) → ∀ (H₀ : LB X₀) (w₀ : LB.Iso H₀ (H.pull π)) (s₀ : Fin (n + 1) → LB.Sec H₀), H₀.IsLB → w₀.IsGen → (∀ j, (∀ z (k : (H).ι) (k' : (H₀).ι), (π) z ∈ (H).U k → z ∈ (H₀).U k' → gs (π) z _ ((s j).f k) = (Geo.Tor.gw (w₀) (𝟙 _) z k k').val * gs (𝟙 _) z _ ((s₀ j).f k'))) → ∀ t : ℕ, FirstCohomologyVanishes (pw H₀ t) → (∀ σ : LB.Sec (pw H₀ t), ∃ P : MvPolynomial (Fin (n + 1)) K, P.IsHomogeneous t ∧ ∀ k : H₀.ι, σ.f k = MvPolynomial.eval₂Hom (cst (f₀) ((H₀).U k)) (fun j => (s₀ j).f k) (P)) → ∀ σ : LB.Sec (pw H t), ∃ P : MvPolynomial (Fin (n + 1)) A, P.IsHomogeneous t ∧ ∀ k : H.ι, σ.f k = MvPolynomial.eval₂Hom (cst (f) ((H).U k)) (fun j => (s j).f k) (P) := by
  intro A _ _ _ X f hf H n s hH hva K _ g₀ hg₀ X₀ π f₀ hπ H₀ w₀ s₀ hH₀ hw₀ hs t h1 hF σ
  have hM := isLB_pw hH (t : ℤ)
  have hM₀ := isLB_pw hH₀ (t : ℤ)
  have hw : (pwIso w₀ t).IsGen := (isGen_iff _).2 (pgen_pwIso ((isGen_iff _).1 hw₀) t)
  obtain ⟨m, τ, hτ⟩ := GlobalTheory.T.exists_sections_basis_baseChange_h1Vanishing A X f hf ⟨H, hH, n, s, hva⟩ _ hM K g₀ hg₀ X₀ π f₀ hπ _ (pwIso w₀ t) hM₀ hw h1
  choose τ₀ hτ₀ using fun i => GlobalTheory.SecPullIso.exists_pull π _ _ (pwIso w₀ t) hM hM₀ hw (τ i)
  have b₀ := hτ K g₀ X₀ π f₀ hπ _ (pwIso w₀ t) τ₀ hM₀ hw hτ₀
  have hid : IsPullback (𝟙 X) f f (Spec.map (CommRingCat.ofHom (RingHom.id A))) := by
    rw [CommRingCat.ofHom_id, Spec.map_id]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have b := fun s' => (hτ A (RingHom.id A) X (𝟙 X) f hid _ (selfIso _) τ hM (selfIso_isGen hM)
    (fun i => rel_self (τ i)) s').exists
  choose P₀ hP₀ eP₀ using fun i => hF (τ₀ i)
  choose P hP eP using fun i => exists_lift g₀ hg₀ (hP₀ i)
  choose c hc using fun i => b (formSec f s (hP i))
  have key : ∀ i k', (τ₀ i).f k' = ∑ j, GlobalTheory.AbLaw.cst f₀ _ (g₀ (c i j)) * (τ₀ j).f k' := fun i k' => fn_ext fun z hz => by
    obtain ⟨k, hk⟩ := exists_chart hH (π z)
    have h := Rel.form (β := π) (w := w₀) hs f (hP i) z k k' hk hz
    rw [hπ.w, cst_specMap f₀, ← MvPolynomial.eval₂Hom_map_hom, eP i, ← eP₀ i k'] at h
    replace h := h.trans (congrArg (fun u => Units.val u * _) (gw_pwIso w₀ t (𝟙 _) z k k').symm)
    have h₂ := (congrArg (gs π z _) (hc i k)).trans (gs_comb f π z _ hk (c i) fun j => (τ j).f k)
    refine (Units.mul_right_inj (gw (pwIso w₀ t) (𝟙 _) z k k')).1 (h.symm.trans (h₂.trans ?_))
    refine Eq.trans ?_ (congrArg (_ * ·) (gs_comb f₀ (𝟙 _) z _ hz (fun j => g₀ (c i j)) fun j => (τ₀ j).f k').symm)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (congrArg (_ * ·) (hτ₀ j z k k' hk hz)).trans ((mul_left_comm _ _ _).trans
      (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) ?_ rfl)))
    rw [← gs_cst f₀ (𝟙 _) z _ hz, ← RingHom.comp_apply, ← cst_specMap f₀, ← hπ.w,
      gs_cst (π ≫ f) (𝟙 _) z _ hz, Category.id_comp]
  have hC : g₀.mapMatrix (Matrix.of c) = 1 := by
    ext i j
    have := (b₀ (τ₀ i)).unique (y₁ := fun j => g₀ (c i j)) (y₂ := fun j => if i = j then 1 else 0) (key i)
      (fun k => by simp [apply_ite])
    exact (congrFun this j).trans (Matrix.one_apply).symm
  have hu : IsUnit (Matrix.of c).det := by
    haveI := IsLocalHom.of_surjective g₀ hg₀
    apply IsUnit.of_map g₀
    rw [RingHom.map_det, hC, Matrix.det_one]
    exact isUnit_one
  obtain ⟨a, ha⟩ := b σ
  refine ⟨∑ i, MvPolynomial.C (Matrix.vecMul a (Matrix.of c)⁻¹ i) * P i,
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => (hP i).C_mul _, fun k => (ha k).trans ?_⟩
  have e : Matrix.vecMul (Matrix.vecMul a (Matrix.of c)⁻¹) (Matrix.of c) = a := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  generalize Matrix.vecMul a (Matrix.of c)⁻¹ = d at e ⊢
  subst e
  rw [map_sum]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) (MvPolynomial.eval₂Hom_C _ _ _) (hc i k))).symm)
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    _root_.mul_assoc]
  exact Finset.sum_comm
end GlobalTheory.Degen
