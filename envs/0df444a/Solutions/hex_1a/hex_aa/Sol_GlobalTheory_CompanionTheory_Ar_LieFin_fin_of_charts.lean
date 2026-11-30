-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieFin.fin_of_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:10:34.667409+00:00
-- url     : https://prove2.me/submissions/07ed7a2f-4932-4351-bcf3-e5fea1269950

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_7c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieChart
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_62.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationSheafGlueModulesStatement
import Definitions.hex_f9.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModulesGlueCoverStatement
import Definitions.hex_ce.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChangeStatement
import Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualModuleFiniteProjectiveStatement
import Definitions.hex_ff.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualNumberPointsGlueStatement
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Theorems.hex_66.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_pt_left_inj
import Theorems.hex_4f.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_loc_of_family
import Theorems.hex_6e.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_exists_equiv
import Theorems.hex_29.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_cmap_loc
import Theorems.hex_35.hex_6e.Thm_GlobalTheory_T_dual_module_finite_projective
import Theorems.hex_40.hex_d5.Thm_GlobalTheory_T_localized_module_base_change
import Theorems.hex_de.hex_9c.Thm_GlobalTheory_T_projective_modules_glue_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.LieFin
theorem _root_.solution {R : Type} [CommRing R] (x : Sp R ⟶ S) {J : Type} [Finite J] (f : J → R)
    (hf : Ideal.span (Set.range f) = ⊤) {E : Type} [AddCommGroup E] [Module R E]
    (P : J → Type) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module (Localization.Away (f i)) (P i)] [∀ i, IsScalarTower R (Localization.Away (f i)) (P i)]
    [∀ i, Module.Finite (Localization.Away (f i)) (P i)] [∀ i, Module.Projective (Localization.Away (f i)) (P i)]
    (m : ∀ i (C : Type) [CommRing C] [Algebra R C], IsUnit (algebraMap R C (f i)) →
      LieModel G (spMap (algebraMap R C) ≫ x) (P i →ₗ[R] C))
    (nat : ∀ i (C C' : Type) [CommRing C] [CommRing C'] [Algebra R C] [Algebra R C']
      (hC : IsUnit (algebraMap R C (f i))) (hC' : IsUnit (algebraMap R C' (f i))) (c : C →ₐ[R] C')
      (w : P i →ₗ[R] C),
      ((m i C' hC').pt (c.toLinearMap ∘ₗ w)).left = spMap (dualMap c.toRingHom) ≫ ((m i C hC).pt w).left)
    (M : LieModel G x E) : Module.Finite R E ∧ Module.Projective R E := by
  have hix : ∀ g : Idx f, ∃ i, f i ∣ g.1 := fun g => g.2
  choose ix hix using hix
  have hqc : ∀ (g g' : Idx f) (h : g.1 ∣ g'.1) (t : R), g'.1 = g.1 * t →
      ∀ r : (P (ix g) →ₗ[R] Localization.Away g.1) →ₗ[R] (P (ix g') →ₗ[R] Localization.Away g'.1),
      (∀ y, ((m (ix g') _ (unit_of_dvd (hix g'))).pt (r y)).left =
        spMap (dualMap (cmap h).toRingHom) ≫ ((m (ix g) _ (unit_of_dvd (hix g))).pt y).left) →
      IsLocalizedModule (Submonoid.powers t) r := by
    intro g g' h t ht r hr
    have hu' : IsUnit (algebraMap R (Localization.Away g'.1) (f (ix g))) :=
      unit_of_dvd ((hix g).trans h)
    obtain ⟨e, he⟩ := exists_equiv (R := R) (ptAt x g'.1) (m (ix g) _ hu') (m (ix g') _ (unit_of_dvd (hix g')))
    haveI := cmap_loc h ht
    haveI hcr := GlobalTheory.T.localized_module_base_change R (P (ix g)) (Localization.Away g.1) (Localization.Away g'.1) (f (ix g)) t
      (unit_of_dvd (hix g)) (cmap h) (cmap_loc h ht)
    have hrr : r = (e : _ →ₗ[R] _) ∘ₗ LinearMap.compRight R (cmap h).toLinearMap := by
      refine LinearMap.ext fun y => pt_left_inj (m (ix g') _ (unit_of_dvd (hix g'))) ?_
      rw [hr]
      refine Eq.trans ?_ (he _).symm
      exact (nat (ix g) _ _ (unit_of_dvd (hix g)) hu' (cmap h) y).symm
    rw [hrr]
    exact IsLocalizedModule.of_linearEquiv _ _ _
  obtain ⟨ρ, -, hloc⟩ := loc_of_family x f hf M (fun g => P (ix g) →ₗ[R] Localization.Away g.1)
    (fun g => m (ix g) _ (unit_of_dvd (hix g))) hqc
  have hcmp : ∀ i, ∃ _ : (P (ix ⟨f i, i, dvd_rfl⟩) →ₗ[R] Localization.Away (f i)) ≃ₗ[R]
      (P i →ₗ[R] Localization.Away (f i)), True := fun i => by
    obtain ⟨e, -⟩ := exists_equiv (R := R) (ptAt x (f i))
      (m (ix ⟨f i, i, dvd_rfl⟩) _ (unit_of_dvd (hix ⟨f i, i, dvd_rfl⟩)))
      (m i _ (unit_of_dvd (dvd_refl (f i))))
    exact ⟨e, trivial⟩
  choose e _ using hcmp
  haveI : ∀ i, Module.Finite (Localization.Away (f i)) (P i →ₗ[R] Localization.Away (f i)) :=
    fun i => (GlobalTheory.T.dual_module_finite_projective R (P i) (f i)).1
  haveI : ∀ i, Module.Projective (Localization.Away (f i)) (P i →ₗ[R] Localization.Away (f i)) :=
    fun i => (GlobalTheory.T.dual_module_finite_projective R (P i) (f i)).2
  refine GlobalTheory.T.projective_modules_glue_cover R E J f hf (fun i => P i →ₗ[R] Localization.Away (f i))
    (fun i => (e i : _ →ₗ[R] _) ∘ₗ ρ ⟨f i, i, dvd_rfl⟩) fun i => ?_
  haveI := hloc i
  exact IsLocalizedModule.of_linearEquiv _ _ _
end GlobalTheory.CompanionTheory.Ar.LieFin
