-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZarCosieve.zarCov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:58:01.605807+00:00
-- url     : https://prove2.me/submissions/5a72942e-6ab3-4c17-9eda-a23be4a184c6

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_ed.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyRestrictionBetweenStableFamilies
import Theorems.hex_e3.hex_20.Thm_GlobalTheory_CompanionTheory_ZarCosieve_span_lift
import Theorems.hex_7a.hex_66.Thm_GlobalTheory_CompanionTheory_ZarCosieve_locT_univ
import Theorems.hex_89.hex_f2.Thm_GlobalTheory_CompanionTheory_ZarCosieve_exists_cover
import Theorems.hex_fb.hex_55.Thm_GlobalTheory_CompanionTheory_ZarCosieve_Q_locT
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_aa.hex_51.Thm_CrystallineSemistableComparison_Pb_Site_inU_hom
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3d.hex_17.Thm_GlobalTheory_CompanionTheory_ThickZar_locT_univ
import Theorems.hex_6e.hex_74.Thm_GlobalTheory_CompanionTheory_ThickZar_span_lift
import Theorems.hex_20.hex_1f.Thm_P2M_FubiniStudyChowHeightFormula__Adr_IsExp_mul_40f3e60cbb53


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Site
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZarCosieve
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
variable {Q' : ObjectProperty (Thick (nlFun γ p X q κ))}
namespace GlobalTheory.CompanionTheory.ZarCosieve
theorem _root_.solution (Q₀ : ObjectProperty (Thick (nlFun γ p X q κ))) (hQ : Used Q₀) (𝒱 : Set X.Opens)
    (h' : Q' ≤ St Q₀ {sSup 𝒱})
    (hc : ∀ T T' : Thick (nlFun γ p X q κ), (T ⟶ T') → Q' T → Q₀ T' → Q' T')
    (F : Q'.FullSubcategory ⥤ ModuleCat.{0} R)
    (hF : ∀ (T : Q'.FullSubcategory) {m : ℕ} (f : Fin m → T.obj.B), Ideal.span (Set.range f) = ⊤ →
      ∀ hq : ∀ S : Finset (Fin m), Q' (locT T.obj (∏ k ∈ S, f k)),
      Nonempty (B.LocMod F T (fun S => lc T _ (hq S)) (fun S => lch T _ (hq S)))) :
    B.ZarCov F fun T => St Q₀ 𝒱 T.obj := by
  refine ⟨fun T T' t ⟨_, V, hV, hT⟩ => ⟨(h' _ T'.property).1, V, hV, inU_hom t.hom hT⟩, fun T => ?_⟩
  obtain ⟨-, W, hW, hin⟩ := h' _ T.property
  obtain rfl : W = sSup 𝒱 := hW
  obtain ⟨m, s, hs, hcov⟩ := exists_cover 𝒱 T.obj hin
  choose f hf using fun k => Ideal.Quotient.mk_surjective (s k)
  have hspan : Ideal.span (Set.range f) = ⊤ := span_lift T.obj f s hf hs
  refine ⟨m, fun k _ ψ => IsUnit (ψ.hom.φ (f k)), fun k T₁ T₂ ψ χ h => h.map χ.hom.φ, fun k T₁ ψ hu => ?_, fun T' φ => ?_⟩
  · obtain ⟨V, hV, hVin⟩ := hcov k
    refine ⟨(h' _ T₁.property).1, V, hV, hVin _ ψ.hom ?_⟩
    rw [← hf k]
    exact hu.map (Ideal.Quotient.mk T₁.obj.J)
  have hq : ∀ S : Finset (Fin m), Q' (locT T'.obj (∏ k ∈ S, φ.hom.φ (f k))) := fun S =>
    hc _ _ (locH _ _) T'.property (Q_locT hQ _ (h' _ T'.property).1 _)
  have hspan' : Ideal.span (Set.range fun k => φ.hom.φ (f k)) = ⊤ := by
    have h := congrArg (Ideal.map φ.hom.φ) hspan
    rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h
    exact h
  refine ⟨fun S => lc T' _ (hq S), fun S => lch T' _ (hq S), fun S k hk => ?_, fun S T'' ψ h => ?_, hF T' _ hspan' hq⟩
  · have h : IsUnit (algebraMap T'.obj.B (Localization.Away (∏ k ∈ S, φ.hom.φ (f k))) (∏ k ∈ S, φ.hom.φ (f k))) :=
      IsLocalization.Away.algebraMap_isUnit _
    have h2 : IsUnit (algebraMap T'.obj.B (Localization.Away (∏ k ∈ S, φ.hom.φ (f k))) (φ.hom.φ (f k))) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun k => φ.hom.φ (f k)) hk)) h
    exact h2
  have hu : IsUnit (ψ.hom.φ (∏ k ∈ S, φ.hom.φ (f k))) := by
    rw [map_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one h
  obtain ⟨χ, hχ, hχu⟩ := locT_univ T'.obj _ ψ.hom hu
  refine ⟨ObjectProperty.homMk χ, ObjectProperty.hom_ext _ hχ, fun χ' h' => ObjectProperty.hom_ext _ (hχu _ ?_)⟩
  exact congrArg (fun u => u.hom) h'
end GlobalTheory.CompanionTheory.ZarCosieve
