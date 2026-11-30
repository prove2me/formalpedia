-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.lie_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:45:23.503644+00:00
-- url     : https://prove2.me/submissions/01c1a678-a0e2-42fd-b9cb-3cf48648d371

import Mathlib
import Definitions.hex_ec.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLie
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Theorems.hex_c2.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_LieBaseChange_existsUnique_semilinear_lifts
import Theorems.hex_d4.hex_71.Thm_PositivityTheory_HtPt_Htat_Lie_SmChart_lieChart
import Theorems.hex_dd.hex_36.Thm_PositivityTheory_HtPt_Htat_Lie_exists_cover
import Theorems.hex_25.hex_b5.Thm_PositivityTheory_HtPt_Htat_Lie_isBaseChange_lie
import Theorems.hex_36.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace PositivityTheory.HtPt.Htat
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] [Smooth G.hom] (R : Type) [CommRing R] (x : Sp R ⟶ S) (E : Type) [AddCommGroup E] [Module R E] (M : LieModel G x E), Module.Finite R E ∧ Module.Projective R E := by
  intro S G _ _ R _ x E _ _ M
  obtain ⟨J, hJ, f, hspan, hch⟩ := Lie.exists_cover (G := G) x
  have hloc : ∀ i : J, ∃ (F : Type) (_ : AddCommGroup F) (_ : Module R F) (_ : Module (Localization.Away (f i)) F) (_ : IsScalarTower R (Localization.Away (f i)) F) (_ : Module.Finite (Localization.Away (f i)) F) (_ : Module.Projective (Localization.Away (f i)) F) (r : E →ₗ[R] F), IsLocalizedModule (Submonoid.powers (f i)) r := by
    intro i
    obtain ⟨P, _, _, _, _, hfin, hproj, m, hm⟩ := (hch i).lieChart
    have hC : IsUnit ((algebraMap R (Localization.Away (f i))) (f i)) := IsLocalization.Away.algebraMap_isUnit (f i)
    let Mi := m (Localization.Away (f i)) hC
    obtain ⟨j, hj, -⟩ := LieBaseChange.existsUnique_semilinear_lifts S G R (Localization.Away (f i)) (algebraMap R (Localization.Away (f i))) x E (P →ₗ[R] Localization.Away (f i)) M Mi
    let r : E →ₗ[R] (P →ₗ[R] Localization.Away (f i)) :=
      { toFun := j
        map_add' := j.map_add
        map_smul' := fun a e => by
          rw [j.map_smulₛₗ]
          exact algebraMap_smul (Localization.Away (f i)) a (j e) }
    have e1 : (P →ₗ[R] Localization.Away (f i)) ≃ₗ[Localization.Away (f i)] Module.Dual (Localization.Away (f i)) P :=
      LinearMap.extendScalarsOfIsLocalizationEquiv (Submonoid.powers (f i)) (Localization.Away (f i))
    have hF1 : Module.Finite (Localization.Away (f i)) (P →ₗ[R] Localization.Away (f i)) := Module.Finite.equiv e1.symm
    have hF2 : Module.Projective (Localization.Away (f i)) (P →ₗ[R] Localization.Away (f i)) := Module.Projective.of_equiv e1.symm
    have hb := Lie.isBaseChange_lie x M (Localization.Away (f i)) (P →ₗ[R] Localization.Away (f i)) Mi r (fun e => by
      have := hj e
      simp only [LieModel.Lifts, Category.comp_id] at this
      exact this)
    have hy : IsLocalizedModule (Submonoid.powers (f i)) r :=
      (isLocalizedModule_iff_isBaseChange (Submonoid.powers (f i)) (Localization.Away (f i)) r).mpr hb
    exact ⟨P →ₗ[R] Localization.Away (f i), inferInstance, inferInstance, inferInstance, inferInstance, hF1, hF2, r, hy⟩
  choose F iA iR iL iT hF1 hF2 r hr using hloc
  let s : Set R := Set.range f
  have hidx : ∀ g : s, ∃ i, f i = g.1 := fun g => g.2
  choose idx hidx using hidx
  have hfp : Module.FinitePresentation R E := by
    haveI : ∀ g : s, IsLocalization.Away g.1 (Localization.Away (f (idx g))) := fun g => by
      rw [← hidx g]
      infer_instance
    haveI : ∀ g : s, IsLocalizedModule (Submonoid.powers g.1) (r (idx g)) := fun g => by
      rw [← hidx g]
      exact hr (idx g)
    exact Module.FinitePresentation.of_localizationSpan' s hspan (Rₚ := fun g => Localization.Away (f (idx g))) (Mₚ := fun g => F (idx g)) (fun g => r (idx g)) (fun g => by
      haveI := hF1 (idx g)
      haveI := hF2 (idx g)
      exact Module.finitePresentation_of_projective _ _)
  refine ⟨inferInstance, ?_⟩
  rw [← Module.freeLocus_eq_univ_iff]
  refine Set.eq_univ_of_forall fun p => ?_
  obtain ⟨i, hi⟩ : ∃ i, f i ∉ p.asIdeal := by
    by_contra h
    push_neg at h
    apply p.isPrime.ne_top
    rw [eq_top_iff, ← hspan, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact h k
  have hP : Module.Projective (Localization.Away (f i)) (LocalizedModule.Away (f i) E) := by
    let eq := (IsLocalizedModule.linearEquiv (Submonoid.powers (f i)) (LocalizedModule.mkLinearMap (Submonoid.powers (f i)) E) (r i)).extendScalarsOfIsLocalization (Submonoid.powers (f i)) (Localization.Away (f i))
    exact Module.Projective.of_equiv eq.symm
  exact (Module.basicOpen_subset_freeLocus_iff.mpr hP) ((PrimeSpectrum.mem_basicOpen _ _).mpr hi)
end PositivityTheory.HtPt.Htat
