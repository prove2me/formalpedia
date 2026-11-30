-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Lie.isBaseChange_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:35:24.742704+00:00
-- url     : https://prove2.me/submissions/3023d2f9-26ca-4300-b5e6-409e87794f7d

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Definitions.hex_f6.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothGroupTangentLiftStatement
import Definitions.hex_da.hex_87.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieA
import Definitions.hex_57.hex_0c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieB
import Definitions.hex_ec.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLie
import Theorems.hex_ce.hex_8a.Thm_PositivityTheory_HtPt_Htat_Lie_loc_of_charts
import Theorems.hex_d4.hex_71.Thm_PositivityTheory_HtPt_Htat_Lie_SmChart_lieChart
import Theorems.hex_94.hex_c3.Thm_PositivityTheory_HtPt_Htat_Lie_unit_away
import Theorems.hex_be.hex_18.Thm_PositivityTheory_HtPt_Htat_Lie_pt_eq
import Theorems.hex_6f.hex_07.Thm_PositivityTheory_HtPt_Htat_Lie_SmChart_base
import Theorems.hex_dd.hex_36.Thm_PositivityTheory_HtPt_Htat_Lie_exists_cover
import Theorems.hex_de.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_exists_trL
import Theorems.hex_66.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_pt_left_inj
import Theorems.hex_9f.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_dual_comp
import Theorems.hex_e2.hex_da.Thm_GlobalTheory_CompanionTheory_LocHom_map_away_smul
import Theorems.hex_21.hex_a0.Thm_PositivityTheory_HtPt_Htat_Lie_bijective_of_cover
import Theorems.hex_37.hex_92.Thm_PositivityTheory_HtPt_Htat_Lie_isBaseChange_hom
import Theorems.hex_36.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_cover
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat
open PositivityTheory.HtPt.Htat.Lie
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
namespace PositivityTheory.HtPt.Htat.Lie
theorem _root_.solution [Smooth G.hom] {R : Type} [CommRing R] (x : Sp R ⟶ S) {L : Type} [AddCommGroup L]
    [Module R L] (M : LieModel G x L) (R' : Type) [CommRing R'] [Algebra R R'] (L' : Type) [AddCommGroup L']
    [Module R' L'] [Module R L'] [IsScalarTower R R' L'] (M' : LieModel G (spMap (algebraMap R R') ≫ x) L')
    (β : L →ₗ[R] L') (hβ : ∀ e, (M'.pt (β e)).left = spMap (dualMap (algebraMap R R')) ≫ (M.pt e).left) :
    IsBaseChange R' β := by
  obtain ⟨J, _, f, hf, hch⟩ := exists_cover (G := G) x
  have hf' : Ideal.span (Set.range fun i => algebraMap R R' (f i)) = ⊤ := by
    have := congrArg (Ideal.map (algebraMap R R')) hf
    rwa [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at this
  let φ : R' ⊗[R] L →ₗ[R'] L' := β.liftBaseChange R'
  have hφ : ∀ e, φ (1 ⊗ₜ e) = β e := fun e => by
    rw [LinearMap.liftBaseChange_tmul, one_smul]
  have hbij : Function.Bijective φ := by
    refine bijective_of_cover _ hf' φ fun i => ?_
    obtain ⟨P, _, _, _, _, _, _, m, nat⟩ := (hch i).lieChart
    let A := Localization.Away (f i)
    let C := Localization.Away (algebraMap R R' (f i))
    have hA : IsUnit (algebraMap R A (f i)) := IsLocalization.Away.algebraMap_isUnit _
    have hC : IsUnit (algebraMap R C (f i)) := unit_away (f i)
    let κ : A →+* C := IsLocalization.Away.lift (f i) hC
    have hκ : κ.comp (algebraMap R A) = algebraMap R C := IsLocalization.Away.lift_comp _ _
    letI : Algebra A C := κ.toAlgebra
    haveI : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq' hκ.symm
    let c : A →ₐ[R] C := IsScalarTower.toAlgHom R A C
    obtain ⟨a, ha⟩ := exists_trL (R := R') (spMap (algebraMap R R') ≫ x) (spMap (algebraMap R C) ≫ x)
      (algebraMap R' C) (fun _ => rfl) (pt_eq x _).symm M' (m C hC)
    obtain ⟨ρ, hρ⟩ := exists_trL (R := R) x (spMap (algebraMap R A) ≫ x) (algebraMap R A) (fun _ => rfl) rfl M
      (m A hA)
    have l1 : IsLocalizedModule (Submonoid.powers (algebraMap R R' (f i))) a :=
      loc_of_charts (spMap (algebraMap R R') ≫ x) (fun i => algebraMap R R' (f i)) hf'
        (fun i => (hch i).base.lieChart) M' i _ (pt_eq x _) (m C hC) a ha
    have l2 : IsLocalizedModule (Submonoid.powers (f i)) ρ :=
      loc_of_charts x f hf (fun i => (hch i).lieChart) M i _ rfl (m A hA) ρ hρ
    have b2 : IsBaseChange A ρ := (isLocalizedModule_iff_isBaseChange (Submonoid.powers (f i)) A ρ).1 l2
    let g : (P →ₗ[R] A) →ₗ[A] (P →ₗ[R] C) :=
      { toFun := fun w => c.toLinearMap ∘ₗ w
        map_add' := fun w w' => LinearMap.comp_add _ _ _
        map_smul' := fun r w => LinearMap.ext fun p => by
          show κ (r * w p) = r • κ (w p)
          rw [map_mul, Algebra.smul_def]
          rfl }
    have b3 : IsBaseChange C g := isBaseChange_hom
      (fun w r p => GlobalTheory.CompanionTheory.LocHom.map_away_smul (AlgHom.id R A) w r p)
      (fun w r p => GlobalTheory.CompanionTheory.LocHom.map_away_smul c w r p) g fun _ _ => rfl
    have b4 := b2.comp b3
    have e : (g.restrictScalars R) ∘ₗ ρ = ((a ∘ₗ φ).restrictScalars R) ∘ₗ (TensorProduct.mk R R' L 1) := by
      refine LinearMap.ext fun l => pt_left_inj (m C hC) ?_
      show ((m C hC).pt (c.toLinearMap ∘ₗ ρ l)).left = ((m C hC).pt (a (φ (1 ⊗ₜ l)))).left
      rw [nat A C hA hC c, hρ, ha, hφ, hβ, ← Category.assoc, ← Category.assoc, spMap_dual_comp, spMap_dual_comp,
        ← IsScalarTower.algebraMap_eq, ← hκ]
      rfl
    rw [e] at b4
    have b5 : IsBaseChange C (a ∘ₗ φ) := (TensorProduct.isBaseChange R L R').of_comp b4
    exact ⟨P →ₗ[R] C, inferInstance, inferInstance, a, l1,
      (isLocalizedModule_iff_isBaseChange (Submonoid.powers (algebraMap R R' (f i))) C _).2 b5⟩
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective φ hbij) hφ
end PositivityTheory.HtPt.Htat.Lie
