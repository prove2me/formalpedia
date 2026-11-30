-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Chart.exists_lieBasis_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:56:13.559875+00:00
-- url     : https://prove2.me/submissions/894b3bba-fc8d-4ca2-ab6a-8dbb90f76ce7

import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Theorems.hex_6f.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Chart_lieBasis_of_etale
import Theorems.hex_9e.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_param
import Theorems.hex_81.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Chart_aug_surj
import Theorems.hex_13.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Chart_chart_smooth
import Theorems.hex_d4.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_Chart_elt_nil
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_48.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isUnit_of_aug
import Theorems.hex_c7.hex_2f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_le_preimage_of_nil
import Theorems.hex_33.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_eps
import Theorems.hex_1c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_injective
import Theorems.hex_d5.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_inj
import Theorems.hex_c4.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_one
import Theorems.hex_0c.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_pullR
import Theorems.hex_40.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_spMap
import Theorems.hex_27.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_pt
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
namespace ReciprocityTheory.ChartRestriction.G.Chart
theorem _root_.solution [Smooth G.hom] (C : Chart G) (p : Ideal R) [p.IsPrime] :
    ∃ g ∉ p, ∃ (n : ℕ) (v : Fin n → (Geo.Tor.epsR (Localization.Away g) ⟶ Gs G g)), Geo.Tor.IsLieBasis v := by
  haveI := chart_smooth C
  obtain ⟨f, hf, n, S, _, _, _, _, _, _, _, toS, ext, lift⟩ := exists_param (eps C) p
  refine ⟨eps C f, hf, n, ?_⟩
  let R' := Localization.Away (eps C f)
  obtain ⟨ε', hε'⟩ := lift ((Algebra.ofId R R').comp (eps C)) (IsLocalization.Away.algebraMap_isUnit (S := R') (eps C f))
  have py : ∀ {A : Type} [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A] (ψ : S →ₐ[R'] A),
      pushR G (spMap ψ ≫ pullR (R' := R') G (pt C toS)) = pt C ((ψ.restrictScalars R).comp toS) := fun ψ => by
    rw [pushR_spMap, pushR_pullR, spMap_pt]
  refine lieBasis_of_etale ε' (pullR G (pt C toS)) (pushR_inj G (by rw [py, hε', pt_eps, pushR_one])) (fun φ₁ φ₂ h => ?_)
    fun {A} _ _ aug hJ y hy => ?_
  · exact AlgHom.restrictScalars_injective R (ext _ _ (pt_injective C ((py _).symm.trans ((congrArg (pushR G) h).trans (py _)))))
  · letI : Algebra R A := ((algebraMap R' A).comp (algebraMap R R')).toAlgebra
    haveI : IsScalarTower R R' A := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hy' : spMap (aug.restrictScalars R) ≫ pushR G y = pt C ((Algebra.ofId R R').comp (eps C)) := by
      rw [← pushR_spMap, hy, pushR_one, pt_eps]
    obtain ⟨φ, hφ⟩ := exists_pt C (pushR G y) (le_preimage_of_nil C (aug.restrictScalars R) (aug_surj aug) (elt_nil _ hJ) _ _ hy')
    have ha : (aug.restrictScalars R).comp φ = _ := pt_injective C ((spMap_pt C _ φ).symm.trans ((congrArg (_ ≫ ·) hφ.symm).trans hy'))
    obtain ⟨ψ, hψ⟩ := lift φ (isUnit_of_aug aug hJ _ (by
      rw [show aug (φ f) = algebraMap R R' (eps C f) from AlgHom.congr_fun ha f]; exact IsLocalization.Away.algebraMap_isUnit _))
    refine ⟨ψ, AlgHom.restrictScalars_injective R (ext _ _ ?_), pushR_inj G (by rw [py, hψ, hφ])⟩
    exact ((congrArg (aug.restrictScalars R).comp hψ).trans ha).trans hε'.symm
end ReciprocityTheory.ChartRestriction.G.Chart
