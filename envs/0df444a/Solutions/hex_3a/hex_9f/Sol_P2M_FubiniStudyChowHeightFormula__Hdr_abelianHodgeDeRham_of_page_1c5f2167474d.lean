-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Hdr_abelianHodgeDeRham_of_page_1c5f2167474d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:30.213048+00:00
-- url     : https://prove2.me/submissions/9fa7374e-6da4-4db1-bdd6-a3247a2396bb

import Mathlib
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_7e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePairRestrictionInjectiveFirstCohomology
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_19.hex_ec.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_AbelianHodgeDeRham_AbelianDeRhamPage
import Definitions.hex_3e.hex_19.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_AbelianHodgeDeRham_Bridge
import Theorems.hex_8d.hex_20.Thm_P2M_FubiniStudyChowHeightFormula__Hdr_rank_quot_6924ce07c415
import Theorems.hex_4e.hex_82.Thm_P2M_FubiniStudyChowHeightFormula__Hdr_isPullForm_of_isPull1_57e9c93c34d3
import Theorems.hex_8e.hex_6c.Thm_P2M_FubiniStudyChowHeightFormula__Hdr_formEquiv_apply_2abd0840e754
import Theorems.hex_f6.hex_61.Thm_P2M_FubiniStudyChowHeightFormula__Hdr_exists_abelian_4eae78fe23dc
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite KaehlerDifferential
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Hdr
variable {R R' : Type} [CommRing R] [CommRing R'] {X X' : Scheme.{0}}
namespace FubiniStudyChowHeightFormula₂.Hdr
theorem _root_.solution (H : AbelianDeRhamPage) : GlobalTheory.Published.AbelianHodgeDeRham := by
  intro R _ A _ g hA hg
  obtain ⟨hw, h1, ⟨hcl, hinj, hF⟩, ⟨hex, hsurj⟩, hbc⟩ := H R A g hA hg
  let i := formEquiv A.hom hcl hinj
  have hk : Hodge1 A.hom = LinearMap.ker (toHO1 A.hom) := by
    rw [hex.linearMap_ker_eq, Submodule.range_subtype]
  let q : (HH1 A.hom ⧸ Hodge1 A.hom) ≃ₗ[R] HO1 A.hom :=
    (Submodule.quotEquivOfEq _ _ hk).trans ((toHO1 A.hom).quotKerEquivOfSurjective hsurj)
  have hr := rank_quot (Hodge1 A.hom) (m := g) (n := g) (two_mul g ▸ h1) hF
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4, f5⟩ := hF
  refine ⟨⟨h1.1.1, h1.1.2, h1.2⟩, hw,
    ⟨Module.Finite.equiv i.symm, Module.Projective.of_equiv i.symm,
      fun p ↦ by rw [Module.rankAtStalk_eq_of_equiv i, f3]⟩,
    ⟨Module.Finite.equiv q, Module.Projective.of_equiv q,
      fun p ↦ by rw [← Module.rankAtStalk_eq_of_equiv q, hr]⟩,
    ⟨hcl, hinj, hsurj⟩, fun R' _ _ X' s' φ h ↦ ?_⟩
  obtain ⟨b1, ⟨e, he⟩, b3⟩ := hbc R' X' s' φ h
  refine ⟨b1, ?_, b3⟩
  obtain ⟨_, hA'⟩ := exists_abelian A hA h
  have hg' : SmoothOfRelativeDimension g (Over.mk s').hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := g)).of_isPullback h hg
  obtain ⟨-, -, ⟨hcl', hinj', -⟩, -⟩ := H R' (Over.mk s') g hA' hg'
  let i' := formEquiv s' hcl' hinj'
  refine ⟨(LinearEquiv.baseChange R R' _ _ i).trans (e.trans i'.symm), fun c ↦ ?_⟩
  refine isPullForm_of_isPull1 h.w hcl' hinj' ⟨c, hcl ▸ trivial⟩ ⟨_, hcl' ▸ trivial⟩ ?_
  rw [← formEquiv_apply s' hcl' hinj', ← formEquiv_apply A.hom hcl hinj]
  have k : formEquiv s' hcl' hinj' (((LinearEquiv.baseChange R R' _ _ i).trans (e.trans i'.symm)) (1 ⊗ₜ c)) =
      e (1 ⊗ₜ i c) := i'.apply_symm_apply _
  rw [k]
  exact he (i c)
end FubiniStudyChowHeightFormula₂.Hdr
