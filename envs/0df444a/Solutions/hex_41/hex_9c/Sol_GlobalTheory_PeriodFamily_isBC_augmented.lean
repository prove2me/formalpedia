-- Prove2me | solution 1 for GlobalTheory.PeriodFamily.isBC_augmented
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:18:58.704339+00:00
-- url     : https://prove2.me/submissions/cc835244-dafc-4700-9135-e5fb7dcc8e2c

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_39.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDeformationComplexStatement
import Definitions.hex_a3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeEqTopOfLiftSemi
import Theorems.hex_05.hex_74.Thm_GlobalTheory_PeriodFamily_span_range_eq_top_of_liftSemi
import Theorems.hex_90.hex_c1.Thm_GlobalTheory_PeriodFamily_liftSemi_comp_eq
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_be.hex_51.Thm_GlobalTheory_DeRham_GrpMor_pull_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_c6.hex_c9.Thm_GlobalTheory_T_abelian_scheme_deformation_complex
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PeriodFamily
namespace GlobalTheory.PeriodFamily
theorem _root_.solution : GlobalTheory.Published.AbelianDeRham.BaseChange → GlobalTheory.Published.AbelianDeRham.Rigid → ∀ (A₀ : Over (Sp ℂ)) [GrpObj A₀] (g : ℕ), IsAbelianScheme A₀ → SmoothOfRelativeDimension g A₀.hom → ∀ (D : Type) [CommRing D] [Algebra ℂ D] (π : D →+* ℂ) (κ : DividedPowers (RingHom.ker π)), IsNilDP κ → (∀ a : ℂ, π (algebraMap ℂ D a) = a) → ∀ (k : GrpMor (dp0 ℂ) (𝟙 _) A₀ κ (spMap π) A₀ (algebraMap ℂ D) (𝟙 _) (Over.Hom.left (𝟙 A₀))), k.IsBC ∧ Submodule.span D (Set.range k.pull) = ⊤ := by
  intro hB hR A₀ _ g hA hg D _ _ π κ hκ hπ k
  obtain ⟨A', _, q, i, hA', hg', hq, hi, e⟩ := GlobalTheory.T.abelian_scheme_deformation_complex A₀ g hA hg D π hπ
  have h1 : Function.Bijective (liftSemi (GlobalTheory.Published.AbelianDeRham.bcMor hq).pull) :=
    (hB ℂ A₀ g hA hg D A' q hq).1
  have h2 := hR D A' g hA' hg' _ κ hκ ℂ π (fun a ↦ ⟨_, hπ a⟩) rfl A₀ i hi
  have h3 : Function.Bijective (liftSemi k.pull) := by
    rw [liftSemi_comp_eq (GlobalTheory.Published.AbelianDeRham.bcMor hq).pull (liftMor κ hi).pull k.pull
      (GrpMor.pull_pull _ _ k (fun _ ↦ rfl) e)]
    exact h2.comp h1
  exact ⟨h3, span_range_eq_top_of_liftSemi _ h3.2⟩
end GlobalTheory.PeriodFamily
