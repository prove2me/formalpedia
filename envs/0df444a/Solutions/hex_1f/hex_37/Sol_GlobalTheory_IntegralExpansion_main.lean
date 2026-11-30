-- Prove2me | solution 1 for GlobalTheory.IntegralExpansion.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:14:05.189355+00:00
-- url     : https://prove2.me/submissions/1ec64f59-9b19-45ba-b51e-d41fb7f424e2

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_43.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfAppEqZeroOfIsAffineOpen
import Definitions.hex_9c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSecIsMul
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CstDvdOfCstMulEqZero
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Theorems.hex_73.hex_be.Thm_GlobalTheory_IntegralExpansion_secIsMul_of_secScal
import Theorems.hex_17.hex_f6.Thm_GlobalTheory_IntegralExpansion_exists_secIsMul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_da.hex_06.Thm_GlobalTheory_IntegralExpansion_prB_app_injective
import Theorems.hex_92.hex_ed.Thm_GlobalTheory_IntegralExpansion_exists_div_of_expandsAt
import Theorems.hex_30.hex_51.Thm_GlobalTheory_expandsAt_cancel_pow
import Theorems.hex_97.hex_84.Thm_GlobalTheory_expandsAt_secIsMul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IntegralExpansion
namespace GlobalTheory.IntegralExpansion
theorem _root_.solution : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (D : DegData V (maximalIdeal V)) (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) (G : Over (Spec (CommRingCat.of V))) [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G) (q : ℕ), 1 ≤ q → ∀ (Φ : Fam D.toPre (FractionRing V) q) (f : ∀ α, D.toPre.SecB q α), (∀ α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing V) α) (DegPre.famε q) (Φ.s α) (D.toPre.famφB α) (DegPre.famε q) (f α) (DegPre.prB D.toPre (FractionRing V)).left 1) → ∃ σ : H0 U.LG.L q, ∀ e : ℕ, U.ExpandsAt e q σ f := by
  intro _ V _ _ _ D A G _ _ U q hq Φ f hf
  obtain ⟨s, ⟨r, hr, σ₁, f₁, -, hf₁, hE₁⟩, -⟩ := (U.expand q hq).2 Φ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hr hϖ
  have h₁ : ∀ α, SecIsMul D.toPre.P.A.hom r (f₁ α) (f α) := fun α =>
    secIsMul_of_secScal D.toPre.P.isLB _ (prB_app_injective D.toPre) (hf α)
      (by rw [Over.w (DegPre.prB D.toPre (FractionRing V))]; exact hf₁ α)
  obtain ⟨σ₂, hσ₂⟩ := exists_secIsMul G.hom (u : V) σ₁
  choose f₂ hf₂ using fun α => exists_secIsMul D.toPre.P.A.hom (u : V) (f₁ α)
  have hE₂ : ∀ e, U.ExpandsAt e q σ₂ f₂ := fun e =>
    expandsAt_secIsMul V _ D A G U.toUnifPre e q u σ₁ σ₂ f₁ f₂ hσ₂ hf₂ (hE₁ e)
  have h₂ : ∀ α, SecIsMul D.toPre.P.A.hom (ϖ ^ n) (f₂ α) (f α) := fun α => by
    rw [← hu, mul_comm]; exact SecIsMul.comp (hf₂ α) (h₁ α)
  obtain ⟨σ, hσ⟩ : ∃ σ : H0 U.LG.L q, SecIsMul G.hom (ϖ ^ n) σ₂ σ := by
    cases n with
    | zero => exact ⟨σ₂, fun j => by rw [pow_zero, scal, map_one, map_one, Out.resTop, map_one, _root_.one_mul]⟩
    | succ m => exact exists_div_of_expandsAt hϖ U.toUnifPre m q σ₂ f f₂ h₂ (hE₂ m)
  exact ⟨σ, fun e => expandsAt_cancel_pow V ϖ hϖ D A G U.toUnifPre e n q σ σ₂ f f₂ hσ h₂ (hE₂ (e + n))⟩
end GlobalTheory.IntegralExpansion
