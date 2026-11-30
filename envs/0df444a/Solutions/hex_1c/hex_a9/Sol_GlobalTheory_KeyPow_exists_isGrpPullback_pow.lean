-- Prove2me | solution 1 for GlobalTheory.KeyPow.exists_isGrpPullback_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:12:56.958336+00:00
-- url     : https://prove2.me/submissions/b2e252d0-a898-4e28-9fa7-1c4b77afb92d

import Mathlib
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ad.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsGrpPullbackPow
import Theorems.hex_e3.hex_31.Thm_GlobalTheory_KeyPow_pow_left_ext
import Theorems.hex_49.hex_39.Thm_GlobalTheory_KeyPow_pow_left_lift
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.KeyPow
variable {S S' : Scheme.{0}} {G H : Over S} {G' H' : Over S'} [GrpObj G] [GrpObj H] [GrpObj G'] [GrpObj H'] {j : ℕ}
namespace GlobalTheory.KeyPow
theorem _root_.solution {f : S' ⟶ S} {φ : G'.left ⟶ G.left} (h : IsGrpPullback G' G f φ)
    (p : Out.IsPowGrp H G j) (p' : Out.IsPowGrp H' G' j) :
    ∃ ψ : H'.left ⟶ H.left, IsGrpPullback H' H f ψ ∧ ∀ i, (p'.pr i).left ≫ φ = ψ ≫ (p.pr i).left := by
  obtain ⟨ψ, hψ₀, hψ⟩ := pow_left_lift p (H'.hom ≫ f) (fun i => (p'.pr i).left ≫ φ) fun i => by
    rw [Category.assoc, h.1.w, ← Category.assoc, Over.w]
  have key : ∀ (T : Scheme.{0}) (a : T ⟶ H.left) (b : T ⟶ S'), a ≫ H.hom = b ≫ f →
      ∃ m : T ⟶ H'.left, m ≫ ψ = a ∧ m ≫ H'.hom = b := fun T a b hab => by
    have sq : ∀ i, (a ≫ (p.pr i).left) ≫ G.hom = b ≫ f := fun i => by rw [Category.assoc, Over.w, hab]
    obtain ⟨m, hm₀, hm⟩ := pow_left_lift p' b (fun i => h.1.lift _ _ (sq i)) fun i => h.1.lift_snd _ _ _
    refine ⟨m, pow_left_ext p ?_ fun i => ?_, hm₀⟩
    · rw [Category.assoc, hψ₀, ← Category.assoc, hm₀, hab]
    · rw [Category.assoc, hψ, ← Category.assoc, hm, h.1.lift_fst]
  have ext : ∀ (T : Scheme.{0}) (m m' : T ⟶ H'.left), m ≫ ψ = m' ≫ ψ → m ≫ H'.hom = m' ≫ H'.hom → m = m' :=
    fun T m m' e₁ e₂ => pow_left_ext p' e₂ fun i => h.1.hom_ext
      (by rw [Category.assoc, Category.assoc, ← hψ, ← Category.assoc, e₁, Category.assoc])
      (by rw [Category.assoc, Category.assoc, Over.w, e₂])
  choose l hl₁ hl₂ using key
  refine ⟨ψ, ⟨⟨⟨hψ₀⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => l _ s.fst s.snd s.condition) (fun s => hl₁ _ _ _ _)
    (fun s => hl₂ _ _ _ _) fun s m h₁ h₂ => ext _ _ _ (h₁.trans (hl₁ _ _ _ _).symm) (h₂.trans (hl₂ _ _ _ _).symm)⟩⟩,
    fun T x y x₀ y₀ hx hy => pow_left_ext p ?_ fun i => ?_⟩, fun i => (hψ i).symm⟩
  · rw [Over.w (x₀ * y₀), Category.assoc, hψ₀, ← Category.assoc, Over.w (x * y)]; rfl
  · have := p.hom i
    have := p'.hom i
    rw [Category.assoc, hψ, ← Category.assoc, ← Over.comp_left, ← Over.comp_left, MonObj.mul_comp, MonObj.mul_comp]
    refine h.2 T _ _ _ _ ?_ ?_
    · rw [Over.comp_left, Over.comp_left, hx, Category.assoc, hψ, Category.assoc]
    · rw [Over.comp_left, Over.comp_left, hy, Category.assoc, hψ, Category.assoc]
end GlobalTheory.KeyPow
