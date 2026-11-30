-- Prove2me | solution 1 for GlobalTheory.KeyPow.exists_conjIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:07:35.422763+00:00
-- url     : https://prove2.me/submissions/27785d62-9a33-4272-b887-fa4eaca9adb1

import Mathlib
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ad.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsGrpPullbackPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_15.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_cancel
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_91.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gw_isoPullId
import Theorems.hex_b1.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isoPullId_pgen
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp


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
variable {X X' Y Y' : Scheme.{0}} {J : Type} [Fintype J] {L : LB X} {L' : LB X'} {φ : X' ⟶ X} {ψ : Y' ⟶ Y}
  {p : J → (Y ⟶ X)} {p' : J → (Y' ⟶ X')}
namespace GlobalTheory.KeyPow
theorem _root_.solution {B M : LB Y} {B' M' : LB Y'} (hB : B.IsLB) (hM : M.IsLB) (hB' : B'.IsLB) (hM' : M'.IsLB)
    (u : LB.Iso B' (B.pull ψ)) (hu : PGen u) (a : LB.Iso M B) (ha : a.IsGen) (a' : LB.Iso M' B') (ha' : a'.IsGen) :
    ∃ W : LB.Iso M' (M.pull ψ), PGen W ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) c c' b b', ψ (r z) ∈ B.U c →
      r z ∈ B'.U c' → ψ (r z) ∈ M.U b → r z ∈ M'.U b' →
      gv a (r ≫ ψ) z c b * gw W r z b b' = gw u r z c c' * gv a' r z c' b' := by
  have H : ∀ χ : Y' ⟶ Y, 𝟙 Y' ≫ ψ = χ → ∃ v : LB.Iso M' (B.pull χ), PGen v ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) c c' b', ψ (r z) ∈ B.U c → r z ∈ B'.U c' → r z ∈ M'.U b' →
        gw v r z c b' = gw u r z c c' * gv a' r z c' b' := by
    rintro _ rfl
    obtain ⟨v, T⟩ := exists_comp hB' u (isoPullId a' rfl) hu (isoPullId_pgen ha' rfl) hB hM'
    refine ⟨v, T.pgen_comp hB' hu (isoPullId_pgen ha' rfl), fun Z r z c c' b' h₁ h₂ h₃ => ?_⟩
    rw [T Z r z c c' b' h₁ h₂ h₃, Category.comp_id, gw_isoPullId a' rfl r z c' b' h₂ h₃]
  obtain ⟨v, hv, hv'⟩ := H (ψ ≫ 𝟙 Y) ((Category.id_comp _).trans (Category.comp_id _).symm)
  obtain ⟨W, T⟩ := exists_cancel hB (isoPullId a rfl) v (isoPullId_pgen ha rfl) hv hM hM'
  refine ⟨W, T.pgen_cancel hB (isoPullId_pgen ha rfl) hv, fun Z r z c c' b b' h₁ h₂ h₃ h₄ => ?_⟩
  rw [← hv' Z r z c c' b' h₁ h₂ h₄, T Z r z c b b' h₁ h₃ h₄, gw_isoPullId a rfl (r ≫ ψ) z c b h₁ h₃]
end GlobalTheory.KeyPow
