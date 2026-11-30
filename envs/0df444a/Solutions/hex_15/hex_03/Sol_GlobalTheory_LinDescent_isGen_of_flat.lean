-- Prove2me | solution 1 for GlobalTheory.LinDescent.isGen_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:23:24.449442+00:00
-- url     : https://prove2.me/submissions/2776978b-e980-4b9d-a76d-466c93232ad6

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_5c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDescentSymmetricLinearisedBundle
import Theorems.hex_d0.hex_52.Thm_GlobalTheory_LinDescent_unit_ext_of_flat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b2.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div_g
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LinDescent
open AlgebraicGeometry CategoryTheory Limits
open TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}} {L : LB X} {C : Type} {t : C → (X ⟶ X)} {π : X ⟶ Y}
namespace GlobalTheory.LinDescent
theorem _root_.solution [Flat π] [Surjective π] {Y' : Scheme.{0}} {M : LB Y} {N : LB Y'}
    {F : Y ⟶ Y'} (w : LB.Iso M (N.pull F))
    (h : ∀ (x : X) j j' k k', F (π x) ∈ N.U j → F (π x) ∈ N.U j' → π x ∈ M.U k → π x ∈ M.U k' →
      gw w (𝟙 X ≫ π) x j k = gm ((𝟙 X ≫ π) ≫ F) x _ (N.g j j') *
        (gm (𝟙 X ≫ π) x _ (M.g k k'))⁻¹ * gw w (𝟙 X ≫ π) x j' k') : w.IsGen := by
  rintro ⟨J, k⟩ ⟨J', k'⟩
  apply unit_ext_of_flat (π := π)
  intro x hx
  have hj := mem_pull.1 hx.1.1
  have hj' := mem_pull.1 hx.2.1
  have := h x (J PUnit.unit) (J' PUnit.unit) k k' hj hj' hx.1.2 hx.2.2
  rw [← gm_div_g (𝟙 X ≫ π) x _ _ k k' hj hj' hx.1.2 hx.2.2] at this
  exact (gm_res (𝟙 X ≫ π) x _ hx _).trans (this.trans ((map_mul _ _ _).trans
    (congrArg _ (gm_res (𝟙 X ≫ π) x _ hx _))).symm)
end GlobalTheory.LinDescent
