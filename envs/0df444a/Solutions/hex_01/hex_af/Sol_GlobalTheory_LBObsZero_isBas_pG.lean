-- Prove2me | solution 1 for GlobalTheory.LBObsZero.isBas_pG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:17:26.577376+00:00
-- url     : https://prove2.me/submissions/c0592ed9-5028-4e26-b1be-0f5048eb57ad

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsObUNeZero
import Definitions.hex_7e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResPullURes
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsSquareZeroPresentedScheme
import Definitions.hex_00.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleObstructionZeroOfRestriction
import Theorems.hex_15.hex_a6.Thm_GlobalTheory_PresCharts_exists_of_mem_chartOpen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5c.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_mem_of_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LBObsZero
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {X₀ : Scheme.{0}}
  {s₀ : X₀ ⟶ Sp R₀} {S : Sys I π s₀} {X : Scheme.{0}} {s : X ⟶ Sp R} {i : X₀ ⟶ X}
namespace GlobalTheory.LBObsZero
theorem _root_.solution (hI : I ^ 2 = 0) (P : S.Presents s i) {L : LB X} (hL : L.IsLB) : IsBas (opOf (pG P L)) := by
  have k : ∀ (x : X₀) (U : X₀.Opens), x ∈ U → ∃ t : PCh P L, x ∈ opOf (pG P L) t ∧ opOf (pG P L) t ≤ U :=
    fun x U hx ↦ by
      obtain ⟨m, hm⟩ := LB.mem_of_cover hL (i x)
      obtain ⟨_, ⟨W, hW, rfl⟩, h1, h2⟩ :=
        X₀.isBasis_affineOpens.exists_subset_of_mem_open
          (show x ∈ ((U ⊓ i ⁻¹ᵁ L.U m : X₀.Opens) : Set X₀) from ⟨hx, hm⟩) (U ⊓ i ⁻¹ᵁ L.U m).isOpen
      refine ⟨⟨(⟨W, hW⟩, m), fun y hy ↦ ?_⟩, h1, fun y hy ↦ (h2 hy).1⟩
      obtain ⟨y₀, hy₀, rfl⟩ := GlobalTheory.PresCharts.exists_of_mem_chartOpen hI P _ y hy
      exact (h2 hy₀).2
  refine ⟨k, fun t₁ t₂ x U hx h₁ h₂ ↦ ?_⟩
  obtain ⟨t, h1, h2⟩ := k x (opOf (pG P L) t₁ ⊓ opOf (pG P L) t₂ ⊓ U) ⟨⟨h₁, h₂⟩, hx⟩
  exact ⟨t, ⟨homOfLE (h2.trans (inf_le_left.trans inf_le_left))⟩, ⟨homOfLE (h2.trans (inf_le_left.trans inf_le_right))⟩,
    h1, h2.trans inf_le_right⟩
end GlobalTheory.LBObsZero
