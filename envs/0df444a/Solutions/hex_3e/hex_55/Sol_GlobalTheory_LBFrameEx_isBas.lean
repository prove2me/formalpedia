-- Prove2me | solution 1 for GlobalTheory.LBFrameEx.isBas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:17:17.20158+00:00
-- url     : https://prove2.me/submissions/4d8b19cf-0255-424c-9727-c4f18141f3d8

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_db.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFrameThinAffineBasis
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.LBFrameEx
variable {X : Scheme.{0}}
namespace GlobalTheory.LBFrameEx
theorem _root_.solution (L : LB X) (hL : L.IsLB) : IsBas (opOf (opF L)) := by
  have hch : ∀ x : X, ∃ m, x ∈ L.U m := fun x => by
    have hx : x ∈ (⊤ : X.Opens) := trivial
    rw [← hL.cover] at hx
    exact TopologicalSpace.Opens.mem_iSup.1 hx
  have hb : ∀ {U : X.Opens} {x : X}, x ∈ U → ∃ U' ∈ X.affineOpens, x ∈ U' ∧ U' ≤ U :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens
  refine ⟨fun x U hx => ?_, fun t₁ t₂ x U hx h₁ h₂ => ?_⟩
  · obtain ⟨m, hm⟩ := hch x
    obtain ⟨V, hV, hxV, hVU⟩ := hb (show x ∈ U ⊓ L.U m from ⟨hx, hm⟩)
    exact ⟨⟨⟨V, hV⟩, m, hVU.trans inf_le_right⟩, hxV, hVU.trans inf_le_left⟩
  · obtain ⟨V, hV, hxV, hVU⟩ := hb (show x ∈ U ⊓ (opOf (opF L) t₁ ⊓ opOf (opF L) t₂) from ⟨hx, h₁, h₂⟩)
    refine ⟨⟨⟨V, hV⟩, t₁.m, (hVU.trans inf_le_right).trans (inf_le_left.trans t₁.le)⟩,
      ⟨homOfLE ?_⟩, ⟨homOfLE ?_⟩, hxV, hVU.trans inf_le_left⟩
    · exact (hVU.trans inf_le_right).trans inf_le_left
    · exact (hVU.trans inf_le_right).trans inf_le_right
end GlobalTheory.LBFrameEx
