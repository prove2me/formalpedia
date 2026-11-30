-- Prove2me | solution 1 for GlobalTheory.iso_eq_of_maps_along_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:21:24.414218+00:00
-- url     : https://prove2.me/submissions/d31de920-3a16-42ae-ac59-9eb7278fd4e1

import Mathlib
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Theorems.hex_4f.hex_84.Thm_GlobalTheory_gen_eq_of_eq_along_section
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_maps_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
namespace GlobalTheory
theorem _root_.solution {Y S : Scheme.{0}} {L M : LB Y} (hL : ∀ y : Y, ∃ i, y ∈ L.U i)
    (hM : ∀ y : Y, ∃ i, y ∈ M.U i) (p : Y ⟶ S) (e : S ⟶ Y) (he : e ≫ p = 𝟙 _)
    (hp : Function.Surjective p.appTop.hom) {w₁ w₂ : LB.Iso L M} (h₁ : w₁.IsGen) (h₂ : w₂.IsGen)
    {a : LB.Gen (L.pull e)} {b : LB.Gen (M.pull e)}
    (m₁ : LB.Gen.Maps (LB.linCombIso w₁ (K := PUnit) (fun _ => e) (fun _ => 1)) a b)
    (m₂ : LB.Gen.Maps (LB.linCombIso w₂ (K := PUnit) (fun _ => e) (fun _ => 1)) a b) : w₁ = w₂ := by
  refine gen_eq_of_eq_along_section (fun y => ?_) p e he hp h₁ h₂ ?_
  · obtain ⟨i, hi⟩ := hL y
    obtain ⟨j, hj⟩ := hM y
    exact ⟨(j, i), hj, hi⟩
  · rintro s ⟨j, i⟩ ⟨hj, hi⟩
    have k₁ := gm_maps_pt m₁ (𝟙 S) s j i hj hi
    have k₂ := gm_maps_pt m₂ (𝟙 S) s j i hj hi
    rw [Category.id_comp] at k₁ k₂
    exact mul_right_cancel (k₁.symm.trans k₂)
end GlobalTheory
