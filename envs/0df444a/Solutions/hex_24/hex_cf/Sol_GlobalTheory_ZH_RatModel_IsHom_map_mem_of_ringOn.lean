-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.IsHom.map_mem_of_ringOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:39:31.141135+00:00
-- url     : https://prove2.me/submissions/534f2b0f-6f99-4912-a456-77a2b2ac38b1

import Mathlib
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineOpenRingOnEqAdjoinInv
import Definitions.hex_bf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomRangeSubset
import Theorems.hex_f9.hex_81.Thm_GlobalTheory_ZH_RatModel_exists_hom_range_subset
import Theorems.hex_dd.hex_5f.Thm_GlobalTheory_ZH_RatModel_hom_ext_of_isOpenImmersion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
  {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'}
namespace GlobalTheory.ZH.RatModel
namespace IsHom
theorem _root_.solution {f : M'.Z ⟶ M.Z} (hf : M.IsHom M' φ f) {U : M.Z.Opens} (hU : IsAffineOpen U)
    (hUne : (U : Set M.Z).Nonempty) {V : M'.Z.Opens} (h : ∀ x ∈ M.ringOn U, φ x ∈ M'.ringOn V) {z : M'.Z}
    (hz : z ∈ V) : f z ∈ U := by
  obtain ⟨p, g, hp, hg, e⟩ := exists_hom_range_subset hU hUne ⟨z, hz⟩ h
  have e' : V.ι ≫ f = g := hom_ext_of_isOpenImmersion V.ι hp (by rw [← Category.assoc, hp]; exact hf) e
  exact hg ⟨⟨z, hz⟩, by rw [← e']; rfl⟩
end IsHom
end GlobalTheory.ZH.RatModel
