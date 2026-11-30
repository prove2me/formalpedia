-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.Lat.eq_top_of_pairing_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:24:46.507086+00:00
-- url     : https://prove2.me/submissions/93d1c65f-e5ee-4fae-a61f-e35e76f66f1d

import Mathlib
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineOpenRingOnEqAdjoinInv
import Definitions.hex_bf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomRangeSubset
import Theorems.hex_8f.hex_9f.Thm_GlobalTheory_ZH_RatModel_Lat_exists_eq_sum_pairing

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
variable {J : Type} [Fintype J]
namespace GlobalTheory.ZH.RatModel
namespace Lat
theorem _root_.solution [DecidableEq J] (EE : M.Lat J) {s : J → Ω'}
    (hs : Subfield.closure (Set.range φ ∪ {x | ∃ i j, x = s j / s i}) = ⊤) {I : Type} [Fintype I]
    {a : I → J → Ω} {z : M.Z} (h : EE.E z = Submodule.span (M.O z) (Set.range a)) {g : Ω'} (hg : g ≠ 0)
    {K : Subfield Ω'} (h1 : ∀ x, φ x ∈ K) (h2 : ∀ i, pairing φ s (a i) / g ∈ K) : K = ⊤ := by
  have h3 : ∀ j, s j / g ∈ K := fun j => by
    obtain ⟨c, e⟩ := EE.exists_eq_sum_pairing (φ := φ) s h j
    rw [e, Finset.sum_div]
    exact sum_mem fun i _ => by
      rw [mul_div_assoc]
      exact mul_mem (h1 _) (h2 i)
  refine top_unique (hs ▸ Subfield.closure_le.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨i, j, rfl⟩)
  · exact h1 x
  · have := div_mem (h3 j) (h3 i)
    rwa [div_div_div_cancel_right₀ hg] at this
end Lat
end GlobalTheory.ZH.RatModel
