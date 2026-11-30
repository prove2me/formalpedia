-- Prove2me | solution 1 for GlobalTheory.ZH.GeoModel.basis_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:33:45.71343+00:00
-- url     : https://prove2.me/submissions/26ec5f41-56d9-4e05-9c01-9217f1156164

import Mathlib
import Definitions.hex_6a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsBasisB
import Definitions.hex_2b.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsLevelPoint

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GeoModel
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.UT
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p}
namespace GlobalTheory.ZH.GeoModel
theorem _root_.solution (u : ρ.UTest p y₀) (l : u.Lab) (k : ℕ) {J : Type} [Fintype J] (σ : J → (u.H k).Sec)
    (cls : J → u.D.toPre.X) (f : J → ∀ α, u.D.toPre.SecB k α) (h : u.Basis l k σ cls f) (α : u.D.toPre.X) :
    ∃! β, β ∈ Set.range cls ∧ ∃ m, α = β + k • m := by
  obtain ⟨-, h2, h3, -⟩ := h
  obtain ⟨i, m, hi⟩ := h3 α
  refine ⟨cls i, ⟨⟨i, rfl⟩, m, hi⟩, ?_⟩
  rintro _ ⟨⟨i', rfl⟩, m', hi'⟩
  refine h2 i' i ⟨m - m', ?_⟩
  rw [smul_sub, ← add_sub_assoc, ← hi, hi', add_sub_cancel_right]
end GlobalTheory.ZH.GeoModel
