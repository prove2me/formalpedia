-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:26:01.114116+00:00
-- url     : https://prove2.me/submissions/2e413ca3-80a0-442f-84a1-e44f1b06266c

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
variable {h : IsCub θ} {c : A}
variable {X : Type} [AddCommGroup X]
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution [Module.Free ℤ X] {n : ℕ} (hU : ∀ u : U, ∃ r, r ^ n = u) (l : X → U) (hl : ∀ χ χ', l (χ + χ') = l χ * l χ') :
    ∃ ro : X → U, (∀ χ χ', ro (χ + χ') = ro χ * ro χ') ∧ ∀ χ, ro χ ^ n = l χ := by
  let P : Additive U →+ Additive U := MonoidHom.toAdditive (powMonoidHom n)
  let L : X →+ Additive U := AddMonoidHom.mk' (fun χ => Additive.ofMul (l χ)) (fun χ χ' => by rw [hl]; rfl)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property P.toIntLinearMap L.toIntLinearMap
    (fun a => by obtain ⟨r, hr⟩ := hU (Additive.toMul a); exact ⟨Additive.ofMul r, hr⟩)
  refine ⟨fun χ => Additive.toMul (s χ), fun χ χ' => ?_, fun χ => LinearMap.congr_fun hs χ⟩
  show Additive.toMul (s (χ + χ')) = Additive.toMul (s χ) * Additive.toMul (s χ')
  rw [map_add, toMul_add]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
