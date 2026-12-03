-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:28:36.746734+00:00
-- url     : https://prove2.me/submissions/0118e676-a90d-441b-8325-5906d39db39d

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
import Theorems.hex_ca.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Ex_mul_b
import Theorems.hex_74.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Ex_mul_u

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
theorem _root_.solution [Module.Free ℤ X] (h : IsCub θ) {c : X → A} (hc : ∀ χ χ', c (χ + χ') = c χ * c χ') (b : A) :
    ∃ v, Mult θ c b v := by
  let P : Additive (Ex h b) →+ Additive A :=
    MonoidHom.toAdditive (MonoidHom.mk' (fun p : Ex h b => p.b) Ex.mul_b)
  let C : X →+ Additive A := AddMonoidHom.mk' (fun χ => Additive.ofMul (c χ)) (fun χ χ' => by rw [hc]; rfl)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property P.toIntLinearMap C.toIntLinearMap
    (fun a => ⟨Additive.ofMul (⟨Additive.toMul a, 1⟩ : Ex h b), rfl⟩)
  have hb : ∀ χ, (Additive.toMul (s χ)).b = c χ := fun χ => LinearMap.congr_fun hs χ
  refine ⟨fun χ => (Additive.toMul (s χ)).u, ?_, ?_⟩
  · show (Additive.toMul (s 0)).u = 1
    rw [map_zero]; rfl
  · intro χ χ'
    show (Additive.toMul (s (χ + χ'))).u * θ (c χ) (c χ') b = (Additive.toMul (s χ)).u * (Additive.toMul (s χ')).u
    rw [map_add, toMul_add, Ex.mul_u, hb, hb, h.s01 b, h.s12 (c χ) b, inv_mul_cancel_right]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
