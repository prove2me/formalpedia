-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.GC.wchart_top_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:56:52.627585+00:00
-- url     : https://prove2.me/submissions/21b370e8-7e42-4789-9b34-4497d4f4523d

import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_69.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadTie
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.GC
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi IsLocalRing
namespace ReciprocityTheory.ChartRestriction.G.DVR.GC
theorem _root_.solution {X Y Z : Scheme.{0}} (L : LB X) {K : Type} [Fintype K] (φ : K → (Y ⟶ X))
    (g : Z ⟶ Y) (j : K → L.ι) (hU : LB.wchart L φ j = ⊤) : LB.wchart L (fun k => g ≫ φ k) j = ⊤ := by
  refine top_unique fun x _ => ?_
  have hx : g.base x ∈ LB.wchart L φ j := by rw [hU]; trivial
  change x ∈ ⋂ k, (g ≫ φ k).base ⁻¹' (L.U (j k) : Set X)
  change g.base x ∈ ⋂ k, (φ k).base ⁻¹' (L.U (j k) : Set X) at hx
  rw [Set.mem_iInter] at hx ⊢
  intro k
  simpa using hx k
end ReciprocityTheory.ChartRestriction.G.DVR.GC
