-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms.herm_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:45:25.95821+00:00
-- url     : https://prove2.me/submissions/c143ac86-8b6e-40d2-991c-e2c90db8b35d

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_65.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CMCurveHermitianForms
import Theorems.hex_13.hex_5b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CMCurveHermitianForms_cmHost_bar_halfIntegerGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E}
namespace GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms
theorem _root_.solution (D : Datum H) (x y : D.La) : (herm D y x : 𝓞 E) = H.bar (herm D x y : 𝓞 E) := by
  have hb : H.bar H.w0 = 1 - H.w0 := cmHost_bar_halfIntegerGenerator H
  have sk : ∀ a b, D.EF a b = - D.EF b a := fun a b => by
    have := D.alt (a + b)
    simp only [map_add, LinearMap.add_apply, D.alt] at this
    linarith
  have h1 : D.EF (H.w0 • y) x = D.EF (H.w0 • x) y - D.EF x y := by
    rw [D.adj, hb, sk y, sub_smul, one_smul, map_sub, LinearMap.sub_apply]; ring
  simp only [herm, wz, h1, sk y x]
  simp [hb]
  ring
end GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms
