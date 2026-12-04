-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.interOn_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:09:38.383481+00:00
-- url     : https://prove2.me/submissions/405228ab-f13c-4cfa-91f6-3b5195af1753

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Theorems.hex_7b.hex_70.Thm_GlobalTheory_ProjVar_Var_interOn_eq_multiDiff
import Theorems.hex_c3.hex_57.Thm_GlobalTheory_ProjVar_Var_diffVanish_chiOn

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
variable {Y}
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution {Z : Y.Cl} {d : ℕ} (hd : topologicalKrullDim (Z : Set Y.X) ≤ d)
    (Δ : Fin (d + 1) → Y.Dv) : Y.interOn Z Δ = 0 := by
  rw [interOn_eq_multiDiff, diffVanish_chiOn hd Δ, Pi.zero_apply]
end GlobalTheory.ProjVar.Var
