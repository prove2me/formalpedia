-- Prove2me | solution 1 for GlobalTheory.RedForm.bilin_skew_of_alt
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:19:56.668013+00:00
-- url     : https://prove2.me/submissions/60490986-2da6-4718-b292-4a5e4049cd51

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_0c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open scoped TensorProduct
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame
open GlobalTheory GlobalTheory.RedForm
theorem _root_.solution {M : Type} [AddCommGroup M] (B : LinearMap.BilinForm ℤ M) (halt : ∀ x, B x x = 0)
    (x y : M) : B x y = - B y x := by
  have := halt (x + y)
  simp only [map_add, LinearMap.add_apply, halt] at this
  linear_combination this
