-- Prove2me | solution 1 for GlobalTheory.LineSummand.tmul_nsmul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:51:03.883899+00:00
-- url     : https://prove2.me/submissions/4d156a11-7242-4c28-87b0-aa525c01cd68

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_10.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TmulEqZeroOfMemSmulTop
import Theorems.hex_49.hex_7d.Thm_GlobalTheory_Forms_BalSq_mk_apply
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk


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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineSummand
variable {O X k : Type} [CommRing O] [AddCommGroup X] [Module O X] [Field k] {p : ℕ} [CharP k p]
namespace GlobalTheory.LineSummand
theorem _root_.solution (c : k) (y : X) : c ⊗ₜ[ℤ] (p • y) = 0 := by
  show (TensorProduct.mk ℤ k X c) (p • y) = 0
  rw [map_nsmul, TensorProduct.mk_apply, TensorProduct.smul_tmul', nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
    TensorProduct.zero_tmul]
end GlobalTheory.LineSummand
