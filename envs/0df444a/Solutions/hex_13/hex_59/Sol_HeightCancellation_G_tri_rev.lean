-- Prove2me | solution 1 for HeightCancellation.G.tri_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:59:48.896232+00:00
-- url     : https://prove2.me/submissions/47f90fcd-0cca-4fed-b39b-69d10142c074

import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
import Definitions.hex_15.hex_38.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_DetInvNe
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HeightCancellation HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
variable {F : Type} [Field F] {r : ℕ}
namespace HeightCancellation.G
theorem _root_.solution {U : Matrix (Fin r) (Fin r) F} (hU : U.BlockTriangular id) (hd : U.det ≠ 0) :
    (Uᵀ⁻¹.submatrix Fin.rev Fin.rev).BlockTriangular id := by
  letI := Matrix.invertibleOfIsUnitDet U hd.isUnit
  intro a b h
  rw [← Matrix.transpose_nonsing_inv]
  exact blockTriangular_inv_of_blockTriangular hU (show a.rev < b.rev from Fin.rev_lt_rev.2 h)
end HeightCancellation.G
