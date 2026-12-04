-- Prove2me | solution 1 for HeightCancellation.G.tinv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:16:49.039131+00:00
-- url     : https://prove2.me/submissions/b19dcc82-379e-49e0-b914-4a821c7ea821

import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
import Definitions.hex_15.hex_38.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_DetInvNe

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
theorem _root_.solution (A B : Matrix (Fin r) (Fin r) F) : (A * B)ᵀ⁻¹ = Aᵀ⁻¹ * Bᵀ⁻¹ := by
  rw [Matrix.transpose_mul, Matrix.mul_inv_rev]
end HeightCancellation.G
