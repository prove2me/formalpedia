-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.TiledBoundaries.Bn_repr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:59:04.963816+00:00
-- url     : https://prove2.me/submissions/83f1ab20-35c1-460f-9e9a-591af496eb3c

import Definitions.hex_f2.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TiledBoundaries_PointwiseNormSqPullbackTensorEqProd
import Definitions.hex_94.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TiledBoundaries_MemSpanBn
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.TiledBoundaries
open ReciprocityTheory.ChartRestriction.G.I2 MeasureTheory Complex Module
noncomputable section
variable {E : Type} [Field E] [NumberField E]
theorem solution (X : PT E) (n : ℕ) (v : Fin n → Vsp X.dim) (k : Fin n)
    (i : Fin (2 * Fintype.card (Idx X.dim))) : (Bn X n).repr v ⟨k, i⟩ = X.b.repr (v k) i := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
