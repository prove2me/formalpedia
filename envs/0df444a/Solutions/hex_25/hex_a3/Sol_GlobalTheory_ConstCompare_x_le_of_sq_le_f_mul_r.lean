-- Prove2me | solution 1 for GlobalTheory.ConstCompare.x_le_of_sq_le_f_mul_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:11:20.27947+00:00
-- url     : https://prove2.me/submissions/e63ab68b-7cc6-4b7d-a769-c5363a7c96ef

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstCompare
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7}
namespace GlobalTheory.ConstCompare
theorem _root_.solution (L : SizeData₂ D) (h : L.sc.x ^ 2 ≤ (D.R.f : ℝ) * (D.R.r : ℝ)) : L.sc.x ≤ (D.R.f : ℝ) * D.R.r := by
  have := L.sc.one_lt_alt
  nlinarith
end GlobalTheory.ConstCompare
