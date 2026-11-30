-- Prove2me | solution 1 for GlobalTheory.GLm.Cell.mt_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:12:34.566656+00:00
-- url     : https://prove2.me/submissions/f2ff60a5-4f4e-4b68-b49d-fa4b98f87406

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.Cell
theorem _root_.solution {n : ℕ} {M N : Mt g n} (h : ∀ u v, u < n → v < n → entN M u v = entN N u v) : M = N := by
  ext i j
  rw [← entN_fin M, ← entN_fin N]; exact h _ _ i.2 j.2
end GlobalTheory.GLm.Cell
