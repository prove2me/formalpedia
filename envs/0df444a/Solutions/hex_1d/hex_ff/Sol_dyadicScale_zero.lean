-- Prove2me | solution 1 for dyadicScale_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:09:20.227343+00:00
-- url     : https://prove2.me/submissions/10876ced-0a90-42c1-ad54-7ad8e5d1b78b

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining

set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution (D : ℝ) : dyadicScale D 0 = D := by
  unfold dyadicScale
  simp
