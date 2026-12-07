-- Prove2me | solution 2 for GlobalTheory.CMLattice.conjugate_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:02:21.450674+00:00
-- url     : https://prove2.me/submissions/92dd3bf2-5b58-4389-86f4-23b2dc55e3ea

import Mathlib
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_06.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_EqTopOfForallEmbAllMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory GlobalTheory.CMLattice
noncomputable section
variable {E : Type} [Field E] [NumberField E]
omit [NumberField E]
theorem solution (τ : E →+* ℂ) :
    ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
