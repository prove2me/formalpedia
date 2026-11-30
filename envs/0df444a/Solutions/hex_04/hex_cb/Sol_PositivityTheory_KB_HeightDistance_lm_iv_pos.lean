-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.lm_iv_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:01:19.926201+00:00
-- url     : https://prove2.me/submissions/924d9132-b9df-416f-8d4d-2dc707238341

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_2a.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionBoundOne
import Definitions.hex_ab.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Detlow
import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Theorems.hex_2a.hex_0f.Thm_PositivityTheory_KB_HeightDistance_matrixTupleDistortion_pos
import Theorems.hex_36.hex_6b.Thm_PositivityTheory_KB_HeightDistance_one_le_lm_one
import Theorems.hex_12.hex_a0.Thm_PositivityTheory_KB_HeightDistance_lm_iv_le
import Theorems.hex_a2.hex_58.Thm_PositivityTheory_KB_HeightDistance_iv_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT Filter Topology
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution [IsTotallyComplex L] (hN : 1 ≤ N) (x : Gp L N) : 0 < lm (iv x) := by
  have h1 := one_le_lm_one (L := L) hN
  have h2 := lm_iv_le hN 1 x
  rw [one_mul, iv_one] at h2
  exact pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h1.trans h2)) (matrixTupleDistortion_pos _).le
end PositivityTheory.KB.HeightDistance
