-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.lm_tp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:51:49.561781+00:00
-- url     : https://prove2.me/submissions/c9b4baa9-3603-4b00-9e80-0f892af878ec

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_2a.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionBoundOne
import Definitions.hex_ab.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Detlow
import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Theorems.hex_7b.hex_63.Thm_PositivityTheory_KB_HeightDistance_lm_mul_le
import Theorems.hex_06.hex_77.Thm_PositivityTheory_KB_HeightDistance_tp_mul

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
theorem _root_.solution (hN : 1 ≤ N) (x g : Gp L N) : lm (tp x) ≤ dist1 (tp g⁻¹) * lm (tp (x * g)) := by
  have h := tp_mul (x * g) g⁻¹
  rw [mul_inv_cancel_right] at h
  rw [h]
  exact lm_mul_le hN _ _
end PositivityTheory.KB.HeightDistance
