-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.lm_iv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:51:46.722315+00:00
-- url     : https://prove2.me/submissions/87cdef9c-ee8b-48a0-90dd-bec969f7f10c

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_2a.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionBoundOne
import Definitions.hex_ab.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Detlow
import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Theorems.hex_7b.hex_63.Thm_PositivityTheory_KB_HeightDistance_lm_mul_le
import Theorems.hex_df.hex_38.Thm_PositivityTheory_KB_HeightDistance_iv_mul
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT Filter Topology
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution (hN : 1 ≤ N) (x g : Gp L N) :
    lm (iv x) ≤ dist1 (fun w => ((g w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) * lm (iv (x * g)) := by
  have h := iv_mul (x * g) g⁻¹
  have e : iv g⁻¹ = fun w => ((g w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := by
    funext w
    simp [iv]
  rw [mul_inv_cancel_right, e] at h
  rw [h]
  exact lm_mul_le hN _ _
end PositivityTheory.KB.HeightDistance
