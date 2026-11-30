-- Prove2me | solution 1 for Formalism.MainNotions.S.LevR.Ctx.ee_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:40:28.814419+00:00
-- url     : https://prove2.me/submissions/04898268-9e06-4a52-9cbb-dc4ce3cdc0a5

import Definitions.hex_da.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliarySlotStates
import Definitions.hex_93.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedMirrorLevelOperator
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_84.hex_b3.Thm_Formalism_MainNotions_S_LevR_Ctx_ee_nil_mem
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LevR
open Formalism.QuantumDeterminants
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
open Formalism.MainNotions.S.LevR.Ctx
variable {B : Base E} {r : ℕ} {C : Ctx B r} {SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E} {b : Bool}
namespace Formalism.MainNotions.S.LevR.Ctx
theorem _root_.solution : ∀ (w : List (Bool × ℝ)) (Y : ℂ), IsEePM C SS true w.length (C.ee SS w Y)
  | [], Y => ee_nil_mem Y
  | (true, ya) :: w, Y => by
      rw [Ctx.ee]
      refine IsEePM.blk _ fun i j => ?_
      fin_cases i <;> fin_cases j
      · exact IsEePM.add (IsEePM.sub (solution w Y) (IsEePM.smul _ (IsEePM.sub (solution w Y) (solution w ya))))
          (IsEePM.tt rfl)
      · exact IsEePM.scal _
      · exact IsEePM.zero
      · exact IsEePM.mul (IsEePM.cst _) (IsEePM.mul (solution w Y) (IsEePM.cst _))
  | (false, yb) :: w, Y => by
      rw [Ctx.ee]
      refine IsEePM.blk _ fun i j => ?_
      fin_cases i <;> fin_cases j
      · exact solution w Y
      · exact IsEePM.zero
      · exact IsEePM.smul _ (IsEePM.mul (IsEePM.cst _) (IsEePM.cst _))
      · exact IsEePM.add (IsEePM.sub (IsEePM.mul (IsEePM.cst _) (IsEePM.mul (solution w Y) (IsEePM.cst _)))
          (IsEePM.smul _ (IsEePM.sub (solution w Y) (solution w yb)))) (IsEePM.tt rfl)
end Formalism.MainNotions.S.LevR.Ctx
