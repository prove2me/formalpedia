-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Wd7.eU_comm_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T21:59:59.302559+00:00
-- url     : https://prove2.me/submissions/501bd43e-49dc-4b56-ab60-0b778c909729

import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_9c.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EntryCommuteTransposedRMatrix
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Theorems.hex_fe.hex_6c.Thm_Formalism_FourierDecayAlt_P_Wd7_eU_apply
import Theorems.hex_34.hex_ec.Thm_Formalism_FourierDecayAlt_P_Wd7_eU_mul_apply
import Theorems.hex_92.hex_16.Thm_Formalism_FourierDecayAlt_P_Wd6_eU_apply
import Theorems.hex_b4.hex_14.Thm_Formalism_FourierDecayAlt_P_Wd6_eU_mul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Wd7
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd
variable {A S : Type} [Ring A] [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.Wd7
theorem _root_.solution {a c : S} (hc : c ≠ a) (i j k l : Fin 2) :
    Commute (eU c i j : SlopeTestRemainingChoices S A) (eU a k l) := by
  show (eU c i j : SlopeTestRemainingChoices S A) * eU a k l = eU a k l * eU c i j
  ext x y
  rw [eU_mul_apply, eU_mul_apply, eU_apply, eU_apply]
  rw [Function.update_of_ne (Ne.symm hc), Function.update_of_ne hc, Function.update_comm hc]
  by_cases h1 : x c = i <;> by_cases h2 : x a = k <;> simp [h1, h2]
end Formalism.FourierDecayAlt.P.Wd7
