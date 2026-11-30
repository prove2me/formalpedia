-- Prove2me | solution 1 for GlobalTheory.OrbitTerm.mul_oneInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:23:14.261037+00:00
-- url     : https://prove2.me/submissions/b7eeb8f6-6798-400d-ac0a-fab8b068dbaa

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Theorems.hex_38.hex_4b.Thm_GlobalTheory_OrbitTerm_of_oneInf
import Theorems.hex_3c.hex_09.Thm_GlobalTheory_OrbitTerm_of_mul
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_OrbitTerm_matInf_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.OrbitTerm
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.OrbitTerm
theorem _root_.solution (x : MatInf E j) : x * oneInf E j = x :=
  matInf_ext fun w => by rw [of_mul, of_oneInf, Matrix.mul_one]
end GlobalTheory.OrbitTerm
