-- Prove2me | solution 1 for GlobalTheory.T.isClassFunction_bernsteinZelevinskyDerivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:48:24.157328+00:00
-- url     : https://prove2.me/submissions/94536826-3ca3-40cb-b8d4-c1ffb40f516b

import Mathlib
import Definitions.hex_9a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClassFunctionBernsteinZelevinskyDerivative
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_cb.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClassFunctionBernsteinZelevinskyDerivativeStatement
import Theorems.hex_d4.hex_d4.Thm_GlobalTheory_GLm_DerClass_isClass_der


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ) (i n : ℕ) (F : Gn g n → ℂ), i < n → IsMirClass F → IsClass (der ψ i F) := by
  first | exact @GlobalTheory.GLm.DerClass.isClass_der | exact GlobalTheory.GLm.DerClass.isClass_der | (intros; apply GlobalTheory.GLm.DerClass.isClass_der <;> assumption)
end _root_.GlobalTheory.T
