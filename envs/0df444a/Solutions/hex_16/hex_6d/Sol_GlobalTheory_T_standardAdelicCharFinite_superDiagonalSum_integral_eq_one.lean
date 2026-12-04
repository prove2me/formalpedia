-- Prove2me | solution 1 for GlobalTheory.T.standardAdelicCharFinite_superDiagonalSum_integral_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:56:47.974832+00:00
-- url     : https://prove2.me/submissions/cf273ae9-970d-4700-8634-1025140c79ea

import Mathlib
import Definitions.hex_b9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharFiniteSuperDiagonalSumIntegral
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_6b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharFiniteSuperDiagonalSumIntegralStatement
import Theorems.hex_82.hex_6a.Thm_GlobalTheory_WhitBump_psiFin_superDiag_eq_one_of_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) (u : GL (Fin n) (Af E)), u ∈ GlobalTheory.SmGL.unipB (Af E) (Fin n) → u ∈ GroundTheory.Automorphic.AdelicGLn.integralFiniteGL E n → psiFin (GlobalTheory.Whittaker.superDiag u) = 1 := by
  first | exact @GlobalTheory.WhitBump.psiFin_superDiag_eq_one_of_integral | exact GlobalTheory.WhitBump.psiFin_superDiag_eq_one_of_integral | (intros; apply GlobalTheory.WhitBump.psiFin_superDiag_eq_one_of_integral <;> assumption)
end _root_.GlobalTheory.T
