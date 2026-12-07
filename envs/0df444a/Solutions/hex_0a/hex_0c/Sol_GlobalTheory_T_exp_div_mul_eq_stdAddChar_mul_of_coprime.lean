-- Prove2me | solution 1 for GlobalTheory.T.exp_div_mul_eq_stdAddChar_mul_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:42:11.789523+00:00
-- url     : https://prove2.me/submissions/2d36c9e6-8732-4d02-9de2-da3872065b08

import Mathlib
import Definitions.hex_9e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpDivMulEqStdAddCharMulOfCoprime
import Definitions.hex_3f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OtherInstanceCharacterEqPsiSymmetricArgument
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedFiniteCharacterInverseExpTrace
import Definitions.hex_4b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpDivMulEqStdAddCharMulOfCoprimeStatement
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_ad.hex_9c.Thm_GlobalTheory_exp_two_pi_I_div_mul_eq_stdAddChar_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) [NeZero p] [NeZero q], Nat.Coprime p q → ∀ T : ℤ, Complex.exp (2 * Real.pi * Complex.I * (T : ℂ) / ((p * q : ℕ) : ℂ)) = ZMod.stdAddChar (((q : ZMod p))⁻¹ * (T : ZMod p)) * ZMod.stdAddChar (((p : ZMod q))⁻¹ * (T : ZMod q)) := by
  first | exact @GlobalTheory.exp_two_pi_I_div_mul_eq_stdAddChar_mul | exact GlobalTheory.exp_two_pi_I_div_mul_eq_stdAddChar_mul | (intros; apply GlobalTheory.exp_two_pi_I_div_mul_eq_stdAddChar_mul <;> assumption)
end _root_.GlobalTheory.T
