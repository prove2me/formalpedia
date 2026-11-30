-- Prove2me | solution 1 for GlobalTheory.FlagHook.KapFormula.iter_pderiv_hookR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:46.993817+00:00
-- url     : https://prove2.me/submissions/b994855f-14a9-411f-bbdf-1fda06ab4e32

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_ae.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormulaStatement
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeVandermondeStatement
import Definitions.hex_b2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumStatement
import Definitions.hex_71.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOtherStatement
import Definitions.hex_9d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchur

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.KapFormula
namespace GlobalTheory.FlagHook.KapFormula
theorem _root_.solution (N k m : ℕ) (i : Fin N) (v : Fin N → ℝ) :
    eval v ((pderiv i)^[m] (hookR N k))
      = ∑ r ∈ range k, (-1 : ℝ) ^ r * eval v ((pderiv i)^[m] (detE (hookRho N k r))) := by
  have : ∀ m : ℕ, (pderiv i)^[m] (hookR N k)
      = ∑ r ∈ range k, C ((-1 : ℝ) ^ r) * (pderiv i)^[m] (detE (hookRho N k r)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [Function.iterate_succ_apply', ih, map_sum, pderiv_C_mul]
  rw [this, map_sum]
  simp only [map_mul, eval_C]
end GlobalTheory.FlagHook.KapFormula
