-- Prove2me | solution 1 for GlobalTheory.MultinomCoeff.mono_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:13:09.46874+00:00
-- url     : https://prove2.me/submissions/4792f0e9-bc93-418f-8b71-9e0700e0cbe5

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_69.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
open GlobalTheory GlobalTheory.MultinomCoeff
namespace GlobalTheory.MultinomCoeff
theorem _root_.solution {σ : Type} [DecidableEq σ] (T : Finset σ) (x : σ) :
    mono T x = if x ∈ T then 1 else 0 := by
  unfold mono
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]
end GlobalTheory.MultinomCoeff
