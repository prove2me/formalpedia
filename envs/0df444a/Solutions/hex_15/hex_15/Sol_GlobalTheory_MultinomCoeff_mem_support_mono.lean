-- Prove2me | solution 1 for GlobalTheory.MultinomCoeff.mem_support_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:32:35.332945+00:00
-- url     : https://prove2.me/submissions/b6200fb0-06d6-4c22-a976-72f45dbbc511

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_69.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorial
import Theorems.hex_09.hex_78.Thm_GlobalTheory_MultinomCoeff_mono_apply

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
theorem _root_.solution {σ : Type} [DecidableEq σ] (T : Finset σ) (s : σ) :
    s ∈ (mono T).support ↔ s ∈ T := by
  rw [Finsupp.mem_support_iff, mono_apply]; split_ifs with h <;> simp [h]
end GlobalTheory.MultinomCoeff
