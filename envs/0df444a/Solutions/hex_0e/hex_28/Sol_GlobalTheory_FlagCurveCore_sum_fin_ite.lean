-- Prove2me | solution 1 for GlobalTheory.FlagCurveCore.sum_fin_ite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:13:45.960839+00:00
-- url     : https://prove2.me/submissions/baadb4a1-3fce-4bbb-8682-8a12ee552018

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve GlobalTheory.FlagFormDeg Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurveCore
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagCurveCore
theorem _root_.solution (p : ℕ → Prop) [DecidablePred p] (l u : ℕ) (h : ∀ b, (b < N ∧ p b) ↔ (l ≤ b ∧ b < u)) :
    ∑ b : Fin N, (if p b then 1 else 0 : ℕ) = u - l := by
  rw [Fin.sum_univ_eq_sum_range (fun b => if p b then 1 else 0), ← Finset.card_filter, ← Nat.card_Ico]
  congr 1
  ext b
  simp [h]
end GlobalTheory.FlagCurveCore
