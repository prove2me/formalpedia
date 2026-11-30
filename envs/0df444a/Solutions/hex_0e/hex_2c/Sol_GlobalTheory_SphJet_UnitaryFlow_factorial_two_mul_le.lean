-- Prove2me | solution 1 for GlobalTheory.SphJet.UnitaryFlow.factorial_two_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:25:24.968931+00:00
-- url     : https://prove2.me/submissions/c2c9c98d-fcb4-4503-8152-ca3026425da8

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFlowCoeffEqOfTaylorSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open GlobalTheory GlobalTheory.SphJet GlobalTheory.SphJet.UnitaryFlow
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.SphJet.UnitaryFlow
theorem _root_.solution (m : ℕ) :
    (((2 * m).factorial : ℕ) : ℝ) ≤ 2 ^ (2 * m) * (m.factorial : ℝ) ^ 2 := by
  have h1 : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    have e := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rwa [show 2 * m - m = m by omega] at e
  have h2 : (2 * m).choose m ≤ 2 ^ (2 * m) := Nat.choose_le_two_pow _ _
  have h3 : (2 * m).factorial ≤ 2 ^ (2 * m) * m.factorial ^ 2 := by
    rw [← h1, sq, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  exact_mod_cast h3
end GlobalTheory.SphJet.UnitaryFlow
