-- Prove2me | solution 1 for OAI.SingleFold.PellPower.power_bounds
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:14:22.849783+00:00
-- url     : https://prove2.me/submissions/7f8dcaa7-31e0-467c-bce0-be7f4954e222

import Mathlib
import Definitions.hex_5c.hex_db.Def_SingleFold
import Definitions.hex_67.hex_10.Def_OAI_NumberTheory_SingleFold_PolynomialCompiler
import Definitions.hex_2e.hex_ce.Def_OAI_NumberTheory_SingleFold_RationalCodes
import Definitions.hex_7a.hex_75.Def_OAI_NumberTheory_SingleFold_EllipticCoordinates
import Definitions.hex_9b.hex_3c.Def_OAI_NumberTheory_SingleFold_FunctionalCompiler
import Definitions.hex_ff.hex_f3.Def_OAI_NumberTheory_SingleFold_DescentMap
import Definitions.hex_1c.hex_92.Def_OAI_NumberTheory_SingleFold_SquareSupport
import Definitions.hex_3c.hex_a8.Def_OAI_NumberTheory_SingleFold_LocalDescent
import Definitions.hex_24.hex_2d.Def_OAI_NumberTheory_SingleFold_EllipticHeight
import Definitions.hex_bd.hex_5a.Def_OAI_NumberTheory_SingleFold_QuadraticHeight
import Definitions.hex_4f.hex_47.Def_OAI_NumberTheory_SingleFold_FiniteGeneration
import Definitions.hex_b6.hex_d8.Def_OAI_NumberTheory_SingleFold_Rank
import Definitions.hex_94.hex_62.Def_OAI_NumberTheory_SingleFold_Duplication
import Definitions.hex_2f.hex_81.Def_OAI_NumberTheory_SingleFold_Torsion
import Definitions.hex_93.hex_d5.Def_OAI_NumberTheory_SingleFold_EllipticGrowth
import Definitions.hex_3c.hex_2c.Def_OAI_NumberTheory_SingleFold_Pell

open OAI OAI.SingleFold OAI.SingleFold.PellPower
variable {a : ℕ} (ha : 1 < a)


theorem solution (n : ℕ) :
    (2*a-1)^n ≤ Pell.yn ha (n+1) ∧ Pell.yn ha (n+1) ≤ (2*a)^n := by
  induction n with
  | zero => simp [Pell.yn_one]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hs := Pell.yn_succ_succ ha n
    have hm : Pell.yn ha n ≤ Pell.yn ha (n+1) := (Pell.strictMono_y ha (Nat.lt_succ_self n)).le
    have ha1 : 1 ≤ 2 * a := by omega
    constructor
    · rw [pow_succ]
      have : (2*a-1) * Pell.yn ha (n+1) ≤ Pell.yn ha (n+2) := by
        have e : (2*a-1) * Pell.yn ha (n+1) + Pell.yn ha (n+1) = 2*a*Pell.yn ha (n+1) := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha1]
        omega
      calc (2*a-1)^n * (2*a-1) ≤ Pell.yn ha (n+1) * (2*a-1) := Nat.mul_le_mul_right _ ih1
        _ = (2*a-1) * Pell.yn ha (n+1) := mul_comm _ _
        _ ≤ _ := this
    · rw [pow_succ]
      calc Pell.yn ha (n+2) ≤ 2*a*Pell.yn ha (n+1) := by omega
        _ = Pell.yn ha (n+1) * (2*a) := mul_comm _ _
        _ ≤ (2*a)^n * (2*a) := Nat.mul_le_mul_right _ ih2

