-- Prove2me | solution 1 for MechanismStoppingDualityCore.qSumFin_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:08:57.092262+00:00
-- url     : https://prove2.me/submissions/b215ef78-6821-4dbc-901b-1b876a0616c7

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM
import Theorems.hex_77.hex_67.Thm_MechanismStoppingDualityCore_qAdd_congr
import Theorems.hex_ea.hex_7e.Thm_MechanismStoppingDualityCore_qEq_refl
import Theorems.hex_1e.hex_65.Thm_MechanismStoppingDualityCore_qEq_symm
import Theorems.hex_c7.hex_30.Thm_MechanismStoppingDualityCore_qEq_trans
import Theorems.hex_48.hex_eb.Thm_MechanismStoppingDualityCore_qMul_add
import Theorems.hex_17.hex_30.Thm_MechanismStoppingDualityCore_qMul_zero_right

open MechanismStoppingDualityCore

theorem solution (c : RatQ) (f : Nat → RatQ) (n : Nat) :
    qEq (qSumFin (fun k => qMul c (f k)) n) (qMul c (qSumFin f n)) := by
  induction n with
  | zero => exact qEq_symm (qMul_zero_right c)
  | succ n ih =>
      unfold qSumFin
      exact qEq_trans (qAdd_congr ih (qEq_refl _)) (qEq_symm (qMul_add c _ _))
