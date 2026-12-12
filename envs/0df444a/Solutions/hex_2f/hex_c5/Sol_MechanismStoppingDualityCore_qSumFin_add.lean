-- Prove2me | solution 1 for MechanismStoppingDualityCore.qSumFin_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:08:40.538764+00:00
-- url     : https://prove2.me/submissions/2930ca25-a3f6-4c66-a634-89ba41e48d33

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM
import Theorems.hex_77.hex_67.Thm_MechanismStoppingDualityCore_qAdd_congr
import Theorems.hex_cd.hex_32.Thm_MechanismStoppingDualityCore_qAdd_zero_right
import Theorems.hex_ea.hex_7e.Thm_MechanismStoppingDualityCore_qEq_refl
import Theorems.hex_1e.hex_65.Thm_MechanismStoppingDualityCore_qEq_symm
import Theorems.hex_c7.hex_30.Thm_MechanismStoppingDualityCore_qEq_trans

open MechanismStoppingDualityCore

theorem solution (f g : Nat → RatQ) (n : Nat) :
    qEq (qSumFin (fun k => qAdd (f k) (g k)) n) (qAdd (qSumFin f n) (qSumFin g n)) := by
  induction n with
  | zero => exact qEq_symm (qAdd_zero_right qZero)
  | succ n ih =>
      unfold qSumFin
      have h1 := qAdd_congr ih (qEq_refl (qAdd (f n) (g n)))
      apply qEq_trans h1
      simp only [qEq, qAdd, Int.natCast_mul]; grind
