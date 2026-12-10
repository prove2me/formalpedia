-- Prove2me | solution 1 for StrassenSpectrumObstruction.listSum_listProd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:42:16.538426+00:00
-- url     : https://prove2.me/submissions/b3b081f7-9972-4fd9-8005-fc9966f708da

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP
import Theorems.hex_75.hex_bb.Thm_StrassenSpectrumObstruction_listSum_append
import Theorems.hex_dc.hex_2d.Thm_StrassenSpectrumObstruction_mul_listSum

open StrassenSpectrumObstruction

theorem solution {S : Type} (R : StrassenSemiring S) :
    ∀ (xs ys : List S), listSum R (listProd R xs ys) = R.mul (listSum R xs) (listSum R ys)
  | [], ys => by
      simp only [listProd, listSum]
      rw [R.zero_mul]
  | x :: xs, ys => by
      simp only [listProd, listSum]
      rw [listSum_append, ← mul_listSum, solution R xs ys]
      rw [R.mul_comm (R.add x (listSum R xs)), R.left_distrib,
          R.mul_comm (listSum R ys) x, R.mul_comm (listSum R ys) (listSum R xs)]
