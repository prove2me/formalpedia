-- Prove2me | solution 1 for PolytopeDiameterCore.sumFin_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:02:07.174966+00:00
-- url     : https://prove2.me/submissions/3942080f-9a6a-49d7-b0e8-7c957b6c9873

import Definitions.hex_c5.hex_57.Def_PolytopeDiameterCore_82FRE5
import Theorems.hex_02.hex_34.Thm_PolytopeDiameterCore_sumFin_add
import Theorems.hex_2b.hex_f4.Thm_PolytopeDiameterCore_sumFin_const

open PolytopeDiameterCore

theorem solution {m k : Nat} (M : Fin m → Fin k → Int) :
    sumFin (fun i => sumFin (fun j => M i j)) =
      sumFin (fun j => sumFin (fun i => M i j)) := by
  induction m with
  | zero =>
    change (0 : Int) = sumFin (fun _ : Fin k => (0 : Int))
    rw [sumFin_const, Int.mul_zero]
  | succ m ih =>
    change sumFin (fun i : Fin m => sumFin (fun j => M i.castSucc j)) +
           sumFin (fun j => M (Fin.last m) j) =
           sumFin (fun j => sumFin (fun i : Fin m => M i.castSucc j) + M (Fin.last m) j)
    rw [ih (fun i j => M i.castSucc j)]
    exact (sumFin_add _ _).symm
