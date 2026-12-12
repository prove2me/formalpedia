-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.sumFin_double_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:31:08.730799+00:00
-- url     : https://prove2.me/submissions/52082f2a-ae39-4ee1-a7ea-bf198f8cea4e

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
import Theorems.hex_a3.hex_3d.Thm_HypercubeBirkhoffGapV3_sumFin_add
import Theorems.hex_d1.hex_f5.Thm_HypercubeBirkhoffGapV3_sumFin_scale

open HypercubeBirkhoffGapV3

theorem solution (f g : Nat → Int) (m : Nat) :
    sumFin (fun i => sumFin (fun j => f i * g j) m) m = sumFin f m * sumFin g m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    have hsplit : sumFin (fun i => sumFin (fun j => f i * g j) (m + 1)) m =
        sumFin (fun i => sumFin (fun j => f i * g j) m) m +
        sumFin (fun i => f i * g m) m := by
      have hfun : (fun i => sumFin (fun j => f i * g j) (m + 1)) =
          (fun i => sumFin (fun j => f i * g j) m + f i * g m) := rfl
      rw [hfun, sumFin_add]
    rw [sumFin, hsplit, ih]
    have hr1 : sumFin (fun i => f i * g m) m = sumFin f m * g m := by
      have : (fun i => f i * g m) = (fun i => g m * f i) := funext (fun i => by grind)
      rw [this, sumFin_scale]; grind
    have hr2 : sumFin (fun j => f m * g j) (m + 1) = f m * sumFin g m + f m * g m := by
      rw [sumFin, sumFin_scale]
    rw [hr1, hr2]; simp only [sumFin]; grind
