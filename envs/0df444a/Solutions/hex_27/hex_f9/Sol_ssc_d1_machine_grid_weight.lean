-- Prove2me | solution 1 for ssc_d1_machine_grid_weight
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:40.071646+00:00
-- url     : https://prove2.me/submissions/c06c9982-88d4-4e46-8399-cf6f6afe6989

import Definitions.hex_4e.hex_68.Def_SscGridWeightMachine
import Theorems.hex_60.hex_23.Thm_ssc_tm_binary_function
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic
import Theorems.hex_bc.hex_16.Thm_ssc_d1_tower_arithmetic
import Theorems.hex_8c.hex_80.Thm_ssc_d1_integral_port
import Theorems.hex_31.hex_03.Thm_ssc_d1_grid_coefficients

open Ssc Ssc.D1

theorem solution :
    ∃ (states : ℕ) (M : Machine states) (D : ℕ),0<D ∧ ∀ (a d k p : ℕ) (c h r : Grid a) (w : Fin (d+1)→Bool)
      (z : SampleBlock d k (p+1)),let input := (GridWeightMachine.input c h r w z).map Ssc.bit
      let low := RingCode.bitVector (p:=p+1) w
      let ops := RingCode.tower (t:=k) (p+1) low
      ∃ t≤(input.length+2)^D,HaltsUsing M input (fun out=>out=(TapeCodec.block d k (p+1)).write
        (ops.gridEvaluation (p+1) (RingCode.towerScalar low) c h r z)) t ((input.length+2)^D) := by
  let sound : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p _
  let f := fun raw=>GridSample.horner (GridWeightMachine.arguments (GridWeightMachine.raw raw))
  let F : WordCode.WordFunction.Routine (fun s : WordCode.Store 1=>f (s 0)) := GridWeightMachine.machine sound
  obtain ⟨q,M,D,pos,verified⟩ := ssc_tm_binary_function (f:=f) F
  refine ⟨q,M,D,pos,?_⟩; intro a d k p c h r w z
  have odd := GridSample.gridOdd c h r (integralPortShift c h (some r))
    ((ssc_d1_grid_coefficients c h r).trans (ssc_d1_integral_port c h r).symm)
  have run := verified (GridWeightMachine.input c h r w z)
  dsimp only [f] at run
  rw [GridWeightMachine.correct ssc_d1_tower_arithmetic c h r w odd z] at run
  exact run
