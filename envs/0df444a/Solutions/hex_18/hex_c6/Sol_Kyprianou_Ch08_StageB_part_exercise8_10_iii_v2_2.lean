-- Prove2me | solution 2 for Kyprianou.Ch08.StageB.part_exercise8_10_iii_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:26:29.933536+00:00
-- url     : https://prove2.me/submissions/cf6e1213-dcbb-4132-9b44-033c4f488808

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_98.hex_e6.Thm_Kyprianou_Ch08_StageB_part_exercise8_10_ii_v3
import Theorems.hex_71.hex_e4.Thm_Kyprianou_Ch08_StageB_p2m810_last_exit_restart_kernel
import Theorems.hex_ef.hex_79.Thm_Kyprianou_Ch08_StageB_p2m810_restart_kernel_pointwise_exponential

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : exercise8_10_iii := by
  intro Ω mΩ P hP D ψ W hψ hW hDrift
  obtain ⟨d, hd, hlt, _, _⟩ := part_exercise8_10_ii_v3 Ω P D ψ W hψ hW hDrift
  refine ⟨d, hd, ?_⟩
  intro q y hq hy
  rw [p2m810_last_exit_restart_kernel Ω P D q y hq hy hDrift, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [D.levy.cadlag_ae] with ω hω
  exact p2m810_restart_kernel_pointwise_exponential Ω P D.X ω q y (Phi ψ q)
    (d * deriv (Phi ψ) q) (fun t => (hω t).1) (fun x hx => hlt q x hq hx)
