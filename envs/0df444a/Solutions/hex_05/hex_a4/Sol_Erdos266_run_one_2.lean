-- Prove2me | solution 2 for Erdos266.run_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:50:59.890516+00:00
-- url     : https://prove2.me/submissions/67553a99-7481-4b26-97ba-e4387881c5fd

module
public import Definitions.hex_3f.hex_48.Def_Erdos266_Recursion
public import Definitions.hex_9a.hex_82.Def_Erdos266_Reduction
public import Definitions.hex_65.hex_f3.Def_Erdos266_Convergence
set_option autoImplicit false
@[expose] public section
public section
open Erdos266
open Finset Filter Topology
theorem solution : run 1 = initSt := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
