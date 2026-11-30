-- Prove2me | solution 2 for ChenCapacityTerminals.Exact.headline_oracle_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:53:11.584576+00:00
-- url     : https://prove2.me/submissions/3db4f6af-63fd-43f6-a067-17db9199ddee

import Definitions.hex_72.hex_92.Def_ChenCapacityTerminals_Exact_RootedHeadline
import Theorems.hex_e0.hex_14.Thm_ChenCapacityTerminals_Exact_terminals_rooted_expansion
import Theorems.hex_b2.hex_91.Thm_ChenCapacityTerminals_Exact_pinning_conditioning
import Theorems.hex_2c.hex_d0.Thm_ChenCapacityTerminals_Exact_conditioned_batching
import Theorems.hex_97.hex_e2.Thm_ChenCapacityTerminals_Exact_schedule_and_packing_realization
import Theorems.hex_b5.hex_b9.Thm_ChenCapacityTerminals_Exact_global_reversal_realization
import Theorems.hex_0e.hex_9d.Thm_ChenCapacityTerminals_Exact_exists_lawfulWordOracle

set_option autoImplicit false

open ChenCapacityTerminals.Exact

theorem solution :
    ∃ P : ChenCapacityTerminals.Exact.WordProgram,
      ChenCapacityTerminals.Exact.HeadlineReduction P := by
  obtain ⟨P, hP⟩ := schedule_and_packing_realization
    terminals_rooted_expansion pinning_conditioning conditioned_batching exists_lawfulWordOracle
  exact global_reversal_realization P hP
