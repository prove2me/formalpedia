-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_dense_boundaries_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T15:41:41.431164+00:00
-- url     : https://prove2.me/submissions/91165569-60ee-4836-986b-e8781a6471a7

import Theorems.hex_c6.hex_fc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_replay_entry_specifications_part
import Theorems.hex_10.hex_f2.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_driver_specifications_part
import Theorems.hex_52.hex_db.Thm_AdaptiveRefresh_Main_Reduction_scheduler_boot_parked_specifications_part
import Theorems.hex_ea.hex_31.Thm_AdaptiveRefresh_Main_Reduction_scheduler_published_boundary_specifications_part

open AdaptiveRefresh.Main.Reduction

private abbrev propositionOf {P : Prop} (_ : P) : Prop := P

set_option linter.defProp false in
private def denseBoundaryWitness :=
  And.intro scheduler_initial_replay_entry_specifications_part
    (And.intro scheduler_dense_driver_specifications_part
      (And.intro scheduler_boot_parked_specifications_part
        scheduler_published_boundary_specifications_part))

theorem solution : propositionOf denseBoundaryWitness := denseBoundaryWitness

#print axioms solution
