-- Prove2me | solution 1 for EWILI2018.figure5_table2_replay
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T02:07:22.24923+00:00
-- url     : https://prove2.me/submissions/f15c6ab5-61cf-4ef9-bcf5-23263584aaf6

import Definitions.hex_df.hex_5f.Def_EWILI2018_SchedulerSpec

set_option autoImplicit false

namespace EWILI2018
open CassandrasLafortune RamadgeWonham.Shared

/-- Figure 5 and Table 2 (p. 5): lines 1–7 reach the published states and line 8 is rejected. -/
theorem _root_.solution :
    (figure5KernelTrace.take 8).filterMap schedulerSpecView = table2Events ∧
    (∀ k : Fin 7,
      schedulerSpec.run (table2Events.take (k.val + 1)) = some (table2States[k])) ∧
    LinuxRV.monitor schedulerSpec schedulerStateEnum schedulerEventEnum table2Events =
      .error (7, schedulerStateEnum .running, schedulerEventEnum .scheduleEntry) ∧
    LinuxRV.monitor schedulerSpec schedulerStateEnum schedulerEventEnum
        (figure5KernelTrace.filterMap schedulerSpecView) =
      .error (7, schedulerStateEnum .running, schedulerEventEnum .scheduleEntry) := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  intro k
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl

end EWILI2018
