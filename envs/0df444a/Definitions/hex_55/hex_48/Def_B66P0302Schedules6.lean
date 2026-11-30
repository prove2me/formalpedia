-- Prove2me | Definitions.hex_55.hex_48.Def_B66P0302Schedules6
-- name    : B66P0302Schedules6
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T07:36:43.555757+00:00
-- url     : https://prove2.me/theorems/5548745f-ef57-56ad-aa83-f7faef41f236
-- title:
--   Checked row tables for five-point supports, part 6
-- statement:
--   The finite offset tables tagged 4_13, 4_14, 4_15, 4_16, 5_0. Each table is computed by the same row compiler and its classification result is checked exactly.
-- source:
--   Formalized research result, inventory entry P03-02.

import Definitions.hex_26.hex_77.Def_B66P0302Classification
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Dedup
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace P0302

def case_4_13 : ScheduledPattern := ((4, [(1, true), (10, false), (2, true), (4, true), (8, true)]), ([([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]]), ([1], [[1409], [1410], [1412], [], [1416], [], [], [], [1424], [], [], [], [], [], [], [1440]])], [[([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])]]))

theorem check_4_13 : prunedCheck case_4_13.1 case_4_13.2 = true := by
  decide +kernel

theorem layout_4_13 : fillSchedule case_4_13.1 = case_4_13 := rfl

def case_4_14 : ScheduledPattern := ((4, [(1, true), (12, false), (2, true), (4, true), (8, true)]), ([([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]]), ([1], [[1665], [1666], [1668], [], [1672], [], [], [], [1680], [], [], [], [], [], [], [1696]])], [[([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])]]))

theorem check_4_14 : prunedCheck case_4_14.1 case_4_14.2 = true := by
  decide +kernel

theorem layout_4_14 : fillSchedule case_4_14.1 = case_4_14 := rfl

def case_4_15 : ScheduledPattern := ((4, [(1, true), (14, false), (2, true), (4, true), (8, true)]), ([([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]]), ([1], [[1920], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []])], [[([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])]]))

theorem check_4_15 : prunedCheck case_4_15.1 case_4_15.2 = true := by
  decide +kernel

theorem layout_4_15 : fillSchedule case_4_15.1 = case_4_15 := rfl

def case_4_16 : ScheduledPattern := ((4, [(1, true), (2, true), (12, false), (4, true), (8, true)]), ([([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]]), ([2], [[1793], [1794], [1796], [], [1800], [], [], [], [1808], [], [], [], [], [], [], [1824]])], [[([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])]]))

theorem check_4_16 : prunedCheck case_4_16.1 case_4_16.2 = true := by
  decide +kernel

theorem layout_4_16 : fillSchedule case_4_16.1 = case_4_16 := rfl

def case_5_0 : ScheduledPattern := ((5, [(1, true), (2, true), (4, true), (8, true), (16, true)]), ([([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [[([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])], [([], [[], [60], [58], [57], [54], [53], [51], [15], [46], [45], [43], [23], [39], [27], [29], [30]])]]))

theorem check_5_0 : prunedCheck case_5_0.1 case_5_0.2 = true := by
  decide +kernel

theorem layout_5_0 : fillSchedule case_5_0.1 = case_5_0 := rfl

end P0302


