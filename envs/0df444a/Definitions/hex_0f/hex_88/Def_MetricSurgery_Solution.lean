-- Prove2me | Definitions.hex_0f.hex_88.Def_MetricSurgery_Solution
-- name    : MetricSurgery_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:54:10.799343+00:00
-- url     : https://prove2.me/theorems/0f888200-daee-54e2-8278-93ac9531378d
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Solution.lean

import Definitions.hex_4c.hex_5f.Def_Tablet_ApproximationMetric
import Definitions.hex_e2.hex_88.Def_Tablet_BBAssertion
import Definitions.hex_44.hex_6e.Def_Tablet_SurgeryEta
import Definitions.hex_ab.hex_22.Def_Tablet_C1SmallBall
import Definitions.hex_73.hex_8c.Def_Tablet_EtaRepeats
import Theorems.hex_95.hex_f3.Thm_ApproximationMetric
import Theorems.hex_92.hex_08.Thm_BBAssertion
import Theorems.hex_8e.hex_9e.Thm_C1SmallBall
import Theorems.hex_31.hex_b1.Thm_EtaRepeats
import Theorems.hex_91.hex_07.Thm_SurgeryEta

set_option autoImplicit false
open Set Filter Finset MeasureTheory ENNReal
namespace AtomicDecomposition
end AtomicDecomposition


