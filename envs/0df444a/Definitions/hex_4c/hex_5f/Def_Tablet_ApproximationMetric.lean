-- Prove2me | Definitions.hex_4c.hex_5f.Def_Tablet_ApproximationMetric
-- name    : Tablet_ApproximationMetric
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:45:23.491271+00:00
-- url     : https://prove2.me/theorems/4c5f91e4-986b-5665-bee2-d5adb1f6b918
-- title:
--   Approximation Metric
-- statement:
--   Definitions and structural lemmas for Approximation Metric, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/ApproximationMetric.lean

import Definitions.hex_07.hex_af.Def_Tablet_MetricCurrent1
import Definitions.hex_0b.hex_94.Def_Tablet_BoundaryZero
import Definitions.hex_a5.hex_eb.Def_Tablet_GeodesicPairing
import Definitions.hex_b9.hex_24.Def_Tablet_MassSupFormula
import Definitions.hex_e1.hex_69.Def_Tablet_PaoliniStepanovExists
import Definitions.hex_e2.hex_88.Def_Tablet_BBAssertion
import Definitions.hex_44.hex_6e.Def_Tablet_SurgeryEta
import Definitions.hex_fd.hex_d4.Def_Tablet_IsClosedCurve
import Definitions.hex_78.hex_04.Def_Tablet_IsPiecewiseGeodesic
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_4c.hex_c2.Def_Tablet_curveMeasure
import Definitions.hex_7d.hex_8e.Def_Tablet_morreyNorm
import Theorems.hex_92.hex_08.Thm_BBAssertion
import Theorems.hex_91.hex_07.Thm_SurgeryEta

set_option autoImplicit false
open Set Filter Finset MeasureTheory ENNReal


