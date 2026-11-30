-- Prove2me | Definitions.hex_15.hex_a7.Def_Tablet_ArcDeltaEpsNCount
-- name    : Tablet_ArcDeltaEpsNCount
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:08:35.535799+00:00
-- url     : https://prove2.me/theorems/15a7a850-76b4-5f21-85dd-e7a726610c77
-- title:
--   Arc Delta Eps NCount
-- statement:
--   Definitions and structural lemmas for Arc Delta Eps NCount, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/ArcDeltaEpsNCount.lean

import Definitions.hex_e7.hex_b5.Def_Tablet_curveArc
import Definitions.hex_b1.hex_8a.Def_Tablet_IsDeltaEpsN
import Definitions.hex_fe.hex_8c.Def_Tablet_ArcGeodesicResolution
import Definitions.hex_02.hex_15.Def_Tablet_RestrictPiecewiseGeodesic
import Definitions.hex_ed.hex_cb.Def_Tablet_ClampedLinearShortEdgeCount
import Definitions.hex_6c.hex_58.Def_Tablet_ShiftedBreakpointShortEdgeCount
import Definitions.hex_26.hex_b0.Def_Tablet_SplicedBreakpointShortEdgeCount
import Theorems.hex_4c.hex_f4.Thm_ArcGeodesicResolution
import Theorems.hex_e7.hex_27.Thm_ClampedLinearShortEdgeCount
import Theorems.hex_2f.hex_fd.Thm_RestrictPiecewiseGeodesic
import Theorems.hex_45.hex_1b.Thm_ShiftedBreakpointShortEdgeCount
import Theorems.hex_31.hex_e8.Thm_SplicedBreakpointShortEdgeCount

set_option autoImplicit false
open Set


