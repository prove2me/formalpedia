-- Prove2me | Definitions.hex_7e.hex_cd.Def_Tablet_BasicCutResolutionAtBreakpoints
-- name    : Tablet_BasicCutResolutionAtBreakpoints
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:14:34.86487+00:00
-- url     : https://prove2.me/theorems/7ecd592f-1e7d-5914-b3a9-fa23eaa5da2a
-- title:
--   Basic Cut Resolution At Breakpoints
-- statement:
--   Definitions and structural lemmas for Basic Cut Resolution At Breakpoints, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/BasicCutResolutionAtBreakpoints.lean

import Definitions.hex_33.hex_b7.Def_Tablet_BasicCut
import Definitions.hex_ea.hex_f5.Def_Tablet_smallPieceCount
import Definitions.hex_02.hex_15.Def_Tablet_RestrictPiecewiseGeodesic
import Definitions.hex_e0.hex_6f.Def_Tablet_ConcatGeodesicResolution
import Definitions.hex_8f.hex_dd.Def_Tablet_GeodesicIsPiecewiseGeodesic
import Definitions.hex_3e.hex_c5.Def_Tablet_CurveConcatEndpoints
import Definitions.hex_02.hex_64.Def_Tablet_curveRestrict
import Definitions.hex_31.hex_de.Def_Tablet_curveWrapRestrict
import Definitions.hex_de.hex_a4.Def_Tablet_SubResolutionShortEdgeCount
import Definitions.hex_23.hex_60.Def_Tablet_ConcatResolutionShortEdgeCount
import Theorems.hex_fb.hex_ad.Thm_ConcatGeodesicResolution
import Theorems.hex_76.hex_ca.Thm_ConcatResolutionShortEdgeCount
import Theorems.hex_3c.hex_fc.Thm_CurveConcatEndpoints
import Theorems.hex_49.hex_78.Thm_GeodesicIsPiecewiseGeodesic
import Theorems.hex_2f.hex_fd.Thm_RestrictPiecewiseGeodesic
import Theorems.hex_c1.hex_10.Thm_SubResolutionShortEdgeCount

set_option autoImplicit false
open Set


