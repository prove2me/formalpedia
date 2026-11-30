-- Prove2me | Definitions.hex_a4.hex_c8.Def_Tablet_BasicCutResolutionGeneral
-- name    : Tablet_BasicCutResolutionGeneral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:07:25.206882+00:00
-- url     : https://prove2.me/theorems/a4c8b460-38e2-514d-a46c-6ee695a410c1
-- title:
--   Basic Cut Resolution General
-- statement:
--   Definitions and structural lemmas for Basic Cut Resolution General, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/BasicCutResolutionGeneral.lean

import Definitions.hex_33.hex_b7.Def_Tablet_BasicCut
import Definitions.hex_fe.hex_8c.Def_Tablet_ArcGeodesicResolution
import Definitions.hex_ea.hex_f5.Def_Tablet_smallPieceCount
import Definitions.hex_78.hex_04.Def_Tablet_IsPiecewiseGeodesic
import Definitions.hex_e0.hex_6f.Def_Tablet_ConcatGeodesicResolution
import Definitions.hex_8f.hex_dd.Def_Tablet_GeodesicIsPiecewiseGeodesic
import Definitions.hex_3e.hex_c5.Def_Tablet_CurveConcatEndpoints
import Definitions.hex_02.hex_64.Def_Tablet_curveRestrict
import Definitions.hex_31.hex_de.Def_Tablet_curveWrapRestrict
import Definitions.hex_6c.hex_58.Def_Tablet_ShiftedBreakpointShortEdgeCount
import Definitions.hex_26.hex_b0.Def_Tablet_SplicedBreakpointShortEdgeCount
import Theorems.hex_4c.hex_f4.Thm_ArcGeodesicResolution
import Theorems.hex_fb.hex_ad.Thm_ConcatGeodesicResolution
import Theorems.hex_3c.hex_fc.Thm_CurveConcatEndpoints
import Theorems.hex_49.hex_78.Thm_GeodesicIsPiecewiseGeodesic
import Theorems.hex_45.hex_1b.Thm_ShiftedBreakpointShortEdgeCount
import Theorems.hex_31.hex_e8.Thm_SplicedBreakpointShortEdgeCount

set_option autoImplicit false
open Set


