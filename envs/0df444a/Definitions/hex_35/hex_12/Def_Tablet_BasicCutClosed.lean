-- Prove2me | Definitions.hex_35.hex_12.Def_Tablet_BasicCutClosed
-- name    : Tablet_BasicCutClosed
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:07:00.631985+00:00
-- url     : https://prove2.me/theorems/35120506-4a46-4e9f-a0f7-f3cf9537748d
-- title:
--   Basic Cut Closed
-- statement:
--   Definitions and structural lemmas for Basic Cut Closed, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/BasicCutClosed.lean

import Definitions.hex_33.hex_b7.Def_Tablet_BasicCut
import Definitions.hex_e7.hex_b5.Def_Tablet_curveArc
import Definitions.hex_fe.hex_8c.Def_Tablet_ArcGeodesicResolution
import Definitions.hex_a1.hex_69.Def_Tablet_BasicCutDiscardedResolutionGeneral
import Definitions.hex_3e.hex_c5.Def_Tablet_CurveConcatEndpoints
import Definitions.hex_78.hex_04.Def_Tablet_IsPiecewiseGeodesic
import Definitions.hex_0a.hex_98.Def_Tablet_IsGeodesicResolution
import Definitions.hex_d7.hex_c0.Def_Tablet_IsGeodesicOn
import Definitions.hex_02.hex_64.Def_Tablet_curveRestrict
import Definitions.hex_31.hex_de.Def_Tablet_curveWrapRestrict
import Definitions.hex_89.hex_f5.Def_Tablet_curveConcat
import Definitions.hex_a5.hex_eb.Def_Tablet_GeodesicPairing
import Definitions.hex_fd.hex_d4.Def_Tablet_IsClosedCurve
import Theorems.hex_4c.hex_f4.Thm_ArcGeodesicResolution
import Theorems.hex_83.hex_ec.Thm_BasicCutDiscardedResolutionGeneral
import Theorems.hex_3c.hex_fc.Thm_CurveConcatEndpoints

set_option autoImplicit false
open Set


