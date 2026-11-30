-- Prove2me | Definitions.hex_eb.hex_98.Def_Tablet_BasicCutDiscardedResolution
-- name    : Tablet_BasicCutDiscardedResolution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:11:53.267906+00:00
-- url     : https://prove2.me/theorems/eb989a80-6c66-4fb1-a9e2-18568f383c95
-- title:
--   Basic Cut Discarded Resolution
-- statement:
--   Definitions and structural lemmas for Basic Cut Discarded Resolution, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/BasicCutDiscardedResolution.lean

import Definitions.hex_33.hex_b7.Def_Tablet_BasicCut
import Definitions.hex_f4.hex_8a.Def_Tablet_IsPiecewiseGeodesicWith
import Definitions.hex_02.hex_15.Def_Tablet_RestrictPiecewiseGeodesic
import Definitions.hex_e0.hex_6f.Def_Tablet_ConcatGeodesicResolution
import Definitions.hex_8f.hex_dd.Def_Tablet_GeodesicIsPiecewiseGeodesic
import Definitions.hex_3e.hex_c5.Def_Tablet_CurveConcatEndpoints
import Definitions.hex_02.hex_64.Def_Tablet_curveRestrict
import Definitions.hex_31.hex_de.Def_Tablet_curveWrapRestrict
import Theorems.hex_fb.hex_ad.Thm_ConcatGeodesicResolution
import Theorems.hex_3c.hex_fc.Thm_CurveConcatEndpoints
import Theorems.hex_49.hex_78.Thm_GeodesicIsPiecewiseGeodesic
import Theorems.hex_2f.hex_fd.Thm_RestrictPiecewiseGeodesic

set_option autoImplicit false
open Set


