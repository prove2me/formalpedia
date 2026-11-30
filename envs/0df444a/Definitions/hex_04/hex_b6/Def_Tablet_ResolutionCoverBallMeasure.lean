-- Prove2me | Definitions.hex_04.hex_b6.Def_Tablet_ResolutionCoverBallMeasure
-- name    : Tablet_ResolutionCoverBallMeasure
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:09:55.306844+00:00
-- url     : https://prove2.me/theorems/04b688b0-f761-5e89-9bf2-9321c12772ce
-- title:
--   Resolution Cover Ball Measure
-- statement:
--   Definitions and structural lemmas for Resolution Cover Ball Measure, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/ResolutionCoverBallMeasure.lean

import Definitions.hex_0a.hex_98.Def_Tablet_IsGeodesicResolution
import Definitions.hex_96.hex_f5.Def_Tablet_GeodesicMorreyLeTwo
import Definitions.hex_4c.hex_c2.Def_Tablet_curveMeasure
import Definitions.hex_8d.hex_a1.Def_Tablet_CurveLipschitz
import Definitions.hex_7d.hex_8e.Def_Tablet_morreyNorm
import Theorems.hex_5e.hex_c0.Thm_CurveLipschitz
import Theorems.hex_bd.hex_a5.Thm_GeodesicMorreyLeTwo

set_option autoImplicit false
open MeasureTheory Set ENNReal


