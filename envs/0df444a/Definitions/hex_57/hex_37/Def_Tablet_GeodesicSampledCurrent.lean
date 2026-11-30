-- Prove2me | Definitions.hex_57.hex_37.Def_Tablet_GeodesicSampledCurrent
-- name    : Tablet_GeodesicSampledCurrent
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T12:56:42.824732+00:00
-- url     : https://prove2.me/theorems/57373f1a-ae1b-574d-85fc-a865bddb96cc
-- title:
--   Geodesic Sampled Current
-- statement:
--   Definitions and structural lemmas for Geodesic Sampled Current, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/GeodesicSampledCurrent.lean

import Definitions.hex_98.hex_0d.Def_Tablet_curveSampling
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_1b.hex_4d.Def_Tablet_CurrentChordEstimate
import Definitions.hex_fe.hex_e9.Def_Tablet_CurrentConcatAdditive
import Definitions.hex_a2.hex_83.Def_Tablet_CurrentResolutionAdditive
import Definitions.hex_8d.hex_a1.Def_Tablet_CurveLipschitz
import Definitions.hex_33.hex_5e.Def_Tablet_RestrictCurrentFormula
import Definitions.hex_02.hex_64.Def_Tablet_curveRestrict
import Theorems.hex_dc.hex_63.Thm_CurrentChordEstimate
import Theorems.hex_c2.hex_88.Thm_CurrentConcatAdditive
import Theorems.hex_38.hex_dd.Thm_CurrentResolutionAdditive
import Theorems.hex_5e.hex_c0.Thm_CurveLipschitz
import Theorems.hex_38.hex_4e.Thm_RestrictCurrentFormula

set_option autoImplicit false


