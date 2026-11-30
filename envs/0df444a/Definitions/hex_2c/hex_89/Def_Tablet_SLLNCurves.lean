-- Prove2me | Definitions.hex_2c.hex_89.Def_Tablet_SLLNCurves
-- name    : Tablet_SLLNCurves
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T12:57:35.436001+00:00
-- url     : https://prove2.me/theorems/2c8965c4-640a-54ea-9a76-7c9453a85dcf
-- title:
--   SLLNCurves
-- statement:
--   Definitions and structural lemmas for SLLNCurves, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/SLLNCurves.lean

import Definitions.hex_15.hex_f7.Def_Tablet_SamplingRealizesAverages
import Definitions.hex_d0.hex_43.Def_Tablet_PSFamily
import Definitions.hex_7a.hex_8e.Def_Tablet_CurveLenMeasurable
import Definitions.hex_fa.hex_31.Def_Tablet_CurveCurrentMeasurable
import Definitions.hex_21.hex_ae.Def_Tablet_CurveCurrentBound
import Definitions.hex_b4.hex_15.Def_Tablet_ThetaL
import Theorems.hex_32.hex_b2.Thm_CurveCurrentBound
import Theorems.hex_03.hex_9e.Thm_CurveCurrentMeasurable
import Theorems.hex_fb.hex_ef.Thm_CurveLenMeasurable
import Theorems.hex_67.hex_35.Thm_SamplingRealizesAverages

set_option autoImplicit false
open MeasureTheory Filter Finset ENNReal


