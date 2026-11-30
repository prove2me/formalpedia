-- Prove2me | Definitions.hex_fa.hex_31.Def_Tablet_CurveCurrentMeasurable
-- name    : Tablet_CurveCurrentMeasurable
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T12:54:34.059967+00:00
-- url     : https://prove2.me/theorems/fa31b5c1-db9f-448e-bff5-060c0f43a33a
-- title:
--   Curve Current Measurable
-- statement:
--   Definitions and structural lemmas for Curve Current Measurable, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/CurveCurrentMeasurable.lean

import Definitions.hex_49.hex_e0.Def_Tablet_CurveScaledEvalMeasurable
import Definitions.hex_21.hex_ae.Def_Tablet_CurveCurrentBound
import Definitions.hex_1b.hex_4d.Def_Tablet_CurrentChordEstimate
import Definitions.hex_a2.hex_83.Def_Tablet_CurrentResolutionAdditive
import Definitions.hex_33.hex_5e.Def_Tablet_RestrictCurrentFormula
import Definitions.hex_02.hex_64.Def_Tablet_curveRestrict
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_8e.hex_d5.Def_Tablet_Form1
import Theorems.hex_dc.hex_63.Thm_CurrentChordEstimate
import Theorems.hex_38.hex_dd.Thm_CurrentResolutionAdditive
import Theorems.hex_32.hex_b2.Thm_CurveCurrentBound
import Theorems.hex_9d.hex_83.Thm_CurveScaledEvalMeasurable
import Theorems.hex_38.hex_4e.Thm_RestrictCurrentFormula

set_option autoImplicit false
open MeasureTheory Finset


