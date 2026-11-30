-- Prove2me | Definitions.hex_1e.hex_b9.Def_Tablet_PsiMeasurable
-- name    : Tablet_PsiMeasurable
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T12:54:12.551108+00:00
-- url     : https://prove2.me/theorems/1eb98faa-d897-563e-98da-5972a77c09c8
-- title:
--   Psi Measurable
-- statement:
--   Definitions and structural lemmas for Psi Measurable, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/PsiMeasurable.lean

import Definitions.hex_81.hex_a6.Def_Tablet_psi
import Definitions.hex_7a.hex_8e.Def_Tablet_CurveLenMeasurable
import Definitions.hex_49.hex_e0.Def_Tablet_CurveScaledEvalMeasurable
import Theorems.hex_fb.hex_ef.Thm_CurveLenMeasurable
import Theorems.hex_9d.hex_83.Thm_CurveScaledEvalMeasurable

set_option autoImplicit false
open MeasureTheory


