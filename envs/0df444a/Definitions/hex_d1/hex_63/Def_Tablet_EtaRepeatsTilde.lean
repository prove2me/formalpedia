-- Prove2me | Definitions.hex_d1.hex_63.Def_Tablet_EtaRepeatsTilde
-- name    : Tablet_EtaRepeatsTilde
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T12:59:23.938483+00:00
-- url     : https://prove2.me/theorems/d163f51b-eb0b-52f2-963d-fc2c8a233b59
-- title:
--   Eta Repeats Tilde
-- statement:
--   Definitions and structural lemmas for Eta Repeats Tilde, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/EtaRepeatsTilde.lean

import Definitions.hex_ee.hex_f2.Def_Tablet_psiTilde
import Definitions.hex_d0.hex_43.Def_Tablet_PSFamily
import Definitions.hex_7a.hex_8e.Def_Tablet_CurveLenMeasurable
import Definitions.hex_3c.hex_90.Def_Tablet_CurveRestrictTotAgrees
import Definitions.hex_49.hex_e0.Def_Tablet_CurveScaledEvalMeasurable
import Definitions.hex_20.hex_81.Def_Tablet_CurveRestrictTotMeasurable
import Definitions.hex_02.hex_64.Def_Tablet_curveRestrict
import Definitions.hex_73.hex_8c.Def_Tablet_EtaRepeats
import Definitions.hex_34.hex_7d.Def_Tablet_PsiReindex
import Definitions.hex_e3.hex_2e.Def_Tablet_PsiReindexTilde
import Definitions.hex_e3.hex_a2.Def_Tablet_PsiTildeMeasurable
import Theorems.hex_fb.hex_ef.Thm_CurveLenMeasurable
import Theorems.hex_8f.hex_ab.Thm_CurveRestrictTotAgrees
import Theorems.hex_90.hex_d8.Thm_CurveRestrictTotMeasurable
import Theorems.hex_9d.hex_83.Thm_CurveScaledEvalMeasurable
import Theorems.hex_31.hex_b1.Thm_EtaRepeats
import Theorems.hex_de.hex_98.Thm_PsiReindex
import Theorems.hex_be.hex_d4.Thm_PsiReindexTilde
import Theorems.hex_8c.hex_8c.Thm_PsiTildeMeasurable

set_option autoImplicit false
open MeasureTheory


