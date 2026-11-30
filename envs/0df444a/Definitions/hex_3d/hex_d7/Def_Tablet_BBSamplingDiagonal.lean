-- Prove2me | Definitions.hex_3d.hex_d7.Def_Tablet_BBSamplingDiagonal
-- name    : Tablet_BBSamplingDiagonal
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:03:20.157009+00:00
-- url     : https://prove2.me/theorems/3dd7ac9b-8e3f-46bb-93a1-b54d66196e6b
-- title:
--   BBSampling Diagonal
-- statement:
--   Definitions and structural lemmas for BBSampling Diagonal, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/BBSamplingDiagonal.lean

import Definitions.hex_2c.hex_89.Def_Tablet_SLLNCurves
import Definitions.hex_2e.hex_76.Def_Tablet_CountableDiagonalExtraction
import Definitions.hex_73.hex_8c.Def_Tablet_EtaRepeats
import Definitions.hex_d1.hex_63.Def_Tablet_EtaRepeatsTilde
import Definitions.hex_81.hex_a6.Def_Tablet_psi
import Definitions.hex_ee.hex_f2.Def_Tablet_psiTilde
import Definitions.hex_1e.hex_b9.Def_Tablet_PsiMeasurable
import Definitions.hex_e3.hex_a2.Def_Tablet_PsiTildeMeasurable
import Definitions.hex_59.hex_37.Def_Tablet_PsiUniformBound
import Definitions.hex_eb.hex_4b.Def_Tablet_PsiTildeUniformBound
import Definitions.hex_49.hex_e0.Def_Tablet_CurveScaledEvalMeasurable
import Theorems.hex_a8.hex_65.Thm_CountableDiagonalExtraction
import Theorems.hex_9d.hex_83.Thm_CurveScaledEvalMeasurable
import Theorems.hex_31.hex_b1.Thm_EtaRepeats
import Theorems.hex_75.hex_7c.Thm_EtaRepeatsTilde
import Theorems.hex_45.hex_b9.Thm_PsiMeasurable
import Theorems.hex_8c.hex_8c.Thm_PsiTildeMeasurable
import Theorems.hex_fd.hex_1d.Thm_PsiTildeUniformBound
import Theorems.hex_45.hex_28.Thm_PsiUniformBound
import Theorems.hex_86.hex_05.Thm_SLLNCurves

set_option autoImplicit false
open MeasureTheory Filter Finset ENNReal


