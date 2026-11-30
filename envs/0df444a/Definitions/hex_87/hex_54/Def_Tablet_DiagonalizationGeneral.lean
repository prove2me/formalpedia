-- Prove2me | Definitions.hex_87.hex_54.Def_Tablet_DiagonalizationGeneral
-- name    : Tablet_DiagonalizationGeneral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:03:38.036318+00:00
-- url     : https://prove2.me/theorems/8754df8b-5e09-44e0-8e66-0bcc7cecb48d
-- title:
--   Diagonalization General
-- statement:
--   Definitions and structural lemmas for Diagonalization General, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/DiagonalizationGeneral.lean

import Definitions.hex_07.hex_af.Def_Tablet_MetricCurrent1
import Definitions.hex_d0.hex_43.Def_Tablet_PSFamily
import Definitions.hex_4a.hex_f6.Def_Tablet_LipschitzSeparable
import Definitions.hex_7b.hex_00.Def_Tablet_CurrentFormAddF
import Definitions.hex_7b.hex_ae.Def_Tablet_CurrentTwoFormEstimate
import Definitions.hex_53.hex_43.Def_Tablet_CurrentFormAddPi
import Definitions.hex_02.hex_4d.Def_Tablet_PiBoundsF
import Definitions.hex_86.hex_23.Def_Tablet_PiBoundsPi
import Definitions.hex_dd.hex_e8.Def_Tablet_PsiVanishes
import Definitions.hex_c0.hex_c1.Def_Tablet_CurrentContinuousF
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_81.hex_a6.Def_Tablet_psi
import Definitions.hex_ee.hex_f2.Def_Tablet_psiTilde
import Theorems.hex_16.hex_af.Thm_CurrentContinuousF
import Theorems.hex_47.hex_81.Thm_CurrentFormAddF
import Theorems.hex_8c.hex_ff.Thm_CurrentFormAddPi
import Theorems.hex_8e.hex_a3.Thm_CurrentTwoFormEstimate
import Theorems.hex_1c.hex_1d.Thm_LipschitzSeparable
import Theorems.hex_b3.hex_93.Thm_PiBoundsF
import Theorems.hex_6c.hex_85.Thm_PiBoundsPi
import Theorems.hex_4c.hex_33.Thm_PsiVanishes

set_option autoImplicit false
open Set Filter Finset MeasureTheory ENNReal
open scoped NNReal


