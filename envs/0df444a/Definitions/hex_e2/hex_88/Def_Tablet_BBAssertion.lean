-- Prove2me | Definitions.hex_e2.hex_88.Def_Tablet_BBAssertion
-- name    : Tablet_BBAssertion
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:08:55.984394+00:00
-- url     : https://prove2.me/theorems/e288b0ec-efa7-5a7d-b506-db979abed01b
-- title:
--   BBAssertion
-- statement:
--   Definitions and structural lemmas for BBAssertion, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/BBAssertion.lean

import Definitions.hex_07.hex_af.Def_Tablet_MetricCurrent1
import Definitions.hex_d0.hex_43.Def_Tablet_PSFamily
import Definitions.hex_e1.hex_69.Def_Tablet_PaoliniStepanovExists
import Definitions.hex_0b.hex_94.Def_Tablet_BoundaryZero
import Definitions.hex_a5.hex_eb.Def_Tablet_GeodesicPairing
import Definitions.hex_3d.hex_d7.Def_Tablet_BBSamplingDiagonal
import Definitions.hex_87.hex_54.Def_Tablet_DiagonalizationGeneral
import Definitions.hex_a7.hex_67.Def_Tablet_ClosingUp
import Definitions.hex_b9.hex_24.Def_Tablet_MassSupFormula
import Definitions.hex_a3.hex_e3.Def_Tablet_MassFamilyBound
import Definitions.hex_9b.hex_e4.Def_Tablet_MassPosOfNonzero
import Definitions.hex_b7.hex_cc.Def_Tablet_EasyEstimateForMass
import Definitions.hex_fd.hex_d4.Def_Tablet_IsClosedCurve
import Definitions.hex_78.hex_04.Def_Tablet_IsPiecewiseGeodesic
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Theorems.hex_c5.hex_7e.Thm_BBSamplingDiagonal
import Theorems.hex_a0.hex_27.Thm_ClosingUp
import Theorems.hex_78.hex_0b.Thm_DiagonalizationGeneral
import Theorems.hex_d8.hex_0a.Thm_EasyEstimateForMass
import Theorems.hex_17.hex_b6.Thm_MassFamilyBound
import Theorems.hex_93.hex_bd.Thm_MassPosOfNonzero

set_option autoImplicit false
open Set Filter Finset MeasureTheory ENNReal


