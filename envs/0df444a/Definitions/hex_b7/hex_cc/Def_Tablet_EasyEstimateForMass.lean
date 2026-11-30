-- Prove2me | Definitions.hex_b7.hex_cc.Def_Tablet_EasyEstimateForMass
-- name    : Tablet_EasyEstimateForMass
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T12:58:45.640987+00:00
-- url     : https://prove2.me/theorems/b7ccdc8e-86ab-4d60-8d43-539c47e1dc5c
-- title:
--   Easy Estimate For Mass
-- statement:
--   Definitions and structural lemmas for Easy Estimate For Mass, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/EasyEstimateForMass.lean

import Definitions.hex_6a.hex_f1.Def_Tablet_massOfFunctional
import Definitions.hex_4c.hex_c2.Def_Tablet_curveMeasure
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_8d.hex_a1.Def_Tablet_CurveLipschitz
import Definitions.hex_21.hex_ae.Def_Tablet_CurveCurrentBound
import Theorems.hex_32.hex_b2.Thm_CurveCurrentBound
import Theorems.hex_5e.hex_c0.Thm_CurveLipschitz

set_option autoImplicit false
open MeasureTheory ENNReal


