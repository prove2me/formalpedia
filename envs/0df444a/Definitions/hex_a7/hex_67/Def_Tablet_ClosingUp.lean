-- Prove2me | Definitions.hex_a7.hex_67.Def_Tablet_ClosingUp
-- name    : Tablet_ClosingUp
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:00:30.257528+00:00
-- url     : https://prove2.me/theorems/a76717be-3233-5af1-b625-023618eac983
-- title:
--   Closing Up
-- statement:
--   Definitions and structural lemmas for Closing Up, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/ClosingUp.lean

import Definitions.hex_d0.hex_43.Def_Tablet_PSFamily
import Definitions.hex_a5.hex_eb.Def_Tablet_GeodesicPairing
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_98.hex_0d.Def_Tablet_curveSampling
import Definitions.hex_89.hex_f5.Def_Tablet_curveConcat
import Definitions.hex_fc.hex_58.Def_Tablet_SamplingEndpoints
import Definitions.hex_3e.hex_c5.Def_Tablet_CurveConcatEndpoints
import Definitions.hex_1a.hex_b5.Def_Tablet_SamplingPiecewiseGeodesic
import Definitions.hex_8f.hex_dd.Def_Tablet_GeodesicIsPiecewiseGeodesic
import Definitions.hex_e8.hex_32.Def_Tablet_ConcatPiecewiseGeodesic
import Definitions.hex_57.hex_37.Def_Tablet_GeodesicSampledCurrent
import Definitions.hex_8d.hex_a1.Def_Tablet_CurveLipschitz
import Definitions.hex_fd.hex_d4.Def_Tablet_IsClosedCurve
import Definitions.hex_f4.hex_8a.Def_Tablet_IsPiecewiseGeodesicWith
import Definitions.hex_fe.hex_e9.Def_Tablet_CurrentConcatAdditive
import Definitions.hex_38.hex_b2.Def_Tablet_CurrentReverse
import Definitions.hex_21.hex_ae.Def_Tablet_CurveCurrentBound
import Theorems.hex_33.hex_80.Thm_ConcatPiecewiseGeodesic
import Theorems.hex_c2.hex_88.Thm_CurrentConcatAdditive
import Theorems.hex_bf.hex_ea.Thm_CurrentReverse
import Theorems.hex_3c.hex_fc.Thm_CurveConcatEndpoints
import Theorems.hex_32.hex_b2.Thm_CurveCurrentBound
import Theorems.hex_5e.hex_c0.Thm_CurveLipschitz
import Theorems.hex_49.hex_78.Thm_GeodesicIsPiecewiseGeodesic
import Theorems.hex_8c.hex_50.Thm_GeodesicSampledCurrent
import Theorems.hex_96.hex_bd.Thm_SamplingEndpoints
import Theorems.hex_c5.hex_16.Thm_SamplingPiecewiseGeodesic

set_option autoImplicit false
open Set Filter Finset MeasureTheory


