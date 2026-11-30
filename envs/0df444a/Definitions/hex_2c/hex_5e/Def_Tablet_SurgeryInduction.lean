-- Prove2me | Definitions.hex_2c.hex_5e.Def_Tablet_SurgeryInduction
-- name    : Tablet_SurgeryInduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:23:12.684492+00:00
-- url     : https://prove2.me/theorems/2c5e1cd5-5c4f-4765-9d89-9275a1b2d3f2
-- title:
--   Surgery Induction
-- statement:
--   Definitions and structural lemmas for Surgery Induction, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/SurgeryInduction.lean

import Definitions.hex_a5.hex_eb.Def_Tablet_GeodesicPairing
import Definitions.hex_42.hex_ff.Def_Tablet_Curve
import Definitions.hex_fd.hex_d4.Def_Tablet_IsClosedCurve
import Definitions.hex_78.hex_04.Def_Tablet_IsPiecewiseGeodesic
import Definitions.hex_b1.hex_8a.Def_Tablet_IsDeltaEpsN
import Definitions.hex_65.hex_91.Def_Tablet_IsLSI
import Definitions.hex_8e.hex_d5.Def_Tablet_Form1
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_7d.hex_8e.Def_Tablet_morreyNorm
import Definitions.hex_4c.hex_c2.Def_Tablet_curveMeasure
import Definitions.hex_ea.hex_f5.Def_Tablet_smallPieceCount
import Definitions.hex_9a.hex_a3.Def_Tablet_surgeryPotential
import Definitions.hex_5d.hex_b7.Def_Tablet_CutTypeI
import Definitions.hex_b0.hex_44.Def_Tablet_CutTypeII
import Definitions.hex_fe.hex_b1.Def_Tablet_FullBallLem
import Definitions.hex_e3.hex_d9.Def_Tablet_SurgeryStepTypeI
import Definitions.hex_78.hex_32.Def_Tablet_SurgeryStepTypeII
import Theorems.hex_25.hex_95.Thm_CutTypeI
import Theorems.hex_77.hex_aa.Thm_CutTypeII
import Theorems.hex_39.hex_11.Thm_FullBallLem
import Theorems.hex_91.hex_f1.Thm_SurgeryStepTypeI
import Theorems.hex_85.hex_54.Thm_SurgeryStepTypeII

set_option autoImplicit false
open Set ENNReal


