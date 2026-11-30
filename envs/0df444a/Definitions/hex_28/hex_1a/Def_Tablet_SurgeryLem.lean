-- Prove2me | Definitions.hex_28.hex_1a.Def_Tablet_SurgeryLem
-- name    : Tablet_SurgeryLem
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:29:17.586035+00:00
-- url     : https://prove2.me/theorems/281af97f-fafd-4b5f-a48a-7afae0c0182a
-- title:
--   Surgery Lem
-- statement:
--   Definitions and structural lemmas for Surgery Lem, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/SurgeryLem.lean

import Definitions.hex_a5.hex_eb.Def_Tablet_GeodesicPairing
import Definitions.hex_42.hex_ff.Def_Tablet_Curve
import Definitions.hex_fd.hex_d4.Def_Tablet_IsClosedCurve
import Definitions.hex_78.hex_04.Def_Tablet_IsPiecewiseGeodesic
import Definitions.hex_8e.hex_d5.Def_Tablet_Form1
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_7d.hex_8e.Def_Tablet_morreyNorm
import Definitions.hex_4c.hex_c2.Def_Tablet_curveMeasure
import Definitions.hex_9a.hex_a3.Def_Tablet_surgeryPotential
import Definitions.hex_ea.hex_f5.Def_Tablet_smallPieceCount
import Definitions.hex_5d.hex_09.Def_Tablet_InitialDeltaExists
import Definitions.hex_2c.hex_5e.Def_Tablet_SurgeryInduction
import Theorems.hex_30.hex_3a.Thm_InitialDeltaExists
import Theorems.hex_2c.hex_cc.Thm_SurgeryInduction

set_option autoImplicit false
open Set ENNReal


