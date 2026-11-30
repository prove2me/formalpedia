-- Prove2me | Definitions.hex_9b.hex_ad.Def_Tablet_BasicCutCurrent
-- name    : Tablet_BasicCutCurrent
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:04:31.829682+00:00
-- url     : https://prove2.me/theorems/9bad3409-462f-5ccd-90e9-631ee64a5c03
-- title:
--   Basic Cut Current
-- statement:
--   Definitions and structural lemmas for Basic Cut Current, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/BasicCutCurrent.lean

import Definitions.hex_33.hex_b7.Def_Tablet_BasicCut
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_fe.hex_e9.Def_Tablet_CurrentConcatAdditive
import Definitions.hex_38.hex_b2.Def_Tablet_CurrentReverse
import Definitions.hex_a2.hex_83.Def_Tablet_CurrentResolutionAdditive
import Definitions.hex_33.hex_5e.Def_Tablet_RestrictCurrentFormula
import Definitions.hex_e7.hex_b5.Def_Tablet_curveArc
import Definitions.hex_02.hex_64.Def_Tablet_curveRestrict
import Definitions.hex_31.hex_de.Def_Tablet_curveWrapRestrict
import Definitions.hex_a5.hex_eb.Def_Tablet_GeodesicPairing
import Theorems.hex_c2.hex_88.Thm_CurrentConcatAdditive
import Theorems.hex_38.hex_dd.Thm_CurrentResolutionAdditive
import Theorems.hex_bf.hex_ea.Thm_CurrentReverse
import Theorems.hex_38.hex_4e.Thm_RestrictCurrentFormula

set_option autoImplicit false
open Set


