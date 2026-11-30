-- Prove2me | Definitions.hex_ab.hex_22.Def_Tablet_C1SmallBall
-- name    : Tablet_C1SmallBall
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:09:53.104524+00:00
-- url     : https://prove2.me/theorems/ab22e90c-1369-533e-959e-117d5c6b4208
-- title:
--   C1 Small Ball
-- statement:
--   Definitions and structural lemmas for C1 Small Ball, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/C1SmallBall.lean

import Definitions.hex_35.hex_7b.Def_Tablet_MorreySubadditive
import Definitions.hex_51.hex_45.Def_Tablet_MorreyResolutionAdditive
import Definitions.hex_96.hex_f5.Def_Tablet_GeodesicMorreyLeTwo
import Definitions.hex_f4.hex_8a.Def_Tablet_IsPiecewiseGeodesicWith
import Theorems.hex_bd.hex_a5.Thm_GeodesicMorreyLeTwo
import Theorems.hex_db.hex_51.Thm_MorreyResolutionAdditive
import Theorems.hex_4e.hex_18.Thm_MorreySubadditive

set_option autoImplicit false
open MeasureTheory Set ENNReal


