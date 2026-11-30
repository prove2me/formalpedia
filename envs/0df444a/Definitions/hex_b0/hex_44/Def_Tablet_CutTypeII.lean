-- Prove2me | Definitions.hex_b0.hex_44.Def_Tablet_CutTypeII
-- name    : Tablet_CutTypeII
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:17:39.770803+00:00
-- url     : https://prove2.me/theorems/b044ea5c-b415-40cb-be6c-6a510bcf6f3e
-- title:
--   Cut Type II
-- statement:
--   Definitions and structural lemmas for Cut Type II, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/CutTypeII.lean

import Definitions.hex_33.hex_b7.Def_Tablet_BasicCut
import Definitions.hex_35.hex_12.Def_Tablet_BasicCutClosed
import Definitions.hex_9b.hex_ad.Def_Tablet_BasicCutCurrent
import Definitions.hex_5d.hex_64.Def_Tablet_BasicCutLength
import Definitions.hex_eb.hex_98.Def_Tablet_BasicCutDiscardedResolution
import Definitions.hex_7e.hex_cd.Def_Tablet_BasicCutResolutionAtBreakpoints
import Definitions.hex_ff.hex_ea.Def_Tablet_DeltaEpsNFailureAtBreakpoints
import Definitions.hex_ab.hex_22.Def_Tablet_C1SmallBall
import Definitions.hex_4c.hex_c2.Def_Tablet_curveMeasure
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_ea.hex_f5.Def_Tablet_smallPieceCount
import Theorems.hex_cf.hex_43.Thm_BasicCutClosed
import Theorems.hex_07.hex_82.Thm_BasicCutCurrent
import Theorems.hex_ac.hex_57.Thm_BasicCutDiscardedResolution
import Theorems.hex_98.hex_78.Thm_BasicCutLength
import Theorems.hex_d4.hex_75.Thm_BasicCutResolutionAtBreakpoints
import Theorems.hex_8e.hex_9e.Thm_C1SmallBall
import Theorems.hex_9d.hex_5b.Thm_DeltaEpsNFailureAtBreakpoints

set_option autoImplicit false
open Set ENNReal
set_option maxRecDepth 4000


