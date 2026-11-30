-- Prove2me | Definitions.hex_fe.hex_b1.Def_Tablet_FullBallLem
-- name    : Tablet_FullBallLem
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:13:08.268535+00:00
-- url     : https://prove2.me/theorems/feb186ea-6503-44cb-82d7-eaf07fff5191
-- title:
--   Full Ball Lem
-- statement:
--   Definitions and structural lemmas for Full Ball Lem, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/FullBallLem.lean

import Definitions.hex_49.hex_1c.Def_Tablet_LargeBallLem
import Definitions.hex_2d.hex_88.Def_Tablet_DGammaBallMeasure
import Definitions.hex_b1.hex_8a.Def_Tablet_IsDeltaEpsN
import Definitions.hex_ab.hex_22.Def_Tablet_C1SmallBall
import Definitions.hex_7d.hex_8e.Def_Tablet_morreyNorm
import Definitions.hex_a4.hex_02.Def_Tablet_BigEdgeWindowPacking
import Definitions.hex_92.hex_ac.Def_Tablet_StraddleAtMostOneEdge
import Definitions.hex_04.hex_b6.Def_Tablet_ResolutionCoverBallMeasure
import Definitions.hex_b8.hex_a7.Def_Tablet_ArcLocalization
import Theorems.hex_77.hex_ab.Thm_ArcLocalization
import Theorems.hex_c6.hex_9c.Thm_BigEdgeWindowPacking
import Theorems.hex_8e.hex_9e.Thm_C1SmallBall
import Theorems.hex_91.hex_bb.Thm_DGammaBallMeasure
import Theorems.hex_3e.hex_38.Thm_LargeBallLem
import Theorems.hex_4e.hex_65.Thm_ResolutionCoverBallMeasure
import Theorems.hex_88.hex_3b.Thm_StraddleAtMostOneEdge

set_option autoImplicit false
open MeasureTheory Set ENNReal


