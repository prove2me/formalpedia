-- Prove2me | Definitions.hex_5d.hex_b7.Def_Tablet_CutTypeI
-- name    : Tablet_CutTypeI
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T13:17:33.495797+00:00
-- url     : https://prove2.me/theorems/5db717ff-52d0-5cf1-a4b7-2f3a223e40ee
-- title:
--   Cut Type I
-- statement:
--   Definitions and structural lemmas for Cut Type I, from Daniel Spector (Inspectordaniel/metric-surgery-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Atomic decomposition of one-dimensional metric currents without boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/CutTypeI.lean

import Definitions.hex_a5.hex_eb.Def_Tablet_GeodesicPairing
import Definitions.hex_fd.hex_d4.Def_Tablet_IsClosedCurve
import Definitions.hex_78.hex_04.Def_Tablet_IsPiecewiseGeodesic
import Definitions.hex_b1.hex_8a.Def_Tablet_IsDeltaEpsN
import Definitions.hex_65.hex_91.Def_Tablet_IsLSI
import Definitions.hex_8e.hex_d5.Def_Tablet_Form1
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_7d.hex_8e.Def_Tablet_morreyNorm
import Definitions.hex_4c.hex_c2.Def_Tablet_curveMeasure
import Definitions.hex_ea.hex_f5.Def_Tablet_smallPieceCount
import Definitions.hex_de.hex_0a.Def_Tablet_TypeICutPointExists
import Definitions.hex_33.hex_b7.Def_Tablet_BasicCut
import Definitions.hex_35.hex_12.Def_Tablet_BasicCutClosed
import Definitions.hex_9b.hex_ad.Def_Tablet_BasicCutCurrent
import Definitions.hex_5d.hex_64.Def_Tablet_BasicCutLength
import Definitions.hex_a4.hex_c8.Def_Tablet_BasicCutResolutionGeneral
import Definitions.hex_a1.hex_69.Def_Tablet_BasicCutDiscardedResolutionGeneral
import Definitions.hex_fe.hex_8c.Def_Tablet_ArcGeodesicResolution
import Definitions.hex_ac.hex_e7.Def_Tablet_ArcShortWindowEdgeCount
import Definitions.hex_15.hex_a7.Def_Tablet_ArcDeltaEpsNCount
import Definitions.hex_ab.hex_22.Def_Tablet_C1SmallBall
import Definitions.hex_fe.hex_b1.Def_Tablet_FullBallLem
import Definitions.hex_02.hex_15.Def_Tablet_RestrictPiecewiseGeodesic
import Definitions.hex_4c.hex_b5.Def_Tablet_RestrictLSI
import Definitions.hex_17.hex_0c.Def_Tablet_RestrictFullIsSelf
import Definitions.hex_e7.hex_69.Def_Tablet_RestrictMeasureFormula
import Definitions.hex_51.hex_45.Def_Tablet_MorreyResolutionAdditive
import Definitions.hex_35.hex_7b.Def_Tablet_MorreySubadditive
import Definitions.hex_96.hex_f5.Def_Tablet_GeodesicMorreyLeTwo
import Definitions.hex_e7.hex_b5.Def_Tablet_curveArc
import Definitions.hex_89.hex_f5.Def_Tablet_curveConcat
import Definitions.hex_02.hex_64.Def_Tablet_curveRestrict
import Definitions.hex_31.hex_de.Def_Tablet_curveWrapRestrict
import Definitions.hex_41.hex_58.Def_Tablet_BasicCutDiscardedEval
import Definitions.hex_71.hex_88.Def_Tablet_dGamma
import Theorems.hex_81.hex_d1.Thm_ArcDeltaEpsNCount
import Theorems.hex_4c.hex_f4.Thm_ArcGeodesicResolution
import Theorems.hex_20.hex_ae.Thm_ArcShortWindowEdgeCount
import Theorems.hex_cf.hex_43.Thm_BasicCutClosed
import Theorems.hex_07.hex_82.Thm_BasicCutCurrent
import Theorems.hex_66.hex_a0.Thm_BasicCutDiscardedEval
import Theorems.hex_83.hex_ec.Thm_BasicCutDiscardedResolutionGeneral
import Theorems.hex_98.hex_78.Thm_BasicCutLength
import Theorems.hex_e1.hex_08.Thm_BasicCutResolutionGeneral
import Theorems.hex_8e.hex_9e.Thm_C1SmallBall
import Theorems.hex_39.hex_11.Thm_FullBallLem
import Theorems.hex_bd.hex_a5.Thm_GeodesicMorreyLeTwo
import Theorems.hex_db.hex_51.Thm_MorreyResolutionAdditive
import Theorems.hex_4e.hex_18.Thm_MorreySubadditive
import Theorems.hex_b9.hex_c6.Thm_RestrictFullIsSelf
import Theorems.hex_44.hex_a9.Thm_RestrictLSI
import Theorems.hex_5c.hex_58.Thm_RestrictMeasureFormula
import Theorems.hex_2f.hex_fd.Thm_RestrictPiecewiseGeodesic
import Theorems.hex_e1.hex_45.Thm_TypeICutPointExists

set_option autoImplicit false
open Set ENNReal


