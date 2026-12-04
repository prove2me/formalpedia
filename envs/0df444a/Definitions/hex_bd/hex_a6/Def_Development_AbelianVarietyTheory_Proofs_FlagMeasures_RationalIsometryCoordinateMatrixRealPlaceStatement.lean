-- Prove2me | Definitions.hex_bd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryCoordinateMatrixRealPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryCoordinateMatrixRealPlaceStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:39:31.082067+00:00
-- url     : https://prove2.me/theorems/bda64147-fc1b-5b9e-b8a4-d38a5a25d3c2
-- title:
--   Rational Isometry Coordinate Matrix Real Place Statement
-- statement:
--   Definitions and structural lemmas for Rational Isometry Coordinate Matrix Real Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalIsometryCoordinateMatrixRealPlaceStatement.lean

import Mathlib
import Definitions.hex_d6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryCoordinateMatrixRealPlace
import Mathlib
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordEquivSymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom GlobalTheory.CovDomGrp
attribute [local instance] Formalism.BasicNotions.Host.cmStar


