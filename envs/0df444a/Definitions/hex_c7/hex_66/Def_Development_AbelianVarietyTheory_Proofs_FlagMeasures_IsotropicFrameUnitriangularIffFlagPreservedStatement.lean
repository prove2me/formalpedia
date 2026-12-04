-- Prove2me | Definitions.hex_c7.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFrameUnitriangularIffFlagPreservedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFrameUnitriangularIffFlagPreservedStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T06:30:34.339292+00:00
-- url     : https://prove2.me/theorems/c7661f61-0e0d-5431-b885-9332f9652ab1
-- title:
--   Isotropic Frame Unitriangular Iff Flag Preserved Statement
-- statement:
--   Definitions and structural lemmas for Isotropic Frame Unitriangular Iff Flag Preserved Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFrameUnitriangularIffFlagPreservedStatement.lean

import Mathlib
import Definitions.hex_21.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFrameUnitriangularIffFlagPreserved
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


