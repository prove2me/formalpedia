-- Prove2me | Definitions.hex_56.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeCoordinatesImageIffPreservedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeCoordinatesImageIffPreservedStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T06:56:14.506481+00:00
-- url     : https://prove2.me/theorems/56aa9d58-65d7-5bae-9345-f33f3d77eff9
-- title:
--   Self Dual Lattice Coordinates Image Iff Preserved Statement
-- statement:
--   Definitions and structural lemmas for Self Dual Lattice Coordinates Image Iff Preserved Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualLatticeCoordinatesImageIffPreservedStatement.lean

import Mathlib
import Definitions.hex_f4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeCoordinatesImageIffPreserved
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


