-- Prove2me | Definitions.hex_ea.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermitianIsometryMatrixIffMemIsometries
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermitianIsometryMatrixIffMemIsometries
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T06:17:36.602483+00:00
-- url     : https://prove2.me/theorems/ea72065f-ab3e-5f37-86d6-6ed604fd5402
-- title:
--   Is Hermitian Isometry Matrix Iff Mem Isometries
-- statement:
--   Definitions and structural lemmas for Is Hermitian Isometry Matrix Iff Mem Isometries, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHermitianIsometryMatrixIffMemIsometries.lean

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
noncomputable section
namespace GlobalTheory.CovDomGrp
end GlobalTheory.CovDomGrp


