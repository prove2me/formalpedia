-- Prove2me | Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraOfIsCutOutByRealMatrixAlgebra
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraOfIsCutOutByRealMatrixAlgebra
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T01:54:49.87155+00:00
-- url     : https://prove2.me/theorems/48fc97cd-c71d-5c7e-8ae0-03aea52411ec
-- title:
--   Lie Algebra Of Is Cut Out By Real Matrix Algebra
-- statement:
--   Definitions and structural lemmas for Lie Algebra Of Is Cut Out By Real Matrix Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieAlgebraOfIsCutOutByRealMatrixAlgebra.lean

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
namespace GlobalTheory.IwTangent
variable {n : ℕ}
open scoped Matrix.Norms.Frobenius
end GlobalTheory.IwTangent


