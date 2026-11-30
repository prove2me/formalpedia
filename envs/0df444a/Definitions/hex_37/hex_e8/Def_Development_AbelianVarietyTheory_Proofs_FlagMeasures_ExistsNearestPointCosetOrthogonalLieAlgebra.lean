-- Prove2me | Definitions.hex_37.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNearestPointCosetOrthogonalLieAlgebra
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNearestPointCosetOrthogonalLieAlgebra
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T02:06:22.360902+00:00
-- url     : https://prove2.me/theorems/37e85df7-b4a7-58c1-b466-d6b0346491ea
-- title:
--   Exists Nearest Point Coset Orthogonal Lie Algebra
-- statement:
--   Definitions and structural lemmas for Exists Nearest Point Coset Orthogonal Lie Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNearestPointCosetOrthogonalLieAlgebra.lean

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraOfIsCutOutByRealMatrixAlgebra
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
namespace GlobalTheory.IwConstMin
variable {n : ℕ}
end GlobalTheory.IwConstMin


