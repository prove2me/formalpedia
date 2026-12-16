-- Prove2me | solution 1 for GlobalTheory.SiegelCone.continuous_tailForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:58:02.830581+00:00
-- url     : https://prove2.me/submissions/e3bc48ae-db69-4e35-8be2-adeb99131f4f

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_86.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetSquaresConeOfCompactPosDefStatement
import Definitions.hex_e8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelGramMemConeIntegerSquares

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh
noncomputable section
open GlobalTheory GlobalTheory.SiegelCone
namespace GlobalTheory.SiegelCone
theorem _root_.solution {n : ℕ} (k : Fin n) : Continuous (tailForm k) := by
  unfold tailForm
  exact ((continuous_id.matrix_submatrix _ _).matrix_transpose.matrix_mul continuous_const).matrix_mul
    (continuous_id.matrix_submatrix _ _)
end GlobalTheory.SiegelCone
