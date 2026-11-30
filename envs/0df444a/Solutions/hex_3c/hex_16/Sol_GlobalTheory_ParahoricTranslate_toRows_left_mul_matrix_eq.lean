-- Prove2me | solution 1 for GlobalTheory.ParahoricTranslate.toRows_left_mul_matrix_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:09:47.424716+00:00
-- url     : https://prove2.me/submissions/c06c75ef-0488-451a-a7a7-2faaf2ff2080

import Mathlib
import Definitions.hex_47.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameTranslateLatticeCosetSubset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.ParahoricTranslate
namespace GlobalTheory.ParahoricTranslate
theorem _root_.solution {K : Type} [CommRing K] {r t : ℕ}
    (x : Matrix (Fin r ⊕ Fin t) (Fin r) K) (g : Matrix (Fin r) (Fin r) K) :
    Matrix.toRows₁ (x * g) = Matrix.toRows₁ x * g := by
  ext i j; simp [Matrix.toRows₁, Matrix.mul_apply]
end GlobalTheory.ParahoricTranslate
