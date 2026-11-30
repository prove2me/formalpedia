-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NullFr.CoverStep.gD_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:43:53.404023+00:00
-- url     : https://prove2.me/submissions/a9b79a0e-784b-4bb1-89fb-4ea435679d92

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_d7.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointEqTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.CoverStep
variable {A : Type} [CommRing A] {a r t : ℕ}
namespace GlobalTheory.CompanionTheory.NullFr.CoverStep
theorem _root_.solution (i : Fin t) (u' u : A) (h : u' * u = 1) : gD i u' * gD i u = 1 := by
  refine Matrix.ext fun p q => ?_
  rw [GlobalTheory.CompanionTheory.NullFr.gD, GlobalTheory.CompanionTheory.NullFr.gD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    by_cases hpi : p = i
    · subst hpi
      simp [h]
    · simp [Function.update_apply, hpi]
  · simp [hpq]
end GlobalTheory.CompanionTheory.NullFr.CoverStep
