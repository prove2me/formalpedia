-- Prove2me | solution 1 for LateralTheory.DivDb.ConjugateIdempotents.trace_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:50:26.157431+00:00
-- url     : https://prove2.me/submissions/b0740552-149f-4e0b-971a-1d0c57db9e58

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_05.hex_77.Def_Development_EtaleCohomology_DivisorCycles_ConjugateIdempotents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ConjugateIdempotents
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.ConjugateIdempotents
theorem _root_.solution [CharZero C] (P : Mat C N) (hP : IsIdempotentElem P) (h0 : P ≠ 0) :
    P.trace ≠ 0 := by
  intro ht
  apply h0
  have hi : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP.eq]
  have h1 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hi (by
    rw [LinearMap.trace_eq_matrix_trace C (Pi.basisFun C (Fin N)), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
    exact ht)
  exact Matrix.toLin'.injective (by rw [h1, map_zero])
end LateralTheory.DivDb.ConjugateIdempotents
