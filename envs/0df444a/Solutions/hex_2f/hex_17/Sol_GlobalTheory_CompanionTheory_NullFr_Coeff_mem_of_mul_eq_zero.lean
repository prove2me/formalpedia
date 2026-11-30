-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NullFr.Coeff.mem_of_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:36:51.137256+00:00
-- url     : https://prove2.me/submissions/deab01db-3418-4e46-abc7-182cd256e789

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_e9.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDependentColumn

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.Coeff
variable {A : Type} [CommRing A]
namespace GlobalTheory.CompanionTheory.NullFr.Coeff
theorem _root_.solution {f x : A} (hx : f * x = 0) :
    x ∈ Ideal.span ({1 - f} : Set A) :=
  Ideal.mem_span_singleton'.2 ⟨x, by linear_combination (-1 : A) * hx⟩
end GlobalTheory.CompanionTheory.NullFr.Coeff
