-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NullFr.Coeff.mul_eq_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:43:07.560977+00:00
-- url     : https://prove2.me/submissions/3235e9c6-433a-4786-b68d-9e70f7cb416d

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
theorem _root_.solution {f : A} (hf : f * f = f) {x : A}
    (hx : x ∈ Ideal.span ({1 - f} : Set A)) : f * x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  linear_combination (-y) * hf
end GlobalTheory.CompanionTheory.NullFr.Coeff
