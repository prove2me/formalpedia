-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.ode_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:35:27.95039+00:00
-- url     : https://prove2.me/submissions/6b04f27d-e1c5-43b0-a43f-743985e64d3a

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
open PowerSeries
variable {R : Type*} [CommRing R] [IsAddTorsionFree R]
namespace Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
theorem _root_.solution (c : R) (f : R⟦X⟧) (hf : (1 + X) * d⁄dX R f = C c * f) (n : ℕ) :
    ((n : R) + 1) * coeff (n + 1) f = (c - n) * coeff n f := by
  have h := congrArg (coeff n) hf
  rw [add_mul, one_mul, map_add, coeff_derivative, coeff_C_mul] at h
  cases n with
  | zero =>
    simp only [coeff_zero_X_mul, add_zero] at h
    simp only [Nat.cast_zero, zero_add, sub_zero, one_mul] at h ⊢
    simpa using h
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative] at h
    push_cast at h ⊢
    linear_combination h
end Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
