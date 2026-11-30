-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.ode_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:06:01.25575+00:00
-- url     : https://prove2.me/submissions/5c46b67c-f40b-46bf-9a6a-d7fcead5cd67

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Theorems.hex_24.hex_34.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_ode_coeff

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
theorem _root_.solution (c : R) (f g : R⟦X⟧) (hf : (1 + X) * d⁄dX R f = C c * f)
    (hg : (1 + X) * d⁄dX R g = C c * g) (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have h1 := ode_coeff c f hf n
    have h2 := ode_coeff c g hg n
    rw [ih, ← h2] at h1
    have h3 : (n + 1) • coeff (n + 1) f = (n + 1) • coeff (n + 1) g := by
      simpa [nsmul_eq_mul] using h1
    exact nsmul_right_injective (Nat.succ_ne_zero n) h3
end Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
