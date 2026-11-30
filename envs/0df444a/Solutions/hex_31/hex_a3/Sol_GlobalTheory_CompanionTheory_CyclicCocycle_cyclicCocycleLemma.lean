-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CyclicCocycle.cyclicCocycleLemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:49:59.373838+00:00
-- url     : https://prove2.me/submissions/046a5e79-f77f-4d1e-998c-315465a85e4e

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification
import Theorems.hex_b3.hex_6b.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_infinite_of_localField
import Theorems.hex_a2.hex_c4.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_cocycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CyclicCocycle
variable {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.CyclicCocycle
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.A2 → PositivityTheory.Rg.Tf.Loc.A3 := by
  intro _ k E _ _ _ _ _ _ _ _ _ _ _ _ _ σ hgen n γ _ u hu hN
  haveI := infinite_of_localField k
  exact cocycle σ hgen γ u hu hN
end GlobalTheory.CompanionTheory.CyclicCocycle
