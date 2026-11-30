-- Prove2me | solution 1 for GlobalTheory.T.twistedDualPageWord_inert_prime_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:15:27.43504+00:00
-- url     : https://prove2.me/submissions/c1c46674-25f2-4c90-b7c2-0dc6485fd155

import Mathlib
import Definitions.hex_cb.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordInertPrimeDichotomy
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_16.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordInertPrimeDichotomyStatement
import Theorems.hex_65.hex_44.Thm_GlobalTheory_HTW_pageWord_inert_dichotomy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG) (l : ℕ), Roomy L C → 11 ≤ l → φ.1.2 = -1 → (pageWord L j ε τ φ).Box ∧ ((pageWord L j ε τ φ).HypNT ∨ (φ = D.R.cc ∧ (pageWord L j ε τ φ).HypAT l ∧ ∀ i, (pageWord L j ε τ φ).thick i)) := by
  first | exact @GlobalTheory.HTW.pageWord_inert_dichotomy | exact GlobalTheory.HTW.pageWord_inert_dichotomy | (intros; apply GlobalTheory.HTW.pageWord_inert_dichotomy <;> assumption)
end _root_.GlobalTheory.T
