-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Centraliser.charpoly_dvd_of_aeval_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:16:55.17359+00:00
-- url     : https://prove2.me/submissions/f9a10bcd-e3b0-4591-b86d-c3809997c0c6

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_a1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqPowOfIrreducible
import Definitions.hex_56.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeparableNormCommuting
import Theorems.hex_30.hex_9c.Thm_GlobalTheory_CharpolyPowIrred_charpoly_dvd_pow_of_aeval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Centraliser
variable {K : Type} [Field K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Centraliser
theorem _root_.solution (γ : Matrix (Fin n) (Fin n) K)
    (hs : γ.charpoly.Separable) {p : K[X]} (hp : aeval γ p = 0) : γ.charpoly ∣ p := by
  have h := GlobalTheory.CharpolyPowIrred.charpoly_dvd_pow_of_aeval γ p hp
  rcases Nat.eq_zero_or_pos (Fintype.card (Fin n)) with h0 | h0
  · rw [h0, pow_zero] at h
    exact h.trans (one_dvd p)
  · exact (hs.squarefree.dvd_pow_iff_dvd h0.ne').1 h
end GlobalTheory.CompanionTheory.Centraliser
