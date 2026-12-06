-- Prove2me | solution 2 for GlobalTheory.T.constantCoeff_iterate_invariantDerivation_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:44:19.242187+00:00
-- url     : https://prove2.me/submissions/40410d91-f508-47de-8eb1-b3e6c76ba469

import Mathlib
import Definitions.hex_12.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationCongr
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_8c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationCongrStatement
import Theorems.hex_3b.hex_b3.Thm_GlobalTheory_LawDer_IterateLocal_constantCoeff_iterate_invDer_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) → ∀ (u : Fin d → R) (n : ℕ) (F G : MvPowerSeries (Fin d) R), (∀ α : Fin d →₀ ℕ, α.degree ≤ n → coeff α F = coeff α G) → constantCoeff ((invDer μ u)^[n] F) = constantCoeff ((invDer μ u)^[n] G) := by
  first | exact @GlobalTheory.LawDer.IterateLocal.constantCoeff_iterate_invDer_congr | exact GlobalTheory.LawDer.IterateLocal.constantCoeff_iterate_invDer_congr | (intros; apply GlobalTheory.LawDer.IterateLocal.constantCoeff_iterate_invDer_congr <;> assumption)
end _root_.GlobalTheory.T
