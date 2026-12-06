-- Prove2me | solution 2 for GlobalTheory.T.convPow_ofConv_sub_constantCoeff_invariantDerivation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:06:31.71384+00:00
-- url     : https://prove2.me/submissions/e3c2cb57-cf44-406d-9349-1ba8fce36d00

import Mathlib
import Definitions.hex_38.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowOfConvSubConstantCoeffInvariantDerivation
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_c6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowOfConvSubConstantCoeffInvariantDerivationStatement
import Theorems.hex_f6.hex_7a.Thm_GlobalTheory_LawDer_convPow_ev_sub_constantCoeff_iterate_mem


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
theorem _root_.solution : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (n : ℕ) (m : Ideal O), (p : O) ∈ m → ∀ (u : Fin d → O) (φ : G.dual.A n), (∀ F, φ (c.ev n F) - ∑ i, u i * lin F i ∈ m) → ∀ (k : ℕ) (F : MvPowerSeries (Fin d) O), (φ ^ k) (c.ev n F) - constantCoeff ((invDer c.μ u)^[k] F) ∈ m := by
  first | exact @GlobalTheory.LawDer.convPow_ev_sub_constantCoeff_iterate_mem | exact GlobalTheory.LawDer.convPow_ev_sub_constantCoeff_iterate_mem | (intros; apply GlobalTheory.LawDer.convPow_ev_sub_constantCoeff_iterate_mem <;> assumption)
end _root_.GlobalTheory.T
