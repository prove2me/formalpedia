-- Prove2me | solution 2 for GlobalTheory.T.coeff_cob1_homog_lift_binomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:44:22.400476+00:00
-- url     : https://prove2.me/submissions/35379984-ad94-4c23-adb2-781620181ffb

import Mathlib
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffCob1HomogLiftBinomial
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffCob1HomogLiftBinomialStatement
import Theorems.hex_dd.hex_13.Thm_GlobalTheory_CobHom_coeff_cob1_homogeneous_binomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O) (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ (m : ℕ) (h : MvPowerSeries (Fin d) Q), m ≠ 0 → (∀ α : Fin d →₀ ℕ, α.degree ≠ m → coeff α h = 0) → ∀ a e : Fin d →₀ ℕ, (a + e).degree ≤ m → coeff (Finsupp.sumElim a e) (cob1 (up Q μ) h) = if a ≠ 0 ∧ e ≠ 0 then (∏ i, Nat.choose ((a + e) i) (a i) : Q) * coeff (a + e) h else 0 := by
  first | exact @GlobalTheory.CobHom.coeff_cob1_homogeneous_binomial | exact GlobalTheory.CobHom.coeff_cob1_homogeneous_binomial | (intros; apply GlobalTheory.CobHom.coeff_cob1_homogeneous_binomial <;> assumption)
end _root_.GlobalTheory.T
