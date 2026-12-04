-- Prove2me | Definitions.hex_b0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealSubstOfConstantCoeffZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealSubstOfConstantCoeffZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:04:37.378183+00:00
-- url     : https://prove2.me/theorems/b0ac127a-727e-57c4-b6de-77af94314216
-- title:
--   Diff Coeffs In Ideal Subst Of Constant Coeff Zero
-- statement:
--   Definitions and structural lemmas for Diff Coeffs In Ideal Subst Of Constant Coeff Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiffCoeffsInIdealSubstOfConstantCoeffZero.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QLog.SubstDiff
variable {τ B : Type} [CommRing B]
def euler (j : τ) (g : MvPowerSeries τ B) : MvPowerSeries τ B :=
  fun γ => (γ j : B) * coeff γ g
variable {Q : Type} [CommRing Q] [Algebra B Q]
end GlobalTheory.QLog.SubstDiff


