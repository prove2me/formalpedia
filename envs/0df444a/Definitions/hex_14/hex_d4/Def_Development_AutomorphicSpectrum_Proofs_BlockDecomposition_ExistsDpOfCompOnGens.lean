-- Prove2me | Definitions.hex_14.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDpOfCompOnGens
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDpOfCompOnGens
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:24:24.656101+00:00
-- url     : https://prove2.me/theorems/14d44032-3fdd-5d18-997b-03e9420d9d7e
-- title:
--   Exists Dp Of Comp On Gens
-- statement:
--   Definitions and structural lemmas for Exists Dp Of Comp On Gens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDpOfCompOnGens.lean

import Mathlib
import Definitions.hex_b4.hex_7a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIdealLifts_NilpotentDividedPowerTrivial
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
import Definitions.hex_a9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowerEvalTwoVarsRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PositivityTheory.JLift
namespace GlobalTheory.CompanionTheory.JLiftDP
section Comp
open MvPolynomial Finset
def dpBas2 (p : ℕ × ℕ) : MvPolynomial (Fin 2) ℚ :=
  ((p.1.factorial : ℚ)⁻¹ • X 0 ^ p.1) * ((p.2.factorial : ℚ)⁻¹ • X 1 ^ p.2)
end Comp
section Flat
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {I : Ideal R} (κ : DividedPowers I)
def expS (z : R) (y : A) : PowerSeries A :=
  PowerSeries.mk fun n ↦ y ^ n * algebraMap R A (κ.dpow n z)
end Flat
end GlobalTheory.CompanionTheory.JLiftDP


