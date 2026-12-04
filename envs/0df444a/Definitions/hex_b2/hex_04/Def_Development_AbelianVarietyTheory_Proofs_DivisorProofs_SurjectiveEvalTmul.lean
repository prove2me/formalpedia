-- Prove2me | Definitions.hex_b2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveEvalTmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveEvalTmul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:20:13.220423+00:00
-- url     : https://prove2.me/theorems/b204eeb5-f510-5ab2-a7aa-fc367d9971c2
-- title:
--   Surjective Eval Tmul
-- statement:
--   Definitions and structural lemmas for Surjective Eval Tmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveEvalTmul.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNaturaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SurjTens
variable {O σ ι : Type} [CommRing O]
open Classical in

def pushVars (j : σ → ι) (f : MvPowerSeries σ O) : MvPowerSeries ι O :=
  fun β => if h : ∃ α : σ →₀ ℕ, Finsupp.mapDomain j α = β then coeff h.choose f else 0
end GlobalTheory.SurjTens


