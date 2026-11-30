-- Prove2me | Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimes
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimes
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:30:44.255572+00:00
-- url     : https://prove2.me/theorems/0561c8ef-92f3-5c1e-bcac-72a94b4230fd
-- title:
--   Non Lth Power Reduction Almost All Primes
-- statement:
--   Definitions and structural lemmas for Non Lth Power Reduction Almost All Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonLthPowerReductionAlmostAllPrimes.lean

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationExtensionUniqueBertiniNoetherStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
namespace GlobalTheory.LthPowRed
open Polynomial
end GlobalTheory.LthPowRed
namespace GlobalTheory.LthPowRed
open Polynomial
def GaussOver {F L : Type} [Field F] [Field L] [Algebra F L] (V : ValuationSubring F) (t : L)
    (W : ValuationSubring L) : Prop :=
  (∀ a : F, algebraMap F L a ∈ W ↔ a ∈ V) ∧ (∀ P : Polynomial F, (∀ i, P.coeff i ∈ V) →
    (∃ i, P.coeff i ∈ V ∧ P.coeff i ≠ 0 ∧ (P.coeff i)⁻¹ ∈ V) → W.valuation (Polynomial.aeval t P) = 1)
end GlobalTheory.LthPowRed
namespace GlobalTheory.LthPowRed
open Polynomial
end GlobalTheory.LthPowRed


