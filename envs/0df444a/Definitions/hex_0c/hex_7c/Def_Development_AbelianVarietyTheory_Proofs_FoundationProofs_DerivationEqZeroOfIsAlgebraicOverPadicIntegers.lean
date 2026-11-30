-- Prove2me | Definitions.hex_0c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationEqZeroOfIsAlgebraicOverPadicIntegers
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationEqZeroOfIsAlgebraicOverPadicIntegers
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:36:46.826313+00:00
-- url     : https://prove2.me/theorems/0c7c820d-1970-5d6a-91cf-3a28cae04553
-- title:
--   Derivation Eq Zero Of Is Algebraic Over Padic Integers
-- statement:
--   Definitions and structural lemmas for Derivation Eq Zero Of Is Algebraic Over Padic Integers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationEqZeroOfIsAlgebraicOverPadicIntegers.lean

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
namespace GlobalTheory.K5.DerAlg
open Polynomial
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
abbrev phiZ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω] : ℤ_[p] →+* Ω :=
  (algebraMap (O0 p) Ω).comp (algebraMap ℤ_[p] (O0 p))
end GlobalTheory.K5.DerAlg


