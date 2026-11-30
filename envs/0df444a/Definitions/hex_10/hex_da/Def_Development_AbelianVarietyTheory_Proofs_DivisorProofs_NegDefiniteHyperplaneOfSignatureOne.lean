-- Prove2me | Definitions.hex_10.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefiniteHyperplaneOfSignatureOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefiniteHyperplaneOfSignatureOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:05:16.569663+00:00
-- url     : https://prove2.me/theorems/10daef68-9af6-5960-a5a9-b6cd32cfc39c
-- title:
--   Neg Definite Hyperplane Of Signature One
-- statement:
--   Definitions and structural lemmas for Neg Definite Hyperplane Of Signature One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKCx
open scoped TensorProduct
namespace GlobalTheory.HermitianSignatureForms
section Forms
variable {n : ℕ}
def S (H : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) : ℂ := star x ⬝ᵥ H *ᵥ y
end Forms
section Algebra
variable {n : ℕ}
end Algebra
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.HermitianSignatureForms


