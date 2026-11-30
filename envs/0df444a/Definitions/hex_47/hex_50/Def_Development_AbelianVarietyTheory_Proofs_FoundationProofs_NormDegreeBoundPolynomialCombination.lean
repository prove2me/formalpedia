-- Prove2me | Definitions.hex_47.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormDegreeBoundPolynomialCombination
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormDegreeBoundPolynomialCombination
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:37:39.598857+00:00
-- url     : https://prove2.me/theorems/47503c51-95a6-407b-b785-65104520731a
-- title:
--   Norm Degree Bound Polynomial Combination
-- statement:
--   Definitions and structural lemmas for Norm Degree Bound Polynomial Combination, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormDegreeBoundPolynomialCombination.lean

import Mathlib
import Definitions.hex_a7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
namespace GlobalTheory.NormDegree
noncomputable section
variable {k A : Type} [Field k] [CommRing A] [Algebra k[X] A] {n : ℕ}
end
end GlobalTheory.NormDegree


