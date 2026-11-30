-- Prove2me | Definitions.hex_77.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiEigenSublatticeFreeEqDifferentScaled
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiEigenSublatticeFreeEqDifferentScaled
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:20:10.483308+00:00
-- url     : https://prove2.me/theorems/77a288de-bc82-4026-aff3-8165bc62132c
-- title:
--   Pi Eigen Sublattice Free Eq Different Scaled
-- statement:
--   Definitions and structural lemmas for Pi Eigen Sublattice Free Eq Different Scaled, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiEigenSublatticeFreeEqDifferentScaled.lean

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
namespace GlobalTheory.EigenSubFree
open GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference Polynomial
variable {C : Type} [Field C] {w : Valuation C ℝ≥0} {S : Type}
end GlobalTheory.EigenSubFree


