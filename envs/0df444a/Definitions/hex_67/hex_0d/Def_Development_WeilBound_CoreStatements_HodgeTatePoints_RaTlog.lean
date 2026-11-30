-- Prove2me | Definitions.hex_67.hex_0d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaTlog
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_RaTlog
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:58:52.782462+00:00
-- url     : https://prove2.me/theorems/670d6f06-d0ba-4c71-87ca-5717c5a99931
-- title:
--   Ra Tlog
-- statement:
--   Definitions and structural lemmas for Ra Tlog, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaTlog.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
noncomputable section
namespace PositivityTheory.HtPt.Ra
open Polynomial
def logPoly {O : Type} [CommRing O] (p : ℕ) (c : ℕ → O) : O[X] :=
  ∑ k ∈ Finset.Ico 1 p, C ((-1) ^ (k - 1) * c k) * X ^ k
section Val
variable {K : Type} [Field K] (v : Valuation K NNReal)
def tl (p : ℕ) (x : K) : K := ∑ k ∈ Finset.Ico 1 p, (-1) ^ (k - 1) * (x - 1) ^ k / (k : K)
end Val
end PositivityTheory.HtPt.Ra


