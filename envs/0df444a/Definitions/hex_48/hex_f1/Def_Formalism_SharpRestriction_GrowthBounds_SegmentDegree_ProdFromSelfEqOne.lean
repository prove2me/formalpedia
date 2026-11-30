-- Prove2me | Definitions.hex_48.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ProdFromSelfEqOne
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ProdFromSelfEqOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:02:31.78242+00:00
-- url     : https://prove2.me/theorems/48f1d1ba-7945-5b2c-9f3c-15d45a9bb2ca
-- title:
--   Prod From Self Eq One
-- statement:
--   Definitions and structural lemmas for Prod From Self Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ProdFromSelfEqOne.lean

import Definitions.hex_07.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DomOfStripDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}
def prodFrom (r K n0 : ℕ) (B : Fin N → ℕ) (s : ℕ) : ℕ :=
  ∏ i : Fin N, if s ≤ i.val ∧ i.val < n0 then Nat.choose (B i + (r + K) - 1) (r + K - 1) else 1
section
variable {n0 : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} {od : Fin N → Fin N} {bb : Fin N → ℝ} {a La : ℝ} {p : ℕ}
end
end Formalism.MainNotions.SelectionLemmas.Pf.T


