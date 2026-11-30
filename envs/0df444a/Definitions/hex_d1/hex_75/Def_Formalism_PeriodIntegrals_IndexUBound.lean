-- Prove2me | Definitions.hex_d1.hex_75.Def_Formalism_PeriodIntegrals_IndexUBound
-- name    : Formalism_PeriodIntegrals_IndexUBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T03:50:18.647172+00:00
-- url     : https://prove2.me/theorems/d17521b2-7b28-4db3-8430-803241808696
-- title:
--   Index UBound
-- statement:
--   Definitions and structural lemmas for Index UBound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/IndexUBound.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI.IndexUBound
def IndexUBound : Prop :=
  ∀ (ι : Type) (S : Finset ι) (g : ι → ℕ) (r : ℕ) (y : ℝ),
    (∀ v ∈ S, 2 ≤ g v) → ∑ v ∈ S, 1 / ((g v : ℝ) - 1) ≤ y →
      (1 - y) * ∏ v ∈ S, (g v : ℝ) ^ (r * (r - 1) / 2) ≤
        ∏ v ∈ S, ∏ i ∈ Finset.Ico 1 r, ((g v : ℝ) ^ i - 1)
end PI.IndexUBound


