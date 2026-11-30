-- Prove2me | Definitions.hex_33.hex_e3.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_CutsExist
-- name    : Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_CutsExist
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T18:47:24.027866+00:00
-- url     : https://prove2.me/theorems/33e361cc-fb33-447c-b26f-8625292bda13
-- title:
--   Cuts Exist
-- statement:
--   Definitions and structural lemmas for Cuts Exist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/CutsExist.lean

import Definitions.hex_7f.hex_b2.Def_Formalism_TruncatedSeriesCounting_PowMemSpanOfMemSpanLinearDistinguished
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds
namespace ClusterCuts
variable (j : ℕ) (th : ℤ → Prop) [DecidablePred th]
def Step (x y : ℤ) : Prop :=
  (∀ i : ℕ, 1 ≤ i → i ≤ j → ¬ th (x + i)) ∧ (j : ℤ) ≤ y - x ∧ y - x ≤ 3 * j + 1 ∧
    ((Finset.Ioc x y).filter th).card ≤ 2
def Chain (a b : ℤ) : Prop :=
  ∃ (m : ℕ) (c : ℕ → ℤ), 1 ≤ m ∧ c 0 = a ∧ c m = b ∧ ∀ k < m, Step j th (c k) (c (k + 1))
def ClustersZ : Prop :=
  ∀ t : ℤ, th t → (∀ k : ℕ, 1 ≤ k → k ≤ j → ¬ th (t - k)) ∨
    (∃ d : ℕ, 1 ≤ d ∧ d ≤ j ∧ th (t - d) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ d + j → k ≠ d → ¬ th (t - k))
variable {j th}
end ClusterCuts
end Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds


