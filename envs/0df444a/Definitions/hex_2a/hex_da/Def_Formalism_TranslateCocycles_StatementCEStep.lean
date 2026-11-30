-- Prove2me | Definitions.hex_2a.hex_da.Def_Formalism_TranslateCocycles_StatementCEStep
-- name    : Formalism_TranslateCocycles_StatementCEStep
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:33:37.626384+00:00
-- url     : https://prove2.me/theorems/2adae365-56c9-44ff-9bd6-3df7ff8c8998
-- title:
--   Statement CEStep
-- statement:
--   Definitions and structural lemmas for Statement CEStep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TranslateCocycles/StatementCEStep.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.CG
def CECondition : Prop :=
  ∀ (C CE f m N t η : ℝ), 0 ≤ C → 0 ≤ f → 0 ≤ m → 0 ≤ N → 0 ≤ t → t ≤ N → 0 ≤ η → 2 * C ≤ CE →
    C * f * m * N * (N + t) + C * f * m ^ 3 * η ≤ m * CE * f * (N ^ 2 + m ^ 2 * η)
def ColumnPlaceCE : Prop :=
  ∀ (J : Finset ℕ) (col vc C CE f m N t η : ℝ) (nn : ℕ → ℝ),
    0 ≤ C → 0 ≤ f → 0 ≤ m → 0 ≤ N → 0 ≤ t → t ≤ N → 0 ≤ η → 2 * C ≤ CE → vc = 0 →
    -(∑ j ∈ J, nn j) + vc - (C * f * m * N * (N + t) + C * f * m ^ 3 * η) ≤ col →
      -(∑ j ∈ J, nn j) - m * CE * f * (N ^ 2 + m ^ 2 * η) ≤ col
end Formalism.CG


