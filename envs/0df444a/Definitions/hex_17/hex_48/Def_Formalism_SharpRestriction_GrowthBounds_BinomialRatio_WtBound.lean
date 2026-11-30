-- Prove2me | Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T21:05:23.329827+00:00
-- url     : https://prove2.me/theorems/17488d01-975a-5184-8e03-b35e3265f149
-- title:
--   Wt Bound
-- statement:
--   Definitions and structural lemmas for Wt Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WtBound.lean

import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
section Shape
variable {s r : ℕ} {A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}
def wbK (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (n t : ℕ) : ℤ :=
  if h : n < 2 * s + 2 ∧ t < r then mu ⟨n, h.1⟩ ⟨t + 1, by omega⟩ else 0
end Shape
end Formalism.MainNotions.ColumnSystems.Pf


