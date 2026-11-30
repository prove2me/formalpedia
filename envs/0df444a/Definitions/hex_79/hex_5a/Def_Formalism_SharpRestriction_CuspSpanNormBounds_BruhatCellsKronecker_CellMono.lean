-- Prove2me | Definitions.hex_79.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellMono
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellMono
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:10:04.24096+00:00
-- url     : https://prove2.me/theorems/795aa377-045d-4f36-b792-adad745a85a4
-- title:
--   Cell Mono
-- statement:
--   Definitions and structural lemmas for Cell Mono, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellMono.lean

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Matrix
section
variable {K : Type} [Field K] {n : ℕ}
def cmonoE (p q : Fin n) (y : K) : Matrix (Fin n) (Fin n) K := fun a b => if a = p ∧ b = q then y else 0
end
end Formalism.MainNotions.BridgeLemma
end


