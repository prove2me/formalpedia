-- Prove2me | Definitions.hex_40.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_NeglogPowMul
-- name    : Formalism_SharpRestriction_GrowthBounds_FockGramWindow_NeglogPowMul
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T12:19:18.357676+00:00
-- url     : https://prove2.me/theorems/40002b66-f816-597d-85b9-d93373159fa1
-- title:
--   Neglog Pow Mul
-- statement:
--   Definitions and structural lemmas for Neglog Pow Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/NeglogPowMul.lean

import Definitions.hex_9a.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_BinMatNatDegreeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.GM
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} {r : ℕ} (w e : Fin r → σ)
end Formalism.MainNotions.G.GramWindowAlt
end


