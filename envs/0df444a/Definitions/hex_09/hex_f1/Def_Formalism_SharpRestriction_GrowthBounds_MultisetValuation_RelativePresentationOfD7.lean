-- Prove2me | Definitions.hex_09.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RelativePresentationOfD7
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RelativePresentationOfD7
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T07:13:44.552748+00:00
-- url     : https://prove2.me/theorems/09f1abd1-e44c-4327-b5d1-58fd907161d5
-- title:
--   Relative Presentation Of D7
-- statement:
--   Definitions and structural lemmas for Relative Presentation Of D7, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RelativePresentationOfD7.lean

import Definitions.hex_16.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PlaceB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p n' k1 t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ} {lam0 : Fin n' → Fin (k1 + 1) → ℤ}
  {w : ℕ → Fin n' → ℤ}
end Formalism.MainNotions.FormalGroupSystem.Pf


