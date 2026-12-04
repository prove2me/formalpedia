-- Prove2me | Definitions.hex_6e.hex_cf.Def_Formalism_LocalToGlobal_ClassSR
-- name    : Formalism_LocalToGlobal_ClassSR
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T19:10:50.902842+00:00
-- url     : https://prove2.me/theorems/6ecfdac9-03ff-54e4-8de1-36f76bcdfdb7
-- title:
--   Class SR
-- statement:
--   Definitions and structural lemmas for Class SR, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ClassSR.lean

import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.L2
def LinkedFamiliesFixedSide : FamClass := fun {_} Fm =>
  ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, Rows.SymmetricRowCompatibility (Fm.ex x hx i)
end Formalism.L2
end


