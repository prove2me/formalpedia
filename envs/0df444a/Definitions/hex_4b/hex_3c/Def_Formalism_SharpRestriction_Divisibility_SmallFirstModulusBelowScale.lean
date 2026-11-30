-- Prove2me | Definitions.hex_4b.hex_3c.Def_Formalism_SharpRestriction_Divisibility_SmallFirstModulusBelowScale
-- name    : Formalism_SharpRestriction_Divisibility_SmallFirstModulusBelowScale
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T09:08:29.119141+00:00
-- url     : https://prove2.me/theorems/4b3ce532-fb4c-59df-ac3f-e38c79016fdc
-- title:
--   Small First Modulus Below Scale
-- statement:
--   Definitions and structural lemmas for Small First Modulus Below Scale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SmallFirstModulusBelowScale.lean

import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.DIV.Align
open Formalism.BasicNotions Formalism.MainNotions
def SmallFirstModulusBelowScale {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), ((AbsolutelyIrreducibleSpan.q0 (Fm.D x i) : ℕ) : ℝ) < (Fm.L x i).sc.X'
end Formalism.MainNotions.DIV.Align
end


