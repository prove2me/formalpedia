-- Prove2me | solution 1 for Formalism.L2.Col.pM_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:49:06.345561+00:00
-- url     : https://prove2.me/submissions/ae9ccad7-40e8-4d5c-b948-f167b5ff5a45

import Mathlib
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Col
open Matrix
variable (R : Type) [CommRing R] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {S : Type} [CommRing S] (f : R →+* S) (s : Equiv.Perm (Fin n)) : (pM R s).map f = pM S s := by
  ext i j
  simp only [Matrix.map_apply, pM_apply]
  split_ifs <;> simp
end Formalism.L2.Col
