-- Prove2me | solution 1 for Formalism.L2.Col.pM_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:50:42.789843+00:00
-- url     : https://prove2.me/submissions/817acb25-6023-49ef-9526-a9bcbaec1472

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
theorem _root_.solution (s : Equiv.Perm (Fin n)) : (pM R s)ᵀ = pM R s⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, pM_apply]
  by_cases h : j = s i
  · rw [if_pos h, if_pos (by rw [h]; simp)]
  · rw [if_neg h, if_neg (fun h' => h (by rw [h']; simp))]
end Formalism.L2.Col
