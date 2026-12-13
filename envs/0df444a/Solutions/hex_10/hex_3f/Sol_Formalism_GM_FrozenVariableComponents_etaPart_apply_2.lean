-- Prove2me | solution 2 for Formalism.GM.FrozenVariableComponents.etaPart_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:34.146325+00:00
-- url     : https://prove2.me/submissions/31697867-8945-4022-a1bc-4ca9e4a67776

import Mathlib
import Definitions.hex_a2.hex_6e.Def_Formalism_MahlerMeasure_IsFrozenInv
import Definitions.hex_1f.hex_2f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FreezeY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.FrozenVariableComponents
open MvPolynomial Finset
variable {N r : ℕ}
theorem solution (m : Fin (N + 1) × Fin r →₀ ℕ) (c : Fin r) :
    etaPart m c = m (Fin.last N, c) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold etaPart; try unfold Fin.last; first | rfl | simp_all | ring | omega | grind | aesop)
