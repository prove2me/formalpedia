-- Prove2me | solution 3 for Formalism.GM.FrozenVariableComponents.glAct_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:54:53.583855+00:00
-- url     : https://prove2.me/submissions/66110aaa-097d-4ba7-9309-450e6172ca0b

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
open MvPolynomial Finset Formalism.GM.M
variable (p : ℕ) [Fact p.Prime] {N r : ℕ}
theorem solution (LL : Letters N) (j : ℕ) (c d : Fin r) :
    glAct p LL j c d = ∑ i : Fin N, if (i : ℕ) < j then top p LL i c d else 0 := by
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
  | (try unfold top; first | rfl | simp_all | ring | omega | grind | aesop)
