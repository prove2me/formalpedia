-- Prove2me | solution 3 for Formalism.Q3.sgn_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:53:46.213486+00:00
-- url     : https://prove2.me/submissions/8334d279-431b-404e-a951-2776895a0f7e

import Mathlib
import Definitions.hex_d9.hex_f8.Def_Formalism_CMTypeGalois_StatementGroup
import Definitions.hex_f9.hex_40.Def_Formalism_CMTypeGalois_CMTypeFrobenius_KroneckerMeaning
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.Q3
open ZMod
theorem solution : sgn 1 = 1 := by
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
  | (try unfold sgn; first | rfl | simp_all | ring | omega | grind | aesop)
