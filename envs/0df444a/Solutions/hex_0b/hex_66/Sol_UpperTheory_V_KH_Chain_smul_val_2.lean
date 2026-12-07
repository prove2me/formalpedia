-- Prove2me | solution 2 for UpperTheory.V.KH.Chain.smul_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:14:12.707782+00:00
-- url     : https://prove2.me/submissions/c47080e0-efce-41a9-ac40-f7c39f22671f

import Mathlib
import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.KH
theorem solution {G P : Type} [Group G] [Preorder P] [MulAction G P]
    [CovariantClass G P (· • ·) (· < ·)] {p : ℕ} (g : G) (c : Chain P p) (j : Fin (p + 1)) :
    (g • c).1 j = g • c.1 j := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
