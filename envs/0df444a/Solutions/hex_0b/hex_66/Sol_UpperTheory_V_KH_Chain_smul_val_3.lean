-- Prove2me | solution 3 for UpperTheory.V.KH.Chain.smul_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:27.408029+00:00
-- url     : https://prove2.me/submissions/ed18c15f-eb2b-4012-bc98-33b95d45c808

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
