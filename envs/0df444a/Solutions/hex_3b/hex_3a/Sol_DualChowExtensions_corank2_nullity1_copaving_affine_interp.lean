-- Prove2me | solution 1 for DualChowExtensions.corank2_nullity1_copaving_affine_interp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:10:09.794393+00:00
-- url     : https://prove2.me/submissions/53cea88d-edad-48cf-a942-125382f70012

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open DualChowExtensions

theorem solution (P Q Ar xH n r : Int)
    (h0 : 0 * P + Q = xH) (h1 : 1 * P + Q = Ar) :
    (n - r + 1) * P + Q = (n - r + 1) * Ar - (n - r) * xH := by
  subst h0 h1; ring
