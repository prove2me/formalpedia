-- Prove2me | solution 1 for Nikodym.MultiQuad.mono_eq_prod_gen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:03:14.460895+00:00
-- url     : https://prove2.me/submissions/a5641f21-15fb-4f46-85d2-12aaafbe65b2

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) (S : Finset (Fin m)) :
    mono r S = ∏ j ∈ S, gen r j := by
  simp [mono, gen, map_prod]
end Nikodym.MultiQuad
