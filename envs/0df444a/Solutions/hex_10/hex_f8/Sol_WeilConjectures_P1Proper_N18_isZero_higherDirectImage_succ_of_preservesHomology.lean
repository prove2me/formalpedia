-- Prove2me | solution 1 for WeilConjectures.P1Proper.N18.isZero_higherDirectImage_succ_of_preservesHomology
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:12:59.165544+00:00
-- url     : https://prove2.me/submissions/f69f7d08-c8d7-44b5-8e74-d65e49424740

import Mathlib
import Definitions.hex_c7.hex_c8.Def_WeilConjectures_P1Proper_N18Finite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.N18.isZero_higherDirectImage_succ_of_preservesHomology`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.N18

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Vanish

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- An exact direct image has vanishing higher direct images -/
theorem _root_.solution
    [(smallEtalePushforward f).PreservesHomology] (G : SmallEtaleAbelianSheaf Y) (n : ℕ) :
    IsZero ((higherDirectImage f (n + 1)).obj G) := by
  let R := injectiveResolution G
  refine IsZero.of_iso ?_ (higherDirectImageIsoHomology f R n)
  exact (exactAt_map_of_preservesHomology (smallEtalePushforward f)
    (R.cocomplex_exactAt_succ n)).isZero_homology

end Vanish

section BaseChange

variable {X Y X' Y' : Scheme.{u}}
  {f : Y ⟶ X}
  [IsFinite f]

end BaseChange

end WeilConjectures.P1Proper.N18
end

end
