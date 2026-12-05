-- Prove2me | Definitions.hex_db.hex_1d.Def_WeilConjectures_Etale_EtaleMapIdIso
-- name    : WeilConjectures_Etale_EtaleMapIdIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:38.644246+00:00
-- url     : https://prove2.me/theorems/db1df26d-f300-5e8f-b25d-69c9c7fc6102
-- title:
--   The étale-site functor of the identity is the identity
-- statement:
--   For a scheme $X$, `etaleMapIdIso X` is the isomorphism between the functor induced by $1_X$ on the small étale site of $X$ and the identity functor (identity on each étale $W\to X$).
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The étale-site functor of the identity is the identity -/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- The isomorphism between the functor of the small étale site induced by `𝟙 X` and the identity. -/
def etaleMapIdIso (X : Scheme.{0}) : etaleMap (𝟙 X) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun W ↦ MorphismProperty.Over.isoMk (Iso.refl _) (by simp))
    (by
      intro W W' φ
      apply MorphismProperty.Over.Hom.ext
      change φ.left ≫ 𝟙 W'.left = 𝟙 W.left ≫ φ.left
      rw [Category.comp_id, Category.id_comp])

end WeilConjectures.Etale


