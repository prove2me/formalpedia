-- Prove2me | Definitions.hex_6b.hex_e1.Def_WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy1
-- name    : WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:22:03.109747+00:00
-- url     : https://prove2.me/theorems/6be1a798-d7d8-57fa-b89d-0dfcfdbdec30
-- title:
--   A torsion sheaf is the colimit of its finitely presented torsion quotients
-- statement:
--   For a torsion abelian sheaf $F$ on $X_{ét}$, the cocone of the presentation diagram of $F$ (cokernels of finite sums of generators by finite sums of relations) is a colimit (`nonempty_isColimit_cocone`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.2 (tag 03SA): on a quasi-compact quasi-separated scheme a torsion abelian sheaf is a filtered colimit of constructible abelian sheaves, p. 122. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_af.hex_de.Thm_WeilConjectures_Etale_TorsionColim_locallyGenerated_cocone
import Theorems.hex_86.hex_14.Thm_WeilConjectures_Etale_TorsionColim_locallyKilled_cocone
import Definitions.hex_20.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A torsion sheaf is the colimit of its finitely presented torsion quotients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

theorem nonempty_isColimit_cocone {F : SmallEtaleAbelianSheaf X}
    (hF : HenselPair.IsTorsionSheaf F) : Nonempty (IsColimit (cocone F)) :=
  isColimit_of_local (WeilConjectures.Etale.TorsionColim.locallyGenerated_cocone hF) WeilConjectures.Etale.TorsionColim.locallyKilled_cocone

end WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.HenselPair

open WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [CommRing A] (I : Ideal A)


end WeilConjectures.Etale.HenselPair


