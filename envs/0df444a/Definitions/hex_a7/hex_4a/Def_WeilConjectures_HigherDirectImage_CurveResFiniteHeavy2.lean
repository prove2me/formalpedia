-- Prove2me | Definitions.hex_a7.hex_4a.Def_WeilConjectures_HigherDirectImage_CurveResFiniteHeavy2
-- name    : WeilConjectures_HigherDirectImage_CurveResFiniteHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T17:59:57.635844+00:00
-- url     : https://prove2.me/theorems/a74a40de-3173-529f-a7fd-01be62b51d04
-- title:
--   Cohomology of a finite pushforward by restriction
-- statement:
--   `hfinEquiv`: for $f$ finite, `hfin` is an isomorphism $H^q(X,f_*G)\cong H^q(Y,G)$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Res.hfin_bijective` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP), p. 83. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 54.2 (tag 03QC), Leray spectral sequence, p. 82. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_db.hex_22.Thm_WeilConjectures_HigherDirectImage_Res_hfin_bijective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology of a finite pushforward by restriction -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Res

open WeilConjectures.Etale WeilConjectures.Etale.CohPb WeilConjectures.Etale.GabberAffine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Scheme.{u}}

section Finite

variable (f : Y ⟶ X)

/-- `H^q(X, f_* G) ≃ H^q(Y, G)` for `f` finite, by restriction. -/
def hfinEquiv [IsFinite f] (G : SmallEtaleAbelianSheaf Y) (q : ℕ) :
    Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) ((smallEtalePushforward f).obj G) q ≃+
      Ext (freeSheaf (smallEtaleSiteTopology Y) (topEtale Y)) G q :=
  AddEquiv.ofBijective (hfin f G q) (WeilConjectures.HigherDirectImage.Res.hfin_bijective f G q)

end Finite

end WeilConjectures.HigherDirectImage.Res


