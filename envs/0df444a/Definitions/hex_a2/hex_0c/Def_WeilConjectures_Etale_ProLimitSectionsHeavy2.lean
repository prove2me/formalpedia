-- Prove2me | Definitions.hex_a2.hex_0c.Def_WeilConjectures_Etale_ProLimitSectionsHeavy2
-- name    : WeilConjectures_Etale_ProLimitSectionsHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:59:40.447402+00:00
-- url     : https://prove2.me/theorems/a20c25b3-ff9d-5b0f-bb6c-3161c3d9d1e8
-- title:
--   Sheafification of the Kan extension is bijective on descended objects
-- statement:
--   For a quasi-compact quasi-separated étale $E_i$-object $V$, `toSh p F` is bijective on sections over $V_\infty$ (`bijective_toSheafify`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_52.hex_b9.Thm_WeilConjectures_Etale_ProLim_surjective_toSheafify
import Definitions.hex_80.hex_28.Def_WeilConjectures_Etale_ProLimitSectionsHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sheafification of the Kan extension is bijective on descended objects -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  (F : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})

include hc hp in

theorem bijective_toSheafify (i : I) (V : (E.obj i).left.Etale) [CompactSpace V.left]
    [QuasiSeparatedSpace V.left] :
    Function.Bijective ((toSh p F).app (op (limObj (c := c) i V))) :=
  ⟨injective_toSheafify hc p hp F i V, surjective_toSheafify hc p hp F i V⟩

end WeilConjectures.Etale.ProLim


