-- Prove2me | Definitions.hex_4e.hex_8f.Def_WeilConjectures_Etale_RSL_OverEtaleDiagram
-- name    : WeilConjectures_Etale_RSL_OverEtaleDiagram
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:38.423282+00:00
-- url     : https://prove2.me/theorems/4e8fdadf-4fce-595f-8c32-11b73995716a
-- title:
--   A diagram of schemes étale over one of its terms, as étale schemes over it
-- statement:
--   Let $D:I\to\mathrm{Sch}$ be a diagram, $i\in I$, and assume $D(g)$ is étale for every $g:j\to i$. `overEtaleDiagram D i hEtale` is the functor from the category of objects over $i$ to the category of étale schemes over $D(i)$ sending $g:j\to i$ to $D(j)\xrightarrow{D(g)}D(i)$.
-- source:
--   Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 2.3 (tag 01YZ), p. 2. Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 17.4 (tag 002R), p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A diagram of schemes étale over one of its terms, as étale schemes over it -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.RSL

/-- The functor sending an object `j ⟶ i` to `D j` as an étale scheme over `D i`. -/
def overEtaleDiagram {I : Type} [SmallCategory I] (D : I ⥤ Scheme.{0}) (i : I)
    (hEtale : ∀ {j : I} (g : j ⟶ i), Etale (D.map g)) :
    Over i ⥤ (D.obj i).Etale where
  obj j := @Scheme.Etale.mk (D.obj i) (D.obj j.left) (D.map j.hom) (hEtale j.hom)
  map {j k} a := MorphismProperty.Over.homMk (D.map a.left)
    (by
      change D.map a.left ≫ D.map k.hom = D.map j.hom
      rw [← CategoryTheory.Functor.map_comp, Over.w]) trivial
  map_id j := MorphismProperty.Over.Hom.ext (D.map_id j.left)
  map_comp a b := MorphismProperty.Over.Hom.ext (D.map_comp a.left b.left)

end WeilConjectures.Etale.RSL


