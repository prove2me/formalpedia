-- Prove2me | Definitions.hex_4f.hex_e7.Def_WeilConjectures_Etale_RSL_IsLimitOverEtaleDiagram
-- name    : WeilConjectures_Etale_RSL_IsLimitOverEtaleDiagram
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:44.872328+00:00
-- url     : https://prove2.me/theorems/4fe708c6-42c6-5b56-87bf-207702ce7cb5
-- title:
--   A limit over the objects above a fixed index, viewed among étale schemes
-- statement:
--   Let $D:I\to\mathrm{Sch}$ be a cofiltered diagram with a limit cone $c$, $i\in I$, and assume $D(g)$ étale for all $g:j\to i$. `isLimitOverEtaleDiagram` is the limit structure on the cone $c$ restricted to the category of objects over $i$, as a cone over the diagram $j\mapsto D(j)$ of étale schemes over $D(i)$ (forgotten to schemes). It comes from the initiality of the forgetful functor from objects over $i$.
-- source:
--   Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 2.3 (tag 01YZ), p. 2. Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 17.4 (tag 002R), p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4e.hex_8f.Def_WeilConjectures_Etale_RSL_OverEtaleDiagram

/-! # Definition of `WeilConjectures.Etale.RSL.isLimitOverEtaleDiagram` (published as a definition, D328) -/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.RSL

def isLimitOverEtaleDiagram {I : Type} [SmallCategory I] [IsCofiltered I]
    (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c) (i : I)
    (hEtale : ∀ {j : I} (g : j ⟶ i), Etale (D.map g)) :
    IsLimit (C := Scheme.{0}) (F := WeilConjectures.Etale.ProLim.Ed
      (overEtaleDiagram D i hEtale)) (c.whisker (Over.forget i)) :=
  (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc

end WeilConjectures.Etale.RSL
end

end


