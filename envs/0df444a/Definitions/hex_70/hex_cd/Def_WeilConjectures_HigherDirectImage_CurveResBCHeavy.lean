-- Prove2me | Definitions.hex_70.hex_cd.Def_WeilConjectures_HigherDirectImage_CurveResBCHeavy
-- name    : WeilConjectures_HigherDirectImage_CurveResBCHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:00:05.166226+00:00
-- url     : https://prove2.me/theorems/70cd87c2-99b6-5495-954f-ae51473a45b3
-- title:
--   Restriction commutes with finite pushforward cohomology
-- statement:
--   In the same cartesian square, $\mathrm{res}_{g'}\circ h_f=h_{f'}\circ(\mathrm{bc})_*\circ\mathrm{res}_g$ on $H^q(X,f_*G)$, where $h_f:H^q(X,f_*G)\to H^q(Y,G)$ is restriction followed by the counit.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959), p. 84. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_94.hex_ab.Def_WeilConjectures_HigherDirectImage_CurveResFiniteHeavy1
import Definitions.hex_71.hex_d4.Def_WeilConjectures_HigherDirectImage_CurveResBC

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction commutes with finite pushforward cohomology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Res

open WeilConjectures.Etale WeilConjectures.Etale.CohPb WeilConjectures.Etale.GabberAffine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false


variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

theorem res_hfin (G : SmallEtaleAbelianSheaf Y) (q : ℕ)
    (y : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X))
      ((smallEtalePushforward f).obj G) q) :
    res g' G q (hfin f G q y) =
      hfin f' ((smallEtalePullback g').obj G) q
        ((res g _ q y).comp (Ext.mk₀ ((bcMap h).app G)) (add_zero q)) := by
  rw [hfin_apply, hfin_apply, Gabber.res_comp_mk₀, Gabber.res_comp_mk₀, res_comp, res_comp,
    res_congr h.w.symm]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Category.assoc]
  rw [bc_counit h G]

end WeilConjectures.HigherDirectImage.Res


