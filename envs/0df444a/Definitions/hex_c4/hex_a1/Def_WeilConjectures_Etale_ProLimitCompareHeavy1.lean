-- Prove2me | Definitions.hex_c4.hex_a1.Def_WeilConjectures_Etale_ProLimitCompareHeavy1
-- name    : WeilConjectures_Etale_ProLimitCompareHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:11:08.631165+00:00
-- url     : https://prove2.me/theorems/c4a132fa-f16f-5211-80b7-949525ee90e5
-- title:
--   Surjectivity of the Ext comparison in degree zero
-- statement:
--   Every degree-zero class on the descended object $V_\infty$ with values in $p^{*}G$ comes from some stage (`cmp_zero_surjective`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_52.hex_b9.Thm_WeilConjectures_Etale_ProLim_surjective_toSheafify
import Definitions.hex_46.hex_85.Def_WeilConjectures_Etale_ProLimitCompare

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Surjectivity of the Ext comparison in degree zero -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

namespace ProLim

open Cech

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  (i : I) (V : (E.obj i).left.Etale)

variable [CompactSpace V.left] [QuasiSeparatedSpace V.left]

include hc in
lemma cmp_zero_surjective (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})
    (z : Ext (freeSheaf (Scheme.smallEtaleTopology c.pt) (limObj (c := c) i V)) ((pstar p).obj G) 0) :
    ∃ (l : Over i) (x : Ext (freeSheaf (Scheme.smallEtaleTopology Y) (stageObj i V l)) G 0),
      cmp p hp i V 0 G l x = z := by
  obtain ⟨w, hw⟩ := surjective_toSheafify hc p hp G i V
    (extFreeZeroEquiv (Scheme.smallEtaleTopology c.pt) _ ((pstar p).obj G) z)
  obtain ⟨l, y, hy⟩ := exists_kappa_eq hc p hp i G.obj V w
  refine ⟨l, (extFreeZeroEquiv _ _ G).symm y, (extFreeZeroEquiv _ _ _).injective ?_⟩
  rw [cmp_zero_eq, Equiv.apply_symm_apply, hy, hw]

end ProLim

end WeilConjectures.Etale


