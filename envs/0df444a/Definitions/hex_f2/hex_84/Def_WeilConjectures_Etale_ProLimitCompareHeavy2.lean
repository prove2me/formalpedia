-- Prove2me | Definitions.hex_f2.hex_84.Def_WeilConjectures_Etale_ProLimitCompareHeavy2
-- name    : WeilConjectures_Etale_ProLimitCompareHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:11:36.569831+00:00
-- url     : https://prove2.me/theorems/f2841833-d485-5c0c-9912-05e5dabd6cb1
-- title:
--   Injectivity of the Ext comparison in degree zero, up to transition
-- statement:
--   A degree-zero class on a stage whose comparison vanishes dies at a later stage (`cmp_zero_eq_zero`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_80.hex_28.Def_WeilConjectures_Etale_ProLimitSectionsHeavy1
import Definitions.hex_46.hex_85.Def_WeilConjectures_Etale_ProLimitCompare

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Injectivity of the Ext comparison in degree zero, up to transition -/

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
lemma cmp_zero_eq_zero (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) (l : Over i)
    (x : Ext (freeSheaf (Scheme.smallEtaleTopology Y) (stageObj i V l)) G 0)
    (hx : cmp p hp i V 0 G l x = 0) :
    ∃ (l₂ : Over i) (b : l₂ ⟶ l), (zeta i V b).comp x (zero_add 0) = 0 := by
  have h := cmp_zero_eq p hp i V G l x
  rw [hx, extFreeZeroEquiv_zero] at h
  have h1 := injective_toSheafify hc p hp G i V (h.symm.trans (map_zero _).symm)
  obtain ⟨l₂, b, hb⟩ := exists_stageHom_eq_zero hc p hp i G.obj V l _ h1
  refine ⟨l₂, b, (extFreeZeroEquiv _ _ G).injective ?_⟩
  rw [extFreeZeroEquiv_naturality, extFreeZeroEquiv_zero]
  exact hb

end ProLim

end WeilConjectures.Etale


