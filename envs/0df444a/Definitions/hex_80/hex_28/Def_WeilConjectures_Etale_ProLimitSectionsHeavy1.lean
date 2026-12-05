-- Prove2me | Definitions.hex_80.hex_28.Def_WeilConjectures_Etale_ProLimitSectionsHeavy1
-- name    : WeilConjectures_Etale_ProLimitSectionsHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:56:54.759977+00:00
-- url     : https://prove2.me/theorems/8028ae22-926a-5e36-b26a-47fbfa09248e
-- title:
--   Sheafification of the Kan extension is injective on descended objects
-- statement:
--   For a quasi-compact quasi-separated étale $E_i$-object $V$, `toSh p F` is injective on sections over $V_\infty$ (`injective_toSheafify`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_07.hex_60.Thm_WeilConjectures_Etale_ProLim_exists_desc_refinement
import Theorems.hex_da.hex_42.Thm_WeilConjectures_Etale_ProLim_lan_eq_zero_of_family
import Definitions.hex_19.hex_3c.Def_WeilConjectures_Etale_ProLimitSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sheafification of the Kan extension is injective on descended objects -/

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

theorem injective_toSheafify (i : I) (V : (E.obj i).left.Etale) [CompactSpace V.left]
    [QuasiSeparatedSpace V.left] :
    Function.Injective ((toSh p F).app (op (limObj (c := c) i V))) := by
  intro x y hxy
  have hS := Presheaf.equalizerSieve_mem (Scheme.smallEtaleTopology c.pt) (toSh p F) x y hxy
  obtain ⟨ι, _, k, a, V', hV', d, hdS, hsurj⟩ := exists_desc_refinement hc i V hS
  have := lan_eq_zero_of_family hc p hp F d hsurj (x - y) (fun α ↦ by
    rw [map_sub, sub_eq_zero]
    exact hdS α)
  exact sub_eq_zero.mp this

end WeilConjectures.Etale.ProLim


