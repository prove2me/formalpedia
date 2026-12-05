-- Prove2me | Definitions.hex_f3.hex_cb.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeFunctor
-- name    : WeilConjectures_CurveTrace_PerfectGodementBaseChangeFunctor
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:07.010071+00:00
-- url     : https://prove2.me/theorems/f3cbce86-d2f4-5e61-859d-7e8c47c231a7
-- title:
--   The Godement step under an isomorphism
-- statement:
--   The Godement step of a sheaf $F$ is the product over the points $x$ of $X$ of the skyscraper sheaves of the stalks of $F$ at the canonical geometric point over $x$. `stepBaseChange f`: the comparison $f^{*}\circ$ step $\to$ step $\circ f^{*}$ for an isomorphism $f$, compatible with units.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_87.hex_8a.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Godement step under an isomorphism -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]

/-- The comparison of Godement steps along an isomorphism. -/
def stepBaseChange : step Y ⋙ smallEtalePullback f ⟶ smallEtalePullback f ⋙ step X where
  app F := Pi.lift fun x : X =>
    (smallEtalePullback f).map (Pi.π (fun y : Y => (component Y y).obj F) (f x)) ≫
      componentBaseChangeMap f x F
  naturality F H a := by
    apply Pi.hom_ext
    intro x
    simp only [Functor.comp_map, Category.assoc, Pi.lift_π, Pi.lift_π_assoc]
    have h : (step Y).map a ≫ Pi.π (fun y : Y => (component Y y).obj H) (f x) =
        Pi.π (fun y : Y => (component Y y).obj F) (f x) ≫ (component Y (f x)).map a := by
      simp only [step, Pi.lift_π]
    rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc,
      componentBaseChange_naturality]
    simp only [step, Pi.lift_π, Pi.lift_π_assoc, Category.assoc]

theorem stepBaseChange_unit (F : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback f).map ((unit Y).app F) ≫ (stepBaseChange f).app F =
      (unit X).app ((smallEtalePullback f).obj F) := by
  apply Pi.hom_ext
  intro x
  simp only [stepBaseChange, Category.assoc, Pi.lift_π, Pi.lift_π_assoc]
  rw [← Category.assoc, ← Functor.map_comp]
  have h : (unit Y).app F ≫ Pi.π (fun y : Y => (component Y y).obj F) (f x) =
      ((point Y (f x)).skyscraperSheafAdjunction (A := Ab.{1})).unit.app F := by
    simp only [unit, Pi.lift_π]
  rw [h, componentBaseChange_unit]
  simp only [unit, Pi.lift_π]

end WeilConjectures.CurveTrace.Godement


