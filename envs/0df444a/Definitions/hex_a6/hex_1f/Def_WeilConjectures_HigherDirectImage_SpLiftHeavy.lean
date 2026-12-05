-- Prove2me | Definitions.hex_a6.hex_1f.Def_WeilConjectures_HigherDirectImage_SpLiftHeavy
-- name    : WeilConjectures_HigherDirectImage_SpLiftHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:09.336627+00:00
-- url     : https://prove2.me/theorems/a61faaa3-8720-5fe2-93ec-35afa9092008
-- title:
--   Bijectivity of germ maps is stable under specialization
-- statement:
--   For geometric points $\bar s,\bar t$ of a scheme $S$ (separably closed fields), a morphism of points $\alpha:\bar t\to\bar s$ (a morphism of the fibre functors) is a specialization, with specialization maps $\mathrm{sp}_\alpha:F_{\bar s}\to F_{\bar t}$ on stalks. If all specialization maps of $F$ are bijective, the bijectivity of a germ map depends only on the underlying point of $W$, and the set of points where it holds is stable under specialization and generization.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Sp.exists_fac_geomPt` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remark 75.3 (tag 0GJ5), lifting specializations, p. 132. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 75.5 (tag 0GJ7), p. 133. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_ce.hex_50.Thm_WeilConjectures_HigherDirectImage_Sp_exists_fac_geomPt
import Definitions.hex_ca.hex_44.Def_WeilConjectures_HigherDirectImage_SpLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Bijectivity of germ maps is stable under specialization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}}

section Germ

variable (F : SmallEtaleAbelianSheaf S) (W : S.Etale) {M : Type*}
  (σ : M → ToType (F.obj.obj (op W)))

variable {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

variable {F}

lemma bijective_germMap_iff_bijAt (hF : SpBijective F) {t : Spec (.of Ω) ⟶ S}
    (x : (Scheme.pointSmallEtale t).fiber.obj W) :
    Function.Bijective (germMap F W σ x) ↔ BijAt F W σ (x.left (default : Spec (.of Ω))) := by
  obtain ⟨e, he⟩ := exists_fac_geomPt (T := W.left) x.left rfl
  have het : e ≫ (geomPt W.left (x.left (default : Spec (.of Ω))) ≫ W.hom) = t := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W.hom) he).trans (Over.w x))
  let α := pointHomOfFac (geomPt W.left (x.left (default : Spec (.of Ω))) ≫ W.hom) e het
  have hx : α.hom.app W (ptW W (geomPt W.left (x.left (default : Spec (.of Ω))))) = x := by
    apply Over.OverMorphism.ext
    rw [pointHomOfFac_app]
    exact he
  rw [BijAt, bijective_germMap_iff W σ hF α, hx]

lemma bijAt_iff_of_specializes (hF : SpBijective F) {w w' : W.left} (h : w' ⤳ w) :
    BijAt F W σ w ↔ BijAt F W σ w' := by
  have hv : w' ⤳ (ptW W (geomPt W.left w)).left
      (default : Spec (.of (SeparableClosure (W.left.residueField w)))) := by
    change w' ⤳ geomPt W.left w default
    rwa [geomPt_default]
  obtain ⟨Ω', _, _, t, α, hα⟩ :=
    exists_pointHom_lift (geomPt W.left w ≫ W.hom) W (ptW W (geomPt W.left w)) hv
  rw [BijAt, bijective_germMap_iff W σ hF α, bijective_germMap_iff_bijAt W σ hF, hα]

end Germ

end WeilConjectures.HigherDirectImage.Sp


