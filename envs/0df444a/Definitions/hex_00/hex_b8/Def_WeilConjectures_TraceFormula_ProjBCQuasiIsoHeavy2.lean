-- Prove2me | Definitions.hex_00.hex_b8.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy2
-- name    : WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:46.189402+00:00
-- url     : https://prove2.me/theorems/00b8f432-9b45-5677-acfc-b68aaca451be
-- title:
--   Base change of resolutions is a quasi-isomorphism
-- statement:
--   If the base change maps $g^*R^qf_*F\to R^qf'_*g'^*F$ are isomorphisms for all $q$, `betaBC` is a quasi-isomorphism (`quasiIso_betaBC`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_69.hex_2e.Thm_WeilConjectures_TraceFormula_Proj_higherDirectImageBaseChange_zero
import Theorems.hex_04.hex_60.Thm_WeilConjectures_TraceFormula_Proj_homologyMap_betaBC
import Theorems.hex_3a.hex_3b.Thm_WeilConjectures_TraceFormula_Proj_homologyMap_betaBC_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of resolutions is a quasi-isomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Pi0

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (G : C ⥤ D)
  [G.Additive] [G.PreservesHomology]

end Pi0

section Zero

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

include hψ in

theorem quasiIso_betaBC (hbc : ∀ q, IsIso (higherDirectImageBaseChange h q F)) :
    QuasiIso (betaBC h R R' ψ) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  cases i with
  | zero =>
    have : IsIso ((bcMap h).app F) := by
      have e := WeilConjectures.TraceFormula.Proj.higherDirectImageBaseChange_zero h (F := F)
      rw [← IsIso.inv_comp_eq] at e
      rw [← e]
      have := hbc 0
      infer_instance
    have e := WeilConjectures.TraceFormula.Proj.homologyMap_betaBC_zero h R R' ψ hψ
    rw [← Category.assoc] at e
    have : IsIso (((smallEtalePullback g).map (eZero f R) ≫
        (homologyMapExactIso (smallEtalePullback g)
          (((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex) 0).inv) ≫
        HomologicalComplex.homologyMap (betaBC h R R' ψ) 0) := by
      rw [e]
      infer_instance
    have : IsIso (eZero f R) := by
      dsimp only [eZero]
      infer_instance
    exact IsIso.of_isIso_comp_left ((smallEtalePullback g).map (eZero f R) ≫
        (homologyMapExactIso (smallEtalePullback g)
          (((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex) 0).inv) _
  | succ n =>
    have e := WeilConjectures.TraceFormula.Proj.homologyMap_betaBC h R R' ψ hψ n
    rw [← Category.assoc] at e
    have := hbc (n + 1)
    have : IsIso (((smallEtalePullback g).map (higherDirectImageIsoHomology f R n).hom ≫
        (homologyMapExactIso (smallEtalePullback g)
          (((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex) (n + 1)).inv) ≫
        HomologicalComplex.homologyMap (betaBC h R R' ψ) (n + 1)) := by
      rw [e]
      infer_instance
    exact IsIso.of_isIso_comp_left ((smallEtalePullback g).map
        (higherDirectImageIsoHomology f R n).hom ≫
        (homologyMapExactIso (smallEtalePullback g)
          (((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex) (n + 1)).inv) _

end Zero

section Int

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

end Int

end WeilConjectures.TraceFormula.Proj


