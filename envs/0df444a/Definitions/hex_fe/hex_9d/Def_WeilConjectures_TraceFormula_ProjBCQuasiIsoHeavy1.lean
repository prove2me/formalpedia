-- Prove2me | Definitions.hex_fe.hex_9d.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy1
-- name    : WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:01:04.229314+00:00
-- url     : https://prove2.me/theorems/fe9defbe-83e6-581d-aa36-261ecc4bd9fe
-- title:
--   Exact functors and cycles in degree zero
-- statement:
--   For an exact functor $G$ and a cochain complex $K$, $G$ sends the class of a cycle in degree 0 to the class of its image (`map_liftCycles_homologyπ₀`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_b6.hex_8e.Thm_WeilConjectures_TraceFormula_Proj_sc_map_liftCycles_homologypi
import Definitions.hex_b5.hex_9a.Def_WeilConjectures_TraceFormula_ProjBCQuasiIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exact functors and cycles in degree zero -/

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

lemma map_liftCycles_homologyπ₀ (K : CochainComplex C ℕ) {A : C} (k : A ⟶ K.X 0)
    (hk : k ≫ K.d 0 1 = 0) :
    G.map (K.liftCycles k 1 (by simp) hk ≫ K.homologyπ 0) ≫ (homologyMapExactIso G K 0).inv =
      ((G.mapHomologicalComplex _).obj K).liftCycles (G.map k) 1 (by simp)
        (by rw [Functor.mapHomologicalComplex_obj_d, ← G.map_comp, hk, G.map_zero]) ≫
        ((G.mapHomologicalComplex _).obj K).homologyπ 0 :=
  WeilConjectures.TraceFormula.Proj.sc_map_liftCycles_homologypi G (K.sc 0) k (by
    have e : (ComplexShape.up ℕ).next 0 = 1 := CochainComplex.next ℕ 0
    change k ≫ K.d 0 ((ComplexShape.up ℕ).next 0) = 0
    rw [e]
    exact hk)

end Pi0

section Zero

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

end Zero

section Int

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

end Int

end WeilConjectures.TraceFormula.Proj


