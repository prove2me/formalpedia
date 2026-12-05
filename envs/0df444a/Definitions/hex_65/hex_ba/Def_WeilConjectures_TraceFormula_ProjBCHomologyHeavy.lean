-- Prove2me | Definitions.hex_65.hex_ba.Def_WeilConjectures_TraceFormula_ProjBCHomologyHeavy
-- name    : WeilConjectures_TraceFormula_ProjBCHomologyHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:30.688081+00:00
-- url     : https://prove2.me/theorems/65bad49c-ff17-5add-b918-1ad48cc9e605
-- title:
--   Exact functors and cycles in positive degree
-- statement:
--   For an exact functor $G$ and a cochain complex $K$, $G$ sends the class of a cycle $k$ in degree $n+1$ to the class of $G(k)$, through $G(H^{n+1}K)\cong H^{n+1}(GK)$ (`map_liftCycles_homologyπ`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_b6.hex_8e.Thm_WeilConjectures_TraceFormula_Proj_sc_map_liftCycles_homologypi
import Definitions.hex_e4.hex_e0.Def_WeilConjectures_TraceFormula_ProjBCHomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exact functors and cycles in positive degree -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Pi

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (G : C ⥤ D)
  [G.Additive] [G.PreservesHomology]

lemma map_liftCycles_homologyπ (K : CochainComplex C ℕ) (n : ℕ) {A : C}
    (k : A ⟶ K.X (n + 1)) (hk : k ≫ K.d (n + 1) (n + 2) = 0) :
    G.map (K.liftCycles k (n + 2) (by simp) hk ≫ K.homologyπ (n + 1)) ≫
        (homologyMapExactIso G K (n + 1)).inv =
      ((G.mapHomologicalComplex _).obj K).liftCycles (G.map k) (n + 2) (by simp)
        (by rw [Functor.mapHomologicalComplex_obj_d, ← G.map_comp, hk, G.map_zero]) ≫
        ((G.mapHomologicalComplex _).obj K).homologyπ (n + 1) :=
  WeilConjectures.TraceFormula.Proj.sc_map_liftCycles_homologypi G (K.sc (n + 1)) k (by
    have e : (ComplexShape.up ℕ).next (n + 1) = n + 2 := CochainComplex.next ℕ (n + 1)
    change k ≫ K.d (n + 1) ((ComplexShape.up ℕ).next (n + 1)) = 0
    rw [e]
    exact hk)

end Pi

section Square

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)

variable (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

end Square

end WeilConjectures.TraceFormula.Proj


