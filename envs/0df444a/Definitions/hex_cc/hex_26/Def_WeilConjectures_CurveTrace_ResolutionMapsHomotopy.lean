-- Prove2me | Definitions.hex_cc.hex_26.Def_WeilConjectures_CurveTrace_ResolutionMapsHomotopy
-- name    : WeilConjectures_CurveTrace_ResolutionMapsHomotopy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:28:51.714797+00:00
-- url     : https://prove2.me/theorems/cc26c37b-f4f2-43ed-bdc2-70e0eb0694c6
-- title:
--   Two maps into a K-injective complex that agree on a resolution are homotopic
-- statement:
--   Let $\mathcal C$ be an abelian category with derived category, $A$ an object, $K,L$ cochain complexes indexed by $\mathbb Z$ with $L$ K-injective, and $s:A[0]\to K$ a quasi-isomorphism. If $\varphi,\psi:K\to L$ satisfy $s\circ\varphi=s\circ\psi$ (diagrammatic order), then a homotopy $\varphi\simeq\psi$ is constructed.
--
--   Only the equality after $s$ is assumed, as an equality of maps of complexes.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 31.2 (tag 070I), p. 97. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Two maps into a K-injective complex that agree on a resolution are homotopic -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {A : C} {K L : CochainComplex C ℤ} [L.IsKInjective]
  (s : (CochainComplex.singleFunctor C 0).obj A ⟶ K) [QuasiIso s]
  (φ ψ : K ⟶ L) (h : s ≫ φ = s ≫ ψ)

/-- A homotopy between two maps to a K-injective complex that agree after precomposition with a quasi-isomorphism from `A[0]`. -/
def resolutionMaps_homotopy : Homotopy φ ψ := by
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  have hs : HomotopyCategory.quasiIso C (ComplexShape.up ℤ) (Q.map s) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff s).2
      ((HomologicalComplex.mem_quasiIso_iff s).2 inferInstance)
  haveI : IsIso (DerivedCategory.Qh.map (Q.map s)) :=
    Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) _ hs
  apply HomotopyCategory.homotopyOfEq
  apply (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj K) L).injective
  apply (cancel_epi (DerivedCategory.Qh.map (Q.map s))).1
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h]

end WeilConjectures.CurveTrace


