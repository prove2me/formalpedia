-- Prove2me | Definitions.hex_eb.hex_99.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeTruncation
-- name    : WeilConjectures_PoincareDuality_TraceFKTopEdgeTruncation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:47.741165+00:00
-- url     : https://prove2.me/theorems/eb99b8e0-9749-56b6-ad3d-066f0a5f7817
-- title:
--   A triangulated functor applied to a truncation: isomorphism in a degree where the lower part has no cohomology
-- statement:
--   Let $F:D^+(\mathcal A)\to D^+(\mathcal B)$ be a triangulated functor, $K\in D^+(\mathcal A)$, and $e,q\in\mathbb Z$. If $H^q$ and $H^{q+1}$ of $F(\tau_{\le e-1}K)$ vanish, then $F$ applied to the projection $K\to\tau_{\ge e}K$ induces an isomorphism on $H^q$ (from the long exact sequence of the truncation triangle).
-- source:
--   SGA 4, exposé XVII, 5.1.8 and 5.2.8.1, and exposé XVIII, 2.7, as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A triangulated functor applied to a truncation: isomorphism in a degree where the lower part has no cohomology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Abelian DerivedCategory

namespace WeilConjectures.PoincareDuality.TraceFK

private abbrev plusT (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A] :=
  DerivedCategory.Plus.TStructure.t (C := A)

set_option backward.isDefEq.respectTransparency.types false in

theorem isIso_topEdge_truncation
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]

    (F : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B)
    [F.CommShift ℤ] [F.IsTriangulated]
    (K : DerivedCategory.Plus A) (e q : ℤ)
    (h₀ : IsZero ((DerivedCategory.Plus.homologyFunctor B q).obj
      (F.obj (((plusT A).truncLE (e - 1)).obj K))))
    (h₁ : IsZero ((DerivedCategory.Plus.homologyFunctor B (q + 1)).obj
      (F.obj (((plusT A).truncLE (e - 1)).obj K)))) :
    IsIso ((DerivedCategory.Plus.homologyFunctor B q).map
      (F.map (((plusT A).truncGEπ e).app K))) := by
  let t := plusT A
  have he : e - 1 + 1 = e := by omega
  let T := (t.triangleLEGE (e - 1) e he).obj K
  let U := (F ⋙ DerivedCategory.Plus.ι).mapTriangle.obj T
  have hT : T ∈ distTriang _ := t.triangleLEGE_distinguished _ _ he K
  have hU : U ∈ distTriang _ := (F ⋙ DerivedCategory.Plus.ι).map_distinguished T hT
  let H := DerivedCategory.homologyFunctor B q
  have hz₀ : IsZero (H.obj U.obj₁) := h₀
  have hz₁ : IsZero ((DerivedCategory.homologyFunctor B (q + 1)).obj U.obj₁) := h₁
  have : Mono (H.map U.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff U hU q).2 (hz₀.eq_of_src _ _)
  have : Epi (H.map U.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff U hU q (q + 1) rfl).2
      (hz₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi (H.map U.mor₂)

end WeilConjectures.PoincareDuality.TraceFK


