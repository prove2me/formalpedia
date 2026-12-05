-- Prove2me | Definitions.hex_b5.hex_72.Def_AlgebraicGeometry_Scheme_MorphismLimitSituation_MorphismLimitSituation
-- name    : AlgebraicGeometry_Scheme_MorphismLimitSituation_MorphismLimitSituation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:21.549498+00:00
-- url     : https://prove2.me/theorems/b5723517-6b02-55fd-8edc-310824f52252
-- title:
--   Morphisms of finite presentation over a limit of schemes
-- statement:
--   A `MorphismLimitSituation S c` packages the setting in which properties of a morphism are descended along a limit of schemes:
--
--   - a directed (nonempty) index set $I$, an inverse system $(S_i)$ of schemes with affine transition maps and a limit cone $c$ with vertex $S=\lim_iS_i$;
--   - a stage $0\in I$ and a morphism $f_0:X_0\to Y_0$ of schemes over $S_0$;
--   - $S_0$, $X_0$, $Y_0$ quasi-compact and quasi-separated, and $f_0$ locally of finite presentation.
--
--   `stageMorphism Q i h` is the base change $f_i:X_i\to Y_i$ of $f_0$ to $S_i$ for $i\ge 0$, and `limitMorphism Q` the base change $f:X\to Y$ to $S$.
-- source:
--   Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Situation 8.1 (tag 081D), p. 19. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Morphisms of finite presentation over a limit of schemes -/

set_option autoImplicit false

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

/-- A limit of schemes with affine transition maps together with a morphism of finite presentation between quasi-compact quasi-separated schemes over one stage. -/
structure MorphismLimitSituation
    {I : Type v} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (S : Iᵒᵖ ⥤ Scheme.{u}) (c : Cone S) where
  isLimit : IsLimit c
  affineTransition : ∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (S.map a)
  stage : I
  source : Over (S.obj (Opposite.op stage))
  target : Over (S.obj (Opposite.op stage))
  arrow : source ⟶ target
  baseCompact : CompactSpace (S.obj (Opposite.op stage))
  baseQuasiSeparated : QuasiSeparatedSpace (S.obj (Opposite.op stage))
  sourceCompact : CompactSpace source.left
  sourceQuasiSeparated : QuasiSeparatedSpace source.left
  targetCompact : CompactSpace target.left
  targetQuasiSeparated : QuasiSeparatedSpace target.left
  locallyFinitePresentation : LocallyOfFinitePresentation arrow.left

variable {I : Type v} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {S : Iᵒᵖ ⥤ Scheme.{u}} {c : Cone S}

/-- The base change of the given morphism to the stage `i`. -/
abbrev MorphismLimitSituation.stageMorphism
    (Q : MorphismLimitSituation S c) (i : I) (h : Q.stage ≤ i) :=
  ((Over.pullback (S.map (homOfLE h).op)).map Q.arrow).left

/-- The base change of the given morphism to the limit. -/
abbrev MorphismLimitSituation.limitMorphism
    (Q : MorphismLimitSituation S c) :=
  ((Over.pullback (c.π.app (Opposite.op Q.stage))).map Q.arrow).left

end AlgebraicGeometry.Scheme


