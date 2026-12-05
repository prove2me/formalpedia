-- Prove2me | Definitions.hex_5e.hex_b8.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSemilinear
-- name    : WeilConjectures_CurveTrace_PerfectComponentsComparisonSemilinear
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:09.422708+00:00
-- url     : https://prove2.me/theorems/5eb8c79e-f5d5-534d-ac47-dfc9163dcebe
-- title:
--   Pushforward along a finite map and semilinear automorphisms
-- statement:
--   For $f:Y\to X$ finite and automorphisms $b$ of $Y$, $a$ of $X$ with $f\circ b=a\circ f$: the square is cartesian; `finiteSemilinearCoefficientMap`: for $v:b^{*}F\to H$, the map $a^{*}f_*F\to f_*H$ through the base change isomorphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959): finite pushforward commutes with arbitrary base change, p. 84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_f0.Def_WeilConjectures_CurveTrace_PerfectConstantSectionsFunctoriality
import Definitions.hex_75.hex_aa.Def_WeilConjectures_CurveTrace_PerfectNativeGlobalSectionsEvaluation
import Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward along a finite map and semilinear automorphisms -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Comparison

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]
  (a : Aut X) (b : Aut Y) (h : b.hom ≫ f = f ≫ a.hom)

include h in

theorem finiteSemilinearSquare : IsPullback b.hom f f a.hom :=
  IsPullback.of_horiz_isIso ⟨h⟩

variable (F H : SmallEtaleAbelianSheaf Y) (v : (smallEtalePullback b.hom).obj F ⟶ H)

include h in

/-- The map `a^* f_* F ⟶ f_* H` induced by a semilinear automorphism. -/
def finiteSemilinearCoefficientMap :
    (smallEtalePullback a.hom).obj ((smallEtalePushforward f).obj F) ⟶
      (smallEtalePushforward f).obj H :=
  (bcMap (finiteSemilinearSquare f a b h)).app F ≫ (smallEtalePushforward f).map v

variable (A : Ab.{1})

end WeilConjectures.CurveTrace.ParallelComponents.Comparison


