-- Prove2me | Definitions.hex_16.hex_82.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSource
-- name    : WeilConjectures_CurveTrace_PerfectComponentsComparisonSource
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:39:19.715151+00:00
-- url     : https://prove2.me/theorems/16824484-b573-5013-96d0-8b7054318cb5
-- title:
--   Base change of a finite cover of an open
-- statement:
--   For $j:U\to X$ open, $p:Y\to U$ finite and $\pi:X'\to X$: `openBase`, `openProjection`, `openInclusion`: $U'=U\times_XX'$ with its maps; `coverBase`, `coverProjection`, `finiteProjection`: $Y'=Y\times_UU'$ with its maps. For a frame cover over $\operatorname{Spec}k$, $k$ finite: `geometricFrameFiniteSupport`: $j'_!p'_*\mathbb Z/n$ on $X_{\bar k}$, and `geometricFrameFiniteSupportNative`: its derived global sections.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_82.hex_67.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of a finite cover of an open -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Comparison

section Geometry
variable {X U Y Xb : Scheme.{0}}
  (j : U ⟶ X) [IsOpenImmersion j] (p : Y ⟶ U) [IsFinite p] (π : Xb ⟶ X)

/-- The base change of the open. -/
abbrev openBase := pullback j π
/-- The projection of the base-changed open to the open. -/
abbrev openProjection : openBase j π ⟶ U := pullback.fst j π
/-- The inclusion of the base-changed open. -/
abbrev openInclusion : openBase j π ⟶ Xb := pullback.snd j π
/-- The base change of the finite cover. -/
abbrev coverBase := pullback p (openProjection j π)
/-- The projection of the base-changed cover to the cover. -/
abbrev coverProjection : coverBase j p π ⟶ Y := pullback.fst p (openProjection j π)
/-- The finite projection of the base-changed cover to the base-changed open. -/
abbrev finiteProjection : coverBase j p π ⟶ openBase j π := pullback.snd p (openProjection j π)

end Geometry

section Frame
variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) (U : X.Opens)
  {L : SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : FiniteFrameCover L M) (n : ℕ)

local instance frameFinite : IsFinite R.P.hom := R.finite_projection
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

/-- The compactly supported regular sheaf on the base change to the algebraic closure. -/
abbrev geometricFrameFiniteSupport : SmallEtaleAbelianSheaf (geom c) :=
  (shriek (openInclusion U.ι (pullback.fst c (toBase k)))).obj
    ((smallEtalePushforward (finiteProjection U.ι R.P.hom (pullback.fst c (toBase k)))).obj
      (const (coverBase U.ι R.P.hom (pullback.fst c (toBase k))) (TorsionColim.zmodAb.{0} n)))

/-- Derived global sections of the geometric compactly supported regular sheaf. -/
abbrev geometricFrameFiniteSupportNative :=
  CompactSupportModel.derivedGlobalSections.obj (DerivedCategory.Plus.Q.obj
    (DerivedResolution.singlePlus (geometricFrameFiniteSupport c U R n)))

variable [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  [NeZero n] (hn : (n : k) ≠ 0)

end Frame
end WeilConjectures.CurveTrace.ParallelComponents.Comparison


