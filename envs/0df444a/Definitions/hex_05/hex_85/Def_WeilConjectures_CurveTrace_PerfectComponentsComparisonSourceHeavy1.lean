-- Prove2me | Definitions.hex_05.hex_85.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSourceHeavy1
-- name    : WeilConjectures_CurveTrace_PerfectComponentsComparisonSourceHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:39:59.452533+00:00
-- url     : https://prove2.me/theorems/0585b991-7ed7-5ee7-88ce-44254b48b85e
-- title:
--   Base change of $j_!p_*$ and the descended coefficient sheaf
-- statement:
--   `geometricFiniteSupportFunctorIso`: $\pi^{*}j_!p_*\cong j'_!p'_*\pi'^{*}$; `descendedFrameFiniteSupportIso`, `descendedFrameFiniteSupportNativeIso`: the descended coefficient sheaf of a frame cover is $j'_!p'_*\mathbb Z/n$ on $X_{\bar k}$, also on derived global sections. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.5 (tag 03S6): extension by zero commutes with base change, p. 115. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959): finite pushforward commutes with arbitrary base change, p. 84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_16.hex_82.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSource

attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of $j_!p_*$ and the descended coefficient sheaf -/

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

/-- Base change of `j_! p_*` along a morphism. -/
def geometricFiniteSupportFunctorIso :
    smallEtalePushforward p ⋙ shriek j ⋙ smallEtalePullback π ≅
      smallEtalePullback (coverProjection j p π) ⋙
        smallEtalePushforward (finiteProjection j p π) ⋙ shriek (openInclusion j π) :=
  Functor.isoWhiskerLeft (smallEtalePushforward p) (shriekBaseChangeIso j π) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (bcIso (IsPullback.of_hasPullback p (openProjection j π)))
        (shriek (openInclusion j π)) ≪≫ Functor.associator _ _ _

end Geometry

section Frame
variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) (U : X.Opens)
  {L : SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : FiniteFrameCover L M) (n : ℕ)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

/-- The descended coefficient sheaf as the geometric compactly supported regular sheaf. -/
def descendedFrameFiniteSupportIso :
    descendedCoefficient c (FrameShriek.coefficients U R n) ≅ geometricFrameFiniteSupport c U R n :=
  (smallEtalePullback (pullback.fst c (toBase k))).mapIso
      ((shriek U.ι).mapIso (GaloisPush.regularSheafIso R.P (TorsionColim.zmodAb.{0} n)).symm) ≪≫
    (geometricFiniteSupportFunctorIso U.ι R.P.hom (pullback.fst c (toBase k))).app
      (const R.P.left (TorsionColim.zmodAb.{0} n)) ≪≫
    (shriek (openInclusion U.ι (pullback.fst c (toBase k)))).mapIso
      ((smallEtalePushforward (finiteProjection U.ι R.P.hom (pullback.fst c (toBase k)))).mapIso
        (constIso (coverProjection U.ι R.P.hom (pullback.fst c (toBase k))) (TorsionColim.zmodAb.{0} n)))

/-- The same identification on derived global sections. -/
def descendedFrameFiniteSupportNativeIso :
    CompactSupportModel.derivedGlobalSections.obj (DerivedCategory.Plus.Q.obj
      (DerivedResolution.singlePlus (descendedCoefficient c (FrameShriek.coefficients U R n)))) ≅
        geometricFrameFiniteSupportNative c U R n :=
  CompactSupportModel.derivedGlobalSections.mapIso (DerivedCategory.Plus.Q.mapIso
    (ObjectProperty.isoMk _ ((CochainComplex.singleFunctor
      (SmallEtaleAbelianSheaf (geom c)) 0).mapIso (descendedFrameFiniteSupportIso c U R n))))

variable [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  [NeZero n] (hn : (n : k) ≠ 0)

end Frame
end WeilConjectures.CurveTrace.ParallelComponents.Comparison


