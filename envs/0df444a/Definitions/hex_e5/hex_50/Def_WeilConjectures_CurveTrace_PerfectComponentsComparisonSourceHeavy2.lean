-- Prove2me | Definitions.hex_e5.hex_50.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSourceHeavy2
-- name    : WeilConjectures_CurveTrace_PerfectComponentsComparisonSourceHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:03:40.296383+00:00
-- url     : https://prove2.me/theorems/e5508e90-0268-54ba-b0e8-c011528df423
-- title:
--   The descended perfect complex and the geometric compactly supported sheaf
-- statement:
--   `descendedPerfectFiniteSupportIso`: the perfect complex of the frame cover, forgetting its $\mathbb Z/n[\operatorname{Aut}M]$-structure, is $R\Gamma(X_{\bar k},j'_!p'_*\mathbb Z/n)$ in the derived category. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_05.hex_85.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSourceHeavy1
import Definitions.hex_72.hex_e2.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameDerivedHeavy

attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The descended perfect complex and the geometric compactly supported sheaf -/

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

end Geometry

section Frame
variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) (U : X.Opens)
  {L : SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : FiniteFrameCover L M) (n : ℕ)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

variable [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  [NeZero n] (hn : (n : k) ≠ 0)

/-- The perfect model identified with derived global sections of the geometric sheaf. -/
def descendedPerfectFiniteSupportIso :
    DerivedCategory.Q.obj
      (((forget₂ (ModuleCat.{1} (FrameFibreModule.algebra R n)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (FrameShriek.descendedPerfectComplex c U R n hn)) ≅
      DerivedCategory.Plus.ι.obj (geometricFrameFiniteSupportNative c U R n) :=
  (FrameShriek.descendedPerfectDerivedIso c U R n hn).symm ≪≫
    DerivedCategory.Plus.ι.mapIso (descendedFrameFiniteSupportNativeIso c U R n)
end Frame
end WeilConjectures.CurveTrace.ParallelComponents.Comparison


