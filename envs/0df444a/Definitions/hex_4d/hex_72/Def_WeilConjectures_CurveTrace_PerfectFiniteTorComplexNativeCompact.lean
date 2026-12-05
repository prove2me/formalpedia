-- Prove2me | Definitions.hex_4d.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeCompact
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeCompact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:22:32.031005+00:00
-- url     : https://prove2.me/theorems/4d721f04-38b5-5735-bfc3-58e128294451
-- title:
--   Derived extension by zero and compactly supported sections for $\mathbb Z/n$-modules
-- statement:
--   For an open immersion $j:U\to X$: `nativeDerivedShriekPlus`: $j_!$ on bounded-below derived categories of $\mathbb Z/n$-module sheaves, with `nativeDerivedShriekPlusFactors`; `nativeDerivedCompactSections`: $R\Gamma(X,j_!-)$.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_18.hex_04.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeShriek
import Definitions.hex_29.hex_2b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplex
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_ed.hex_c6.Def_WeilConjectures_CurveTrace_PerfectResolutionChartDerivedTorInput

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived extension by zero and compactly supported sections for $\mathbb Z/n$-modules -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
open Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (n : ℕ)
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- Extension by zero on bounded-below derived categories. -/
def nativeDerivedShriekPlus : DerivedCategory.Plus (Sheaves U n) ⥤ DerivedCategory.Plus (Sheaves X n) :=
  exactDerivedPlusFunctor (nativeShriek j n)

/-- Derived extension by zero is computed termwise. -/
def nativeDerivedShriekPlusFactors : nativeDerivedShriekPlus j n ⋙ DerivedCategory.Plus.ι ≅
    DerivedCategory.Plus.ι ⋙ (nativeShriek j n).mapDerivedCategory :=
  exactDerivedPlusFactors (nativeShriek j n)

/-- Derived compactly supported global sections of `ZMod n`-module sheaves. -/
def nativeDerivedCompactSections : DerivedCategory.Plus (Sheaves U n) ⥤
    DerivedCategory.Plus (ModuleCat.{1} (ZMod n)) :=
  nativeDerivedShriekPlus j n ⋙ nativeDerivedGlobalSections X n

variable [IsNoetherian U] [NeZero n]
  (K : DerivedCategory (Sheaves U n)) (bound a b : ℤ) [K.IsLE bound]
  (hab : a ≤ b)
  (hK : ∀ i, IsConstructibleTorsion ((forgetFunctor U n).obj
    ((DerivedCategory.homologyFunctor (Sheaves U n) i).obj K)))
  (hTor : ResolutionChart.DerivedStalkHasTorAmplitude K bound a b)

end WeilConjectures.CurveTrace.CoefficientComplex


