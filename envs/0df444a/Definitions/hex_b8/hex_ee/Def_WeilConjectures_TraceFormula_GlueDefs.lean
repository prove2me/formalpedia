-- Prove2me | Definitions.hex_b8.hex_ee.Def_WeilConjectures_TraceFormula_GlueDefs
-- name    : WeilConjectures_TraceFormula_GlueDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:50:51.905253+00:00
-- url     : https://prove2.me/theorems/b8ee0d23-8806-562c-84bc-538c5ade73be
-- title:
--   Compactly supported pushforward with finite coefficients
-- statement:
--   Here `Sheaves Y n` is the category of étale sheaves of $\mathbb Z/n$-modules on $Y$. `RfShriekΛ j fbar` $=R\bar f_*\circ j_!$ on $D^+$ of $\mathbb Z/n$-sheaves, for an open immersion $j:U\to P$ and $\bar f:P\to V$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_eb.hex_44.Def_WeilConjectures_CurveTrace_ConstantBaseChange
import Definitions.hex_70.hex_cd.Def_WeilConjectures_CurveTrace_PerfectClosedPointLift
import Definitions.hex_7b.hex_49.Def_WeilConjectures_CurveTrace_PerfectConstantGlobalSections
import Definitions.hex_9a.hex_55.Def_WeilConjectures_CurveTrace_TraceCurveNativeDerivedComponents
import Definitions.hex_1b.hex_50.Def_WeilConjectures_CurveTrace_TraceFormalism
import Definitions.hex_1d.hex_b7.Def_WeilConjectures_CurveTrace_TracePointAux
import Definitions.hex_0b.hex_34.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullback
import Definitions.hex_2d.hex_b3.Def_WeilConjectures_CurveTrace_TwistRootFrameComponent
import Definitions.hex_87.hex_6d.Def_WeilConjectures_TraceFormula_AdditivityRestLoc
import Definitions.hex_a4.hex_53.Def_WeilConjectures_TraceFormula_GlueConst

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported pushforward with finite coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

/-- `R f̄_* ∘ j_!` on bounded-below derived categories of `ℤ/n`-sheaves. -/
def RfShriekΛ {U P V : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ V) :
    DerivedCategory.Plus (Sheaves U n) ⥤ DerivedCategory.Plus (Sheaves V n) :=
  nativeDerivedShriekPlus j n ⋙ (CoefficientFibre.coefficientPushforward n fbar).rightDerivedFunctorPlus

end WeilConjectures.TraceFormula.Glue


