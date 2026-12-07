-- Prove2me | Definitions.hex_3b.hex_ac.Def_WeilConjectures_TraceFormula_GlueCtfClosedHeavy
-- name    : WeilConjectures_TraceFormula_GlueCtfClosedHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:22:52.806155+00:00
-- url     : https://prove2.me/theorems/3bac4172-a3aa-5c96-bf62-09aac9f92927
-- title:
--   Extension by zero along the identity
-- statement:
--   `shriekIdIso X`: $(\mathrm{id}_X)_!$ is the identity functor.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2e.hex_62.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduceHeavy1
import Definitions.hex_3f.hex_fc.Def_WeilConjectures_TraceFormula_GlueCtfClosed

attribute [local instance] WeilConjectures.TraceFormula.Glue.pointFibreAdditiveCtfClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along the identity -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale ZeroObject
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) [NeZero n]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section Exact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

end Exact

/-- Extension by zero along the identity is the identity functor. -/
def shriekIdIso (X : Scheme.{0}) : shriek (𝟙 X) ≅ 𝟭 (SmallEtaleAbelianSheaf X) :=
  (ModEll.PNHc.pushforwardIsoShriek (Iso.refl X)).symm ≪≫ smallEtalePushforwardId X

end WeilConjectures.TraceFormula.Glue


