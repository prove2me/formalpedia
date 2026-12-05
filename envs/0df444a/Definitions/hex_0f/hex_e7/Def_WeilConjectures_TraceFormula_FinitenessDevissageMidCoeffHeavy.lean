-- Prove2me | Definitions.hex_0f.hex_e7.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeffHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageMidCoeffHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:09:50.505813+00:00
-- url     : https://prove2.me/theorems/0fe7a89a-6eb1-5a8a-9eb1-06a60a0b4eab
-- title:
--   The coefficient functor is exact
-- statement:
--   `midFunctor` sends short exact sequences of groups to short exact sequences of sheaves (`shortExact_midFunctor`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_d4.hex_ff.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The coefficient functor is exact -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open scoped ZeroObject

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek

set_option backward.isDefEq.respectTransparency.types false

section Coeff

variable (hNF : NormalizationFiniteHyp) (hRS : RadicialSmoothHyp)
  (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  [IsFinite (i0 ≫ P1.π A)] [AlgebraicGeometry.Etale (i0 ≫ P1.π A)] {U' : Scheme.{0}}
  (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [AlgebraicGeometry.Etale p]
  [AlgebraicGeometry.IsIntegral U'] (n : ℕ) (hn : IsUnit (n : A))

lemma shortExact_midFunctor {S : ShortComplex Ab.{1}} (hS : S.ShortExact) :
    (S.map (midFunctor i0 p)).ShortExact := by
  have := shriek_preservesHomology (jCompl i0) i0 (openCompl_cover i0)
  have := shriek_preservesFiniteLimits (jCompl i0) i0 (openCompl_cover i0)
  exact ((hS.map_of_exact (constantSheaf (smallEtaleSiteTopology U') Ab.{1})).map_of_exact
    (smallEtalePushforward p)).map_of_exact (shriek (jCompl i0))

end Coeff

end WeilConjectures.TraceFormula.Finiteness


