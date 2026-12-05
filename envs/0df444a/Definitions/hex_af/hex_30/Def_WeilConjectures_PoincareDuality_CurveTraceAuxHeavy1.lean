-- Prove2me | Definitions.hex_af.hex_30.Def_WeilConjectures_PoincareDuality_CurveTraceAuxHeavy1
-- name    : WeilConjectures_PoincareDuality_CurveTraceAuxHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:21:03.085377+00:00
-- url     : https://prove2.me/theorems/af30bba7-4adb-54a7-83c3-fac8b7d5fd91
-- title:
--   Cohomology commutes with the colimit of coefficients
-- statement:
--   On a quasi-compact quasi-separated $X$, $H^q$ preserves the colimit of the constant sheaves $\Lambda_\nu$ (`preserves_H`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology commutes with the colimit of coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.CurveTr

open WeilConjectures.Etale WeilConjectures.TraceFormula.Assembly WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable (X : Scheme.{0})

lemma preserves_H [CompactSpace X] [QuasiSeparatedSpace X] (q : ℕ) :
    PreservesColimit (Dsh ℓ X) (Hq X q) := by
  have hb := CohColim.bijective_colimit_post_top (X := X) q (Dsh ℓ X)
  have : IsIso (colimit.post (Dsh ℓ X)
      (extFunctorObj.{1} (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) q)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  have : PreservesColimit (Dsh ℓ X)
      (extFunctorObj.{1} (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) q) :=
    preservesColimit_of_isIso_post _ _
  exact preservesColimit_of_natIso _ (extH X q)

section Curve

variable {K : Type} [Field K] [IsAlgClosed K] {Cb : Scheme.{0}} [IsIntegral Cb]
  (c : Cb ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  {ℓ} (hℓ : (ℓ : K) ≠ 0)
  {ζ : ℕ → K} (hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1))) (hζℓ : ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν)

end Curve

end WeilConjectures.PoincareDuality.CurveTr


