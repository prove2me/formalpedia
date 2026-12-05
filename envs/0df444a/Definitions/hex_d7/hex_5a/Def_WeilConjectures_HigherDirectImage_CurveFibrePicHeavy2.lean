-- Prove2me | Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2
-- name    : WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:09:07.920362+00:00
-- url     : https://prove2.me/theorems/d75a5304-b0ef-5593-95f8-c46b428cd020
-- title:
--   $H^2(X,\mu_n)\cong\mathbb Z/n$
-- statement:
--   `H2muEquivZMod`: for a curve over an algebraically closed field and $n$ invertible, $H^2(X,\mu_n)\cong\operatorname{Pic}(X)/n\cong\mathbb Z/n$ (degree).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5e.hex_e5.Def_WeilConjectures_Etale_CurveCohomologyHeavy3
import Definitions.hex_75.hex_8e.Def_WeilConjectures_HigherDirectImage_CurveFibrePic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^2(X,\mu_n)\cong\mathbb Z/n$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale AlgebraicCurve

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

section Curve

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

/-- `H²(X, μ_n) ≃ ℤ/n` for a curve over an algebraically closed field. -/
def H2muEquivZMod (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) : (mu X n).H 2 ≃+ ZMod n :=
  letI := ffAlg c
  haveI := hasPrincipalDivisors_ff c
  (picQuotEquivH2mu c n hn).symm.trans (Curve.picQuotEquiv n
    (pic0_divisible_of_natCast_ne_zero c n (NeZero.ne n) hn) (exists_place_deg_one c).choose
    (exists_place_deg_one c).choose_spec)

end Curve

variable {A : Type} [CommRing A] (D : ElemFibData A)
  [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]

end WeilConjectures.HigherDirectImage.Curve


