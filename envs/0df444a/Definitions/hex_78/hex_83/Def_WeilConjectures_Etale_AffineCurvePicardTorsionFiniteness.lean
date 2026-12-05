-- Prove2me | Definitions.hex_78.hex_83.Def_WeilConjectures_Etale_AffineCurvePicardTorsionFiniteness
-- name    : WeilConjectures_Etale_AffineCurvePicardTorsionFiniteness
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:26:15.017539+00:00
-- url     : https://prove2.me/theorems/7883ce32-e84f-50be-b521-30712b5a8156
-- title:
--   Restriction of Picard groups to an open of a proper curve, and its boundary points
-- statement:
--   Let $k$ be algebraically closed, $Y$ an integral scheme, proper and smooth of relative dimension $1$ over $k$ (via $c:Y\to\operatorname{Spec}k$), and $j:U\to Y$ a morphism.
--
--   - `affineCurvePicRestriction`: the restriction $H^1(Y_{\mathrm{et}},\mathbb G_m)\to H^1(U_{\mathrm{et}},\mathbb G_m)$ along $j$, i.e. $\operatorname{Pic}(Y)\to\operatorname{Pic}(U)$.
--   - `affineCurveBoundaryPoints`: the $k$-points of $Y$ not in the image of $j$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.3 (tag 03RR) and its proof (Pic(X) is Pic of the compactification modulo the classes of the points at infinity), p. 112–113. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_37.hex_b8.Def_WeilConjectures_Etale_CurveCohomology
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction of Picard groups to an open of a proper curve, and its boundary points -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

variable {k : Type} [hField : Field k] [hClosed : IsAlgClosed k]
  {Y U : Scheme.{0}} [hIntegralY : IsIntegral Y]
  (c : Y ⟶ Spec (CommRingCat.of k)) [hSmooth : SmoothOfRelativeDimension 1 c]
  [hProper : IsProper c] (j : U ⟶ Y)

/-- The restriction map from `H¹(Y, 𝔾ₘ)` to `H¹(U, 𝔾ₘ)` along `j`. -/
abbrev affineCurvePicRestriction : (Gm Y).H 1 →+ (Gm U).H 1 :=
  pullbackCoeff j (betaGm j) 1

/-- The `k`-points of `Y` outside the image of `j`. -/
def affineCurveBoundaryPoints : Set ((etalePt (kPts c)).obj (termObj Y)) :=
  {x | x.1 (default : Spec (CommRingCat.of k)) ∉ Set.range j}

end WeilConjectures.Etale


