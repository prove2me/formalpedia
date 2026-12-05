-- Prove2me | Definitions.hex_33.hex_83.Def_WeilConjectures_PoincareDuality_TraceFKOpenHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKOpenHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:38:28.119869+00:00
-- url     : https://prove2.me/theorems/33835587-f3c1-5c95-831b-8673bcba5157
-- title:
--   The trace with divisible coefficients on an open
-- statement:
--   `openTraceQ`: the trace $H^{2d}_c(U,\mathbb Q_\ell/\mathbb Z_\ell)\to\mathbb Q_\ell/\mathbb Z_\ell$ obtained as the colimit over $\nu$ (`openTraceColimit`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_82.hex_39.Def_WeilConjectures_PoincareDuality_TraceFKOpen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace with divisible coefficients on an open -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale



set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.PoincareDuality.TraceFK

/-- `H^{2d}_c(U, ℚ_ℓ/ℤ_ℓ)` is the colimit of `H^{2d}_c(U, Λ_ν)`. -/
def openTraceColimit (ℓ : ℕ) [Fact ℓ.Prime] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] [CompactSpace P] [QuasiSeparatedSpace P] (d : ℕ) :
    IsColimit ((compactH j (2 * d)).mapCocone ( (Const U).mapCocone (CurveTr.coconeQ ℓ))) := by
  let D := CurveTr.Dsh ℓ U ⋙ shriek j
  let H := Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) (2 * d)
  have hb := CohColim.bijective_colimit_post_top (X := P) (2 * d) D
  have : IsIso (colimit.post D
      (extFunctorObj.{1} (freeSheaf (Scheme.smallEtaleTopology P) (topEtale P)) (2 * d))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  have : PreservesColimit D
      (extFunctorObj.{1} (freeSheaf (Scheme.smallEtaleTopology P) (topEtale P)) (2 * d)) :=
    preservesColimit_of_isIso_post _ _
  have : PreservesColimit D H := preservesColimit_of_natIso _ (CurveTr.extH P (2 * d))
  exact isColimitOfPreserves H (isColimitOfPreserves (shriek j) (CurveTr.isColimitQSh ℓ U))

/-- The trace `H^{2d}_c(U, ℚ_ℓ/ℤ_ℓ) ⟶ ℚ_ℓ/ℤ_ℓ`. -/
def openTraceQ (ℓ : ℕ) [Fact ℓ.Prime] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] [CompactSpace P] [QuasiSeparatedSpace P]
    (d : ℕ) (T : GeneratorTraces ℓ j d) :
    (compactH j (2 * d)).obj (qSh ℓ U) ⟶ qAb ℓ :=
  (openTraceColimit ℓ j d).desc ((Cocone.precompose (openTraceLevels ℓ j d T)).obj (CurveTr.coconeQ ℓ))

end WeilConjectures.PoincareDuality.TraceFK


