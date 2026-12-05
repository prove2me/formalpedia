-- Prove2me | Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst
-- name    : WeilConjectures_Etale_OpenCounitConst
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:30:28.153155+00:00
-- url     : https://prove2.me/theorems/5b383fbc-6837-500d-9a84-05ded022032d
-- title:
--   The counit $\iota_!A_W\to A_X$ for an open immersion, on constant sheaves and on levels
-- statement:
--   For an open immersion $\iota:W\to X$, `openCounitConst ι` is the natural map $\iota_!(A_W)\to A_X$ in the abelian group $A$: $\iota_!$ of $A_W\cong\iota^*A_X$ followed by the counit of $\iota_!\dashv\iota^*$. `openCounitLevels ℓ ι` is the same map on the levels $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, read on $R^0(\iota,1_X)_!\cong\iota_!$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.70.4 (tag 0F70), p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ec.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopTransport
import Definitions.hex_26.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStep
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The counit $\iota_!A_W\to A_X$ for an open immersion, on constant sheaves and on levels -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- The natural map `ι_!(A_W) ⟶ A_X` for an open immersion `ι`: `ι_!` of `A_W ≅ ι^* A_X` followed by the counit of `ι_! ⊣ ι^*`. -/
def openCounitConst {W X : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] : Const W ⋙ shriek ι ⟶ Const X :=
  Functor.whiskerRight (smallEtalePullbackConstantIso ι).inv (shriek ι) ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (Const X)
      (Functor.whiskerRight (restrIsoPullback ι).inv (shriek ι) ≫ (shriekAdj ι).counit) ≫
    (Functor.rightUnitor _).hom

/-- The map `R⁰(ι, 𝟙)_! Λ_ν ⟶ Λ_ν` on the levels `ℤ/ℓ^(ν+1)`, through `R⁰(ι, 𝟙)_! ≅ ι_!` and `openCounitConst`. -/
def openCounitLevels (ℓ : ℕ) [Fact ℓ.Prime] {W X : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] :
    CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) 0 ⟶ CurveTr.Dsh ℓ X :=
  Functor.whiskerLeft (CurveTr.Dsh ℓ W)
      (Functor.whiskerLeft (shriek ι) ((higherDirectImageZeroIso (𝟙 X)).hom ≫ (smallEtalePushforwardId X).hom) ≫
        (Functor.rightUnitor _).hom) ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (openCounitConst ι)

end WeilConjectures.Etale


