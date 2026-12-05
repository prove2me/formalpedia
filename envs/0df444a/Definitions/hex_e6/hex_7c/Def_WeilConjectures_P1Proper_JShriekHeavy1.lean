-- Prove2me | Definitions.hex_e6.hex_7c.Def_WeilConjectures_P1Proper_JShriekHeavy1
-- name    : WeilConjectures_P1Proper_JShriekHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:30.025194+00:00
-- url     : https://prove2.me/theorems/e67cc54f-8bc7-519d-9364-26e7db9e3f38
-- title:
--   Higher direct images of a finite pushforward
-- statement:
--   Let $i:D\to\bar X$ be finite with $f\circ i$ finite étale. For $G$ finite locally constant on $D$, $R^qf_*(i_*G)$ is finite locally constant for every $q$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP), p. 83. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d8.hex_dc.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy2
import Definitions.hex_33.hex_a1.Def_WeilConjectures_P1Proper_N18FiniteHeavy
import Definitions.hex_91.hex_12.Def_WeilConjectures_P1Proper_JShriek

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images of a finite pushforward -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open scoped ZeroObject

namespace WeilConjectures.P1Proper.JShriek

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section AbelianLemma

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {A B C D E : 𝒜} (a : A ⟶ B) (b : B ⟶ C)
  (c : C ⟶ D) (d : D ⟶ E) (hab : a ≫ b = 0) (hbc : b ≫ c = 0) (hcd : c ≫ d = 0)

end AbelianLemma

section N24

variable {Xb V D : Scheme.{u}} (f : Xb ⟶ V) (i : D ⟶ Xb)

variable [IsFinite i] [IsFinite (i ≫ f)] [AlgebraicGeometry.Etale (i ≫ f)]

theorem isFiniteLocallyConstant_higherDirectImage_pushforward {G : SmallEtaleAbelianSheaf D}
    (hG : IsFiniteLocallyConstant G) :
    ∀ q, IsFiniteLocallyConstant ((higherDirectImage f q).obj ((smallEtalePushforward i).obj G))
  | 0 => (isFiniteLocallyConstant_iso ((higherDirectImageZeroIso f).app _ ≪≫
      (smallEtalePushforwardComp i f).app G)).mpr
        (isFiniteLocallyConstant_pushforward_finiteEtale (i ≫ f) hG)
  | n + 1 => isFiniteLocallyConstant_of_isZero
      (N18.isZero_higherDirectImage_pushforward_finite i f G n)

end N24

section N24Main

variable {Xb V D : Scheme.{u}} (f : Xb ⟶ V) (i : D ⟶ Xb) [IsClosedImmersion i]
  [IsFinite (i ≫ f)] [AlgebraicGeometry.Etale (i ≫ f)]

end N24Main

end WeilConjectures.P1Proper.JShriek


