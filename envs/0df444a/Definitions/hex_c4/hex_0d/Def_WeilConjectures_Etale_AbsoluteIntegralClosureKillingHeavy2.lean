-- Prove2me | Definitions.hex_c4.hex_0d.Def_WeilConjectures_Etale_AbsoluteIntegralClosureKillingHeavy2
-- name    : WeilConjectures_Etale_AbsoluteIntegralClosureKillingHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:08:52.892777+00:00
-- url     : https://prove2.me/theorems/c40db12f-6e10-5b0c-9daf-1efe1f2b536b
-- title:
--   The restricted killing property from the integral-limit killing property
-- statement:
--   Assume `IntegralLimitKill`. For every noetherian ring $A$ and ideal $I$, the restricted killing property holds for $\operatorname{Spec}A/I\to\operatorname{Spec}A$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_cb.hex_ce.Thm_WeilConjectures_Etale_B7_coverKills_of_integralLimitKill
import Theorems.hex_ef.hex_27.Thm_WeilConjectures_Etale_B7_killsRestrictedTorsionClasses_of_cover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The restricted killing property from the integral-limit killing property -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

theorem killsRestrictedTorsionClasses_of_integralLimitKill (hL : IntegralLimitKill.{u}) {A : Type u} [CommRing A]
    [IsNoetherianRing A] (I : Ideal A) : GabberAffine.KillsRestrictedTorsionClasses (HenselPair.specMk I) :=
  killsRestrictedTorsionClasses_of_cover I fun n B _ _ _ _ M _ ↦
    WeilConjectures.Etale.B7.coverKills_of_integralLimitKill hL B (I.map (algebraMap A B)) n M

end WeilConjectures.Etale.B7


