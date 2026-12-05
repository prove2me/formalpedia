-- Prove2me | Definitions.hex_f1.hex_d7.Def_WeilConjectures_Etale_AbsoluteIntegralClosureKillingHeavy3
-- name    : WeilConjectures_Etale_AbsoluteIntegralClosureKillingHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:11:20.960167+00:00
-- url     : https://prove2.me/theorems/f1d74ea4-2f5e-5c40-af47-f4817734fe72
-- title:
--   Gabber's affine theorem from the integral-limit killing property
-- statement:
--   Assume `IntegralLimitKill`. For a henselian pair $(A,I)$ with $A$ noetherian, every torsion abelian sheaf $F$ on $(\operatorname{Spec}A)_{ét}$ and every $q$, the restriction $H^q(\operatorname{Spec}A,F)\to H^q(\operatorname{Spec}A/I,F|)$ is bijective (`gabber_of_integralLimitKill`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_0d.Def_WeilConjectures_Etale_AbsoluteIntegralClosureKillingHeavy2
import Definitions.hex_58.hex_44.Def_WeilConjectures_Etale_GabberAffineTheoremHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Gabber's affine theorem from the integral-limit killing property -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

theorem gabber_of_integralLimitKill (hL : IntegralLimitKill.{u}) {A : Type u} [CommRing A]
    (I : Ideal A) [IsNoetherianRing A] [HenselianRing A I] (q : ℕ)
    (F : SmallEtaleAbelianSheaf (Spec (CommRingCat.of A))) (hF : HenselPair.IsTorsionSheaf F) :
    Function.Bijective (GabberAffine.res (HenselPair.specMk I) F q) :=
  GabberAffine.gabber_of_killsRestrictedTorsionClasses I (killsRestrictedTorsionClasses_of_integralLimitKill hL I) q F hF

end WeilConjectures.Etale.B7


