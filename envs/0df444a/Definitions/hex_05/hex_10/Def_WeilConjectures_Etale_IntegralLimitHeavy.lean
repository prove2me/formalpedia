-- Prove2me | Definitions.hex_05.hex_10.Def_WeilConjectures_Etale_IntegralLimitHeavy
-- name    : WeilConjectures_Etale_IntegralLimitHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:17:15.211613+00:00
-- url     : https://prove2.me/theorems/05104838-952c-542c-957a-1befd6185bb5
-- title:
--   Gabber's affine theorem for noetherian henselian pairs
-- statement:
--   Let $(A,I)$ be a henselian pair with $A$ noetherian. For every torsion abelian sheaf $F$ on $(\operatorname{Spec}A)_{ét}$ and every $q$, the restriction map $H^q(\operatorname{Spec}A,F)\to H^q(\operatorname{Spec}A/I,F|)$ is bijective (`gabber_complete`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_53.hex_83.Thm_WeilConjectures_Etale_B7_integralLimitKill
import Definitions.hex_f1.hex_d7.Def_WeilConjectures_Etale_AbsoluteIntegralClosureKillingHeavy3
import Definitions.hex_70.hex_56.Def_WeilConjectures_Etale_IntegralLimit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Gabber's affine theorem for noetherian henselian pairs -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open IntLim

theorem gabber_complete {A : Type u} [CommRing A] (I : Ideal A) [IsNoetherianRing A]
    [HenselianRing A I] (q : ℕ) (F : SmallEtaleAbelianSheaf (Spec (CommRingCat.of A)))
    (hF : HenselPair.IsTorsionSheaf F) :
    Function.Bijective (GabberAffine.res (HenselPair.specMk I) F q) :=
  gabber_of_integralLimitKill WeilConjectures.Etale.B7.integralLimitKill I q F hF

end WeilConjectures.Etale.B7


