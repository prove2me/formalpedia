-- Prove2me | Definitions.hex_e8.hex_8b.Def_WeilConjectures_Etale_ProperBaseChangeP1Heavy2
-- name    : WeilConjectures_Etale_ProperBaseChangeP1Heavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:26.383048+00:00
-- url     : https://prove2.me/theorems/e88b39a6-0916-5f9f-89c0-580a9fd9f774
-- title:
--   Global sections of torsion sheaves on $\mathbb P^1$ over a henselian pair
-- statement:
--   Let $(A,I)$ be a henselian pair with $A$ noetherian, satisfying the idempotent lifting hypothesis and such that constructible torsion sheaves on $\mathbb P^1_A$ embed into finite pushforwards. For every torsion sheaf $F$ on $\mathbb P^1_A$, $\Gamma(\mathbb P^1_A,F)\to\Gamma(\mathbb P^1_{A/I},F|)$ is bijective (`bijective_unitTop_P1`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.3 (tag 0A3S): proper base change over a henselian local ring, p. 182. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_41.hex_47.Def_WeilConjectures_Etale_ProperBaseChangeP1GenericHeavy4
import Definitions.hex_b2.hex_68.Def_WeilConjectures_Etale_ProperBaseChangeP1Heavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of torsion sheaves on $\mathbb P^1$ over a henselian pair -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ProperBaseChangeP1

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [CommRing A] (I : Ideal A)

theorem bijective_unitTop_P1 [IsNoetherianRing A] [HenselianRing A I]
    (hIdem : IdempotentLiftingHyp A I) (hEmb : FinitePushforwardEmbeddingP1Hyp A)
    (F : SmallEtaleAbelianSheaf (P1 A)) (hF : IsTorsionSheaf F) :
    Function.Bijective
      (((smallEtalePullbackPushforwardAdjunction (P1.bcMap A (A ⧸ I))).unit.app F).hom.app
        (op (topEtale _))) :=
  bijective_unitTopX_of_finitePushforwardEmbedding _ (openNbhdTotal_P1 I HenselianRing.jac)
    (lcRestrictionBijective_P1 I hIdem) hEmb F hF

end WeilConjectures.Etale.ProperBaseChangeP1


