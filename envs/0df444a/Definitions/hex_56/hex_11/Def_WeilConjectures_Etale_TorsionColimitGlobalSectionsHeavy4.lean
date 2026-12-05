-- Prove2me | Definitions.hex_56.hex_11.Def_WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy4
-- name    : WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:06.800449+00:00
-- url     : https://prove2.me/theorems/5611235e-50e8-5f53-a078-ea0ca38646c9
-- title:
--   Global sections of torsion sheaves over a noetherian henselian pair
-- statement:
--   Let $(A,I)$ be a henselian pair with $A$ noetherian, and assume every constructible torsion sheaf on $\operatorname{Spec}A$ embeds into finite pushforwards. For every torsion sheaf $F$, the unit map $F(\operatorname{Spec}A)\to(i^{*}F)(\operatorname{Spec}A/I)$ on global sections, $i:\operatorname{Spec}A/I\to\operatorname{Spec}A$ is bijective (`bijective_unit_top_of_henselian_of_finitePushforwardEmbedding`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_16.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy2
import Definitions.hex_53.hex_91.Def_WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of torsion sheaves over a noetherian henselian pair -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

open WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [CommRing A] (I : Ideal A)


theorem bijective_unit_top_of_henselian_of_finitePushforwardEmbedding [IsNoetherianRing A] [HenselianRing A I]
    (hEmb : FinitePushforwardEmbeddingHyp A) (F : SmallEtaleAbelianSheaf (Spec (CommRingCat.of A)))
    (hF : IsTorsionSheaf F) :
    Function.Bijective
      (((smallEtalePullbackPushforwardAdjunction (specMk I)).unit.app F).hom.app
        (op (topEtale _))) :=
  bijective_unitTop_of_isColimitOfEmbeddable I (isColimitOfEmbeddable_of_finitePushforwardEmbedding hEmb F hF)

end WeilConjectures.Etale.HenselPair


