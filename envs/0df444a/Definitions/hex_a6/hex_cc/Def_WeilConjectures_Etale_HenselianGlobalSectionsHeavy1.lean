-- Prove2me | Definitions.hex_a6.hex_cc.Def_WeilConjectures_Etale_HenselianGlobalSectionsHeavy1
-- name    : WeilConjectures_Etale_HenselianGlobalSectionsHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:12:52.628355+00:00
-- url     : https://prove2.me/theorems/a6cc9210-9547-57d4-8dad-2629215301e0
-- title:
--   Global sections inject into sections over $\operatorname{Spec}A/I$ for a henselian pair
-- statement:
--   For a henselian pair $(A,I)$ and every abelian sheaf $F$ on $(\operatorname{Spec}A)_{ét}$, the unit map $F(\operatorname{Spec}A)\to(i^{*}F)(\operatorname{Spec}A/I)$ on global sections, $i:\operatorname{Spec}A/I\to\operatorname{Spec}A$ is injective (`injective_unitTop`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.6 (tag 09ZH): for a henselian pair $(A,I)$, $\Gamma(\operatorname{Spec}A,F)=\Gamma(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_25.hex_04.Def_WeilConjectures_Etale_JacobsonUnitInjectiveHeavy
import Definitions.hex_2a.hex_ae.Def_WeilConjectures_Etale_HenselianGlobalSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections inject into sections over $\operatorname{Spec}A/I$ for a henselian pair -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [CommRing A] (I : Ideal A)

local notation "𝕏" => Spec (CommRingCat.of A)

theorem injective_unitTop [HenselianRing A I] (F : SmallEtaleAbelianSheaf 𝕏) :
    Function.Injective (unitTop I F) :=
  injective_unit_top_of_le_jacobson HenselianRing.jac F

attribute [instance] FinitePushforwardDatum.isFinite

end WeilConjectures.Etale.HenselPair


