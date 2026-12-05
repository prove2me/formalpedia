-- Prove2me | Definitions.hex_25.hex_04.Def_WeilConjectures_Etale_JacobsonUnitInjectiveHeavy
-- name    : WeilConjectures_Etale_JacobsonUnitInjectiveHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:26.024281+00:00
-- url     : https://prove2.me/theorems/2504f828-d035-53ed-b87f-87488349e86c
-- title:
--   Global sections inject into sections over $\operatorname{Spec}A/I$ when $I$ is in the Jacobson radical
-- statement:
--   Let $A$ be a ring, $I$ an ideal contained in the Jacobson radical and $F$ an abelian sheaf on $(\operatorname{Spec}A)_{ét}$. The unit $F\to i_*i^{*}F$ for $i:\operatorname{Spec}A/I\to\operatorname{Spec}A$ is injective on global sections (`injective_unit_top_of_le_jacobson`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.6 (tag 09ZH): for a henselian pair $(A,I)$, $\Gamma(\operatorname{Spec}A,F)=\Gamma(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_12.hex_65.Thm_WeilConjectures_Etale_HenselPair_injective_unit_top
import Definitions.hex_f3.hex_11.Def_WeilConjectures_Etale_JacobsonUnitInjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections inject into sections over $\operatorname{Spec}A/I$ when $I$ is in the Jacobson radical -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

universe u

set_option backward.isDefEq.respectTransparency.types false

open WeilConjectures.Etale

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

theorem injective_unit_top_of_le_jacobson {A : Type u} [CommRing A] {I : Ideal A}
    (hI : I ≤ Ideal.jacobson ⊥) (F : SmallEtaleAbelianSheaf (Spec (CommRingCat.of A))) :
    Function.Injective
      (((smallEtalePullbackPushforwardAdjunction
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).unit.app F).hom.app
        (op (topEtale _))) :=
  injective_unit_top _ (eq_univ_of_range_subset hI) F

end WeilConjectures.Etale.HenselPair


