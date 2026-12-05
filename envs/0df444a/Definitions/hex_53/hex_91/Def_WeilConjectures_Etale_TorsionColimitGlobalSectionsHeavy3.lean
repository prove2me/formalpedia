-- Prove2me | Definitions.hex_53.hex_91.Def_WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy3
-- name    : WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:11:54.800562+00:00
-- url     : https://prove2.me/theorems/5391ea2e-f98d-5531-94e5-92d02f977cb4
-- title:
--   Bijectivity on global sections for filtered colimits of embeddable sheaves
-- statement:
--   Let $(A,I)$ be a henselian pair. If $F$ is a filtered colimit of sheaves embedding into finite pushforwards, then the unit map $F(\operatorname{Spec}A)\to(i^{*}F)(\operatorname{Spec}A/I)$ on global sections, $i:\operatorname{Spec}A/I\to\operatorname{Spec}A$ is bijective (`bijective_unitTop_of_isColimitOfEmbeddable`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_67.hex_ec.Def_WeilConjectures_Etale_HenselianGlobalSectionsHeavy2
import Definitions.hex_20.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Bijectivity on global sections for filtered colimits of embeddable sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

open WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [CommRing A] (I : Ideal A)

local notation "𝕏" => Spec (CommRingCat.of A)

theorem bijective_unitTop_of_isColimitOfEmbeddable [HenselianRing A I] {F : SmallEtaleAbelianSheaf 𝕏}
    (hF : IsColimitOfEmbeddable F) : Function.Bijective (unitTop I F) := by
  obtain ⟨K, _, _, D, c, ⟨hc⟩, ⟨e⟩, hD⟩ := hF
  refine ⟨injective_unitTop I F, WeilConjectures.Etale.HenselPair.surjective_unitTop_of_mono I e.inv ?_⟩
  exact surjective_unitTop_of_isColimitL I D c hc fun k ↦ (bijective_unitTop_of_embeds I (hD k)).2

end WeilConjectures.Etale.HenselPair


