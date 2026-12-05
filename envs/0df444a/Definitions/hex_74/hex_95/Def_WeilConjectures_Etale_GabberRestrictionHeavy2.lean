-- Prove2me | Definitions.hex_74.hex_95.Def_WeilConjectures_Etale_GabberRestrictionHeavy2
-- name    : WeilConjectures_Etale_GabberRestrictionHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:15.709275+00:00
-- url     : https://prove2.me/theorems/7495db39-b383-5b3b-baf2-227a303a1a46
-- title:
--   Gabber's affine theorem from two killing properties and an embedding hypothesis
-- statement:
--   Let $(A,I)$ be a henselian pair with $A$ noetherian, $X=\operatorname{Spec}A$, $Z=\operatorname{Spec}A/I$. Assume the embedding hypothesis (every constructible torsion sheaf on $X$ embeds into a finite sum of pushforwards along finite morphisms), the killing property for $X$ and the restricted killing property for $Z\to X$. Then for every torsion sheaf $F$ on $X_{ét}$ and every $q$, the restriction $H^q(X_{ét},F)\to H^q(Z_{ét},F|_Z)$ is bijective . This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_7b.hex_bf.Thm_WeilConjectures_Etale_GabberAffine_bijective_res_zero_of_unit
import Theorems.hex_64.hex_d8.Thm_WeilConjectures_Gabber_bijective_res_of_gabber
import Definitions.hex_09.hex_bb.Def_WeilConjectures_Etale_GabberRestrictionHeavy1
import Definitions.hex_56.hex_11.Def_WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy4

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Gabber's affine theorem from two killing properties and an embedding hypothesis -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

theorem gabber_of_embedding_of_killsTorsionClasses {A : Type u} [CommRing A] (I : Ideal A) [IsNoetherianRing A]
    [HenselianRing A I] (hEmb : HenselPair.FinitePushforwardEmbeddingHyp A)
    (hX : KillsTorsionClasses (Spec (CommRingCat.of A))) (hZ : KillsRestrictedTorsionClasses (HenselPair.specMk I))
    (q : ℕ) (F : SmallEtaleAbelianSheaf (Spec (CommRingCat.of A)))
    (hF : HenselPair.IsTorsionSheaf F) : Function.Bijective (res (HenselPair.specMk I) F q) :=
  WeilConjectures.Gabber.bijective_res_of_gabber (smallEtalePullback (HenselPair.specMk I))
    (tau (HenselPair.specMk I)) HenselPair.IsTorsionSheaf
    (fun m _ _ hF' ↦ isTorsionSheaf_cokernel m hF')
    (fun F hF ↦ WeilConjectures.Etale.GabberAffine.bijective_res_zero_of_unit _ F
      (HenselPair.bijective_unit_top_of_henselian_of_finitePushforwardEmbedding I hEmb F hF)) hX hZ q F hF

end WeilConjectures.Etale.GabberAffine


