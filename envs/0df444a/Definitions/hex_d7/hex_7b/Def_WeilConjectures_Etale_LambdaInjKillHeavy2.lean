-- Prove2me | Definitions.hex_d7.hex_7b.Def_WeilConjectures_Etale_LambdaInjKillHeavy2
-- name    : WeilConjectures_Etale_LambdaInjKillHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:43.596635+00:00
-- url     : https://prove2.me/theorems/d77b910d-12c7-584a-984d-5e31064df0eb
-- title:
--   Gabber's affine theorem from the embedding hypothesis and the restricted killing property
-- statement:
--   Let $(A,I)$ be a henselian pair with $A$ noetherian. Assume that every constructible torsion sheaf on $\operatorname{Spec}A$ embeds into a finite direct sum of pushforwards along finite morphisms, and the restricted killing property for $\operatorname{Spec}A/I\to\operatorname{Spec}A$. Then for every torsion sheaf $F$ and every $q$, the restriction $H^q(\operatorname{Spec}A,F)\to H^q(\operatorname{Spec}A/I,F|)$ is bijective. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e9.hex_8d.Thm_WeilConjectures_Etale_LambdaInj_killsTorsionClasses
import Definitions.hex_74.hex_95.Def_WeilConjectures_Etale_GabberRestrictionHeavy2
import Definitions.hex_1e.hex_84.Def_WeilConjectures_Etale_LambdaInjKill

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Gabber's affine theorem from the embedding hypothesis and the restricted killing property -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section Sections

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}]

end Sections

variable {X : Scheme.{u}}

variable (F : SmallEtaleAbelianSheaf X)

variable {F}

theorem gabber_of_embedding_of_killsRestrictedTorsionClasses {A : Type u} [CommRing A] (I : Ideal A) [IsNoetherianRing A]
    [HenselianRing A I] (hEmb : HenselPair.FinitePushforwardEmbeddingHyp A)
    (hZ : GabberAffine.KillsRestrictedTorsionClasses (HenselPair.specMk I))
    (q : ℕ) (F : SmallEtaleAbelianSheaf (Spec (CommRingCat.of A)))
    (hF : HenselPair.IsTorsionSheaf F) :
    Function.Bijective (GabberAffine.res (HenselPair.specMk I) F q) :=
  GabberAffine.gabber_of_embedding_of_killsTorsionClasses I hEmb (killsTorsionClasses _) hZ q F hF

end WeilConjectures.Etale.LambdaInj


