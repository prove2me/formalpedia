-- Prove2me | Definitions.hex_58.hex_44.Def_WeilConjectures_Etale_GabberAffineTheoremHeavy
-- name    : WeilConjectures_Etale_GabberAffineTheoremHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:29:28.192828+00:00
-- url     : https://prove2.me/theorems/584446c6-1f30-506b-8ce1-3c6c92925856
-- title:
--   Gabber's affine theorem from the restricted killing property
-- statement:
--   Let $(A,I)$ be a henselian pair with $A$ noetherian, $X=\operatorname{Spec}A$, $Z=\operatorname{Spec}A/I$. If the restricted killing property holds for $Z\to X$, then for every torsion abelian sheaf $F$ on $X_{ét}$ and every $q$, the restriction map $H^q(X_{ét},F)\to H^q(Z_{ét},F|_Z)$ is bijective .
--
--   This heavy bundle holds the final assembly; the two other hypotheses of the general form are discharged by results proved elsewhere.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_39.hex_10.Def_WeilConjectures_Etale_SubalgebraPushforwardEmbedding
import Theorems.hex_3d.hex_0d.Thm_WeilConjectures_Etale_Embed_finitePushforwardEmbeddingHyp
import Definitions.hex_d7.hex_7b.Def_WeilConjectures_Etale_LambdaInjKillHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Gabber's affine theorem from the restricted killing property -/

namespace WeilConjectures.Etale.GabberAffine

universe u

open AlgebraicGeometry FiniteFields.Etale

theorem gabber_of_killsRestrictedTorsionClasses {A : Type u} [CommRing A] (I : Ideal A) [IsNoetherianRing A]
    [HenselianRing A I] (hZ : KillsRestrictedTorsionClasses (HenselPair.specMk I)) (q : ℕ)
    (F : SmallEtaleAbelianSheaf (Spec (CommRingCat.of A))) (hF : HenselPair.IsTorsionSheaf F) :
    Function.Bijective (res (HenselPair.specMk I) F q) :=
  LambdaInj.gabber_of_embedding_of_killsRestrictedTorsionClasses I Embed.finitePushforwardEmbeddingHyp hZ q F hF

end WeilConjectures.Etale.GabberAffine


