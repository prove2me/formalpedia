-- Prove2me | Definitions.hex_48.hex_0c.Def_WeilConjectures_Etale_P1VanishChartHeavy2
-- name    : WeilConjectures_Etale_P1VanishChartHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:32:04.078091+00:00
-- url     : https://prove2.me/theorems/480c5bbe-e53b-5cce-b078-fc719713de3c
-- title:
--   Surjectivity for the henselization of a pair from the restricted killing property
-- statement:
--   Let $B$ be a ring and $K$ an ideal with $B^h$ noetherian. If the restricted killing property holds for $\operatorname{Spec}B^h/KB^h\to\operatorname{Spec}B^h$, then restriction to the reduction is surjective on cohomology of torsion sheaves (`gabberHyp_of_killsRestrictedTorsionClasses`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_58.hex_44.Def_WeilConjectures_Etale_GabberAffineTheoremHeavy
import Definitions.hex_09.hex_3c.Def_WeilConjectures_Etale_HenselizationPairHeavy
import Definitions.hex_a1.hex_c2.Def_WeilConjectures_Etale_P1VanishChart

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Surjectivity for the henselization of a pair from the restricted killing property -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1Vanish

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open Henselization

theorem gabberHyp_of_killsRestrictedTorsionClasses {B : Type u} [CommRing B] (K : Ideal B)
    [IsNoetherianRing (pairHenselization K)]
    (hZ : GabberAffine.KillsRestrictedTorsionClasses
      (HenselPair.specMk (K.map (algebraMap B (pairHenselization K))))) :
    GabberHyp K :=
  fun q F hF ↦ (GabberAffine.gabber_of_killsRestrictedTorsionClasses _ hZ q F hF).2

section Henselization

variable {X : Scheme.{u}} {B : Type u} [CommRing B] (K : Ideal B)
  (u : Spec (CommRingCat.of B) ⟶ X) [Etale u]

variable {K u}

end Henselization

end WeilConjectures.Etale.P1Vanish


