-- Prove2me | Definitions.hex_41.hex_47.Def_WeilConjectures_Etale_ProperBaseChangeP1GenericHeavy4
-- name    : WeilConjectures_Etale_ProperBaseChangeP1GenericHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:11.160665+00:00
-- url     : https://prove2.me/theorems/41472612-ed84-5672-b471-2d246d04de18
-- title:
--   Global sections of torsion sheaves along a subscheme
-- statement:
--   Let $X$ be locally noetherian, $i:Z\to X$ with $Z$ quasi-compact quasi-separated, satisfying `OpenNbhdTotal i`, `LCRestrictionBijective i`, and such that constructible torsion sheaves on $X$ embed into finite pushforwards. Then the unit map $F(X)\to(i^{*}F)(Z)$ on global sections is bijective for every torsion sheaf $F$ (`bijective_unitTopX_of_finitePushforwardEmbedding`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.1 (tag 0A0B): for $f:X\to\operatorname{Spec}A$ proper over a henselian pair, $\Gamma(X,F)=\Gamma(X\times_A A/I,F|)$, p. 181. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_78.hex_68.Def_WeilConjectures_Etale_ProperBaseChangeP1GenericHeavy2
import Definitions.hex_f3.hex_56.Def_WeilConjectures_Etale_ProperBaseChangeP1GenericHeavy3

attribute [local instance] WeilConjectures.Etale.ProperBaseChangeP1.hasFiniteBiproducts_sheafX

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of torsion sheaves along a subscheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ProperBaseChangeP1

open WeilConjectures.Etale.HenselPair WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

attribute [instance] FinDatum.isFinite

theorem bijective_unitTopX_of_finitePushforwardEmbedding [IsLocallyNoetherian X] [CompactSpace Z] [QuasiSeparatedSpace Z]
    (hZ : OpenNbhdTotal i) (hLC : LCRestrictionBijective i) (hEmb : FinitePushforwardEmbeddingX X)
    (F : SmallEtaleAbelianSheaf X) (hF : IsTorsionSheaf F) :
    Function.Bijective (unitTopX i F) :=
  bijective_unitTopX_of_isColimitOfEmbeddable i hZ hLC (isColimitOfEmbeddableX_of_finitePushforwardEmbedding hEmb F hF)

end WeilConjectures.Etale.ProperBaseChangeP1


