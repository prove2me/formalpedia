-- Prove2me | Definitions.hex_f6.hex_f4.Def_WeilConjectures_Etale_ProperBaseChangeP1GenericHeavy1
-- name    : WeilConjectures_Etale_ProperBaseChangeP1GenericHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:51.63985+00:00
-- url     : https://prove2.me/theorems/f6f46873-5c51-5bfd-a116-ca3e2f30a575
-- title:
--   Global sections inject along a subscheme meeting no proper open
-- statement:
--   If every open containing the image of $i:Z\to X$ is all of $X$, then the unit map $F(X)\to(i^{*}F)(Z)$ on global sections is injective for every abelian sheaf $F$ (`injective_unitTopX`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.6 (tag 09ZH): for a henselian pair $(A,I)$, $\Gamma(\operatorname{Spec}A,F)=\Gamma(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_12.hex_65.Thm_WeilConjectures_Etale_HenselPair_injective_unit_top
import Definitions.hex_c8.hex_ab.Def_WeilConjectures_Etale_ProperBaseChangeP1Generic

attribute [local instance] WeilConjectures.Etale.ProperBaseChangeP1.hasFiniteBiproducts_sheafX

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections inject along a subscheme meeting no proper open -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ProperBaseChangeP1

open WeilConjectures.Etale.HenselPair WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

theorem injective_unitTopX (hZ : OpenNbhdTotal i) (F : SmallEtaleAbelianSheaf X) :
    Function.Injective (unitTopX i F) :=
  WeilConjectures.Etale.HenselPair.injective_unit_top i hZ F

attribute [instance] FinDatum.isFinite

end WeilConjectures.Etale.ProperBaseChangeP1


