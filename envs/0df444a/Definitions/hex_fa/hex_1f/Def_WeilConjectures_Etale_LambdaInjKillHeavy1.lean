-- Prove2me | Definitions.hex_fa.hex_1f.Def_WeilConjectures_Etale_LambdaInjKillHeavy1
-- name    : WeilConjectures_Etale_LambdaInjKillHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:49.519525+00:00
-- url     : https://prove2.me/theorems/fa1fa7b5-d521-59b4-8803-de24c57d7575
-- title:
--   Pushouts of torsion étale sheaves are torsion
-- statement:
--   For morphisms $f:A\to B$, $g:A\to D$ of abelian sheaves on $X_{ét}$ with $B$ and $D$ torsion, the pushout of $f$ and $g$ is a torsion sheaf (`isTorsionSheaf_pushout`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_76.hex_f2.Thm_WeilConjectures_Etale_GabberAffine_isTorsionSheaf_of_epi
import Definitions.hex_1e.hex_84.Def_WeilConjectures_Etale_LambdaInjKill

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushouts of torsion étale sheaves are torsion -/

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

lemma isTorsionSheaf_pushout {A B D : SmallEtaleAbelianSheaf X} (f : A ⟶ B) (g : A ⟶ D)
    (hB : HenselPair.IsTorsionSheaf B) (hD : HenselPair.IsTorsionSheaf D) :
    HenselPair.IsTorsionSheaf (pushout f g) :=
  WeilConjectures.Etale.GabberAffine.isTorsionSheaf_of_epi (biprod.desc (pushout.inl f g) (pushout.inr f g))
    (isTorsionSheaf_biprod hB hD)

variable (F : SmallEtaleAbelianSheaf X)

variable {F}

end WeilConjectures.Etale.LambdaInj


