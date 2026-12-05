-- Prove2me | Definitions.hex_09.hex_bb.Def_WeilConjectures_Etale_GabberRestrictionHeavy1
-- name    : WeilConjectures_Etale_GabberRestrictionHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:39.251645+00:00
-- url     : https://prove2.me/theorems/09bb191d-1e01-53b7-9d03-9ff2226f7a7f
-- title:
--   Cokernels of maps into torsion étale sheaves are torsion
-- statement:
--   For a morphism $m:F\to F'$ of abelian sheaves on $X_{ét}$ with $F'$ a torsion sheaf, the cokernel of $m$ is a torsion sheaf (`isTorsionSheaf_cokernel`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_76.hex_f2.Thm_WeilConjectures_Etale_GabberAffine_isTorsionSheaf_of_epi
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cokernels of maps into torsion étale sheaves are torsion -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

lemma isTorsionSheaf_cokernel {F F' : SmallEtaleAbelianSheaf X} (m : F ⟶ F')
    (hF' : HenselPair.IsTorsionSheaf F') : HenselPair.IsTorsionSheaf (cokernel m) :=
  WeilConjectures.Etale.GabberAffine.isTorsionSheaf_of_epi (cokernel.π m) hF'

end WeilConjectures.Etale.GabberAffine


