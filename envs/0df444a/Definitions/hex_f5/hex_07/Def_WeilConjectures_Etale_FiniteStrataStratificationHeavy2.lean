-- Prove2me | Definitions.hex_f5.hex_07.Def_WeilConjectures_Etale_FiniteStrataStratificationHeavy2
-- name    : WeilConjectures_Etale_FiniteStrataStratificationHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:00.486382+00:00
-- url     : https://prove2.me/theorems/f507b9d4-71df-5c65-9502-5ef164aabb60
-- title:
--   Extension by zero from an affine étale scheme is constructible
-- statement:
--   For $j:U\to X$ étale with $X$ locally noetherian and $U$ affine, and $G$ finite locally constant on $U_{ét}$, $j_!G$ is constructible torsion (`isConstructibleTorsion_shriek_of_isAffine`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.1 (tag 03S8): $j_!\underline M$ is constructible for $j$ étale between quasi-compact quasi-separated schemes and $M$ finite, p. 122. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_9c.Def_WeilConjectures_Etale_EtaleGenericFinitenessSchemes
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Theorems.hex_81.hex_29.Thm_WeilConjectures_Etale_isConstructibleTorsion_shriek
import Definitions.hex_23.hex_1b.Def_WeilConjectures_Etale_FiniteStrataStratification

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero from an affine étale scheme is constructible -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {U X : Scheme.{u}} (j : U ⟶ X)

variable [Etale j] [IsSeparated j] [QuasiCompact j]

omit [IsSeparated j] [QuasiCompact j] in

theorem isConstructibleTorsion_shriek_of_isAffine [IsLocallyNoetherian X] [IsAffine U]
    {G : SmallEtaleAbelianSheaf U} (hG : IsFiniteLocallyConstant G) :
    IsConstructibleTorsion ((shriek j).obj G) :=
  WeilConjectures.Etale.isConstructibleTorsion_shriek j hG

end WeilConjectures.Etale


