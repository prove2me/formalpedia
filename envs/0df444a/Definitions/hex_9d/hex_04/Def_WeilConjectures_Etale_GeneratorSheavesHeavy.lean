-- Prove2me | Definitions.hex_9d.hex_04.Def_WeilConjectures_Etale_GeneratorSheavesHeavy
-- name    : WeilConjectures_Etale_GeneratorSheavesHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:49.492036+00:00
-- url     : https://prove2.me/theorems/9d0466b6-0e27-54cb-8799-ebe52205683c
-- title:
--   Generator sheaves of affine étale objects are constructible
-- statement:
--   On a locally noetherian $X$, for $V$ affine étale and $N\ne0$, $j_{V!}\mathbb Z/N$ is constructible torsion (`isConstructibleTorsion_genSheaf`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.1 (tag 03S8): $j_!\underline M$ is constructible for $j$ étale between quasi-compact quasi-separated schemes and $M$ finite, p. 122. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9e.hex_e9.Def_WeilConjectures_Etale_FilteredColimitSections
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_f5.hex_07.Def_WeilConjectures_Etale_FiniteStrataStratificationHeavy2
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generator sheaves of affine étale objects are constructible -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

variable {G : SmallEtaleAbelianSheaf X} {V : X.Etale} {N : ℕ}

theorem isConstructibleTorsion_genSheaf [IsLocallyNoetherian X] (V : X.Etale)
    [IsAffine V.left] (N : ℕ) [NeZero N] : IsConstructibleTorsion (genSheaf V N) :=
  haveI : IsLocallyNoetherian ((Functor.fromPUnit X).obj V.right) := ‹IsLocallyNoetherian X›
  haveI : IsAffine ((𝟭 Scheme).obj V.left) := ‹IsAffine V.left›
  isConstructibleTorsion_shriek_of_isAffine V.hom (isFiniteLocallyConstant_constant V.left (zmodAb N))

end WeilConjectures.Etale.TorsionColim


