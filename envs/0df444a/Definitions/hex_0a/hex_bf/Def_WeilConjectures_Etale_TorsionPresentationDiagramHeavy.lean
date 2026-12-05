-- Prove2me | Definitions.hex_0a.hex_bf.Def_WeilConjectures_Etale_TorsionPresentationDiagramHeavy
-- name    : WeilConjectures_Etale_TorsionPresentationDiagramHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:31.421051+00:00
-- url     : https://prove2.me/theorems/0abf793f-314e-51b9-8da9-5b3042f7165e
-- title:
--   The stages of the presentation diagram are constructible
-- statement:
--   On a locally noetherian $X$, the sums of generator sheaves, the sums of relation sheaves and the stages of the presentation diagram of an abelian sheaf are constructible torsion sheaves (`isConstructibleTorsion_C`, `isConstructibleTorsion_Rsum`, `isConstructibleTorsion_diagram`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.1 (tag 03S8): $j_!\underline M$ is constructible for $j$ étale between quasi-compact quasi-separated schemes and $M$ finite, p. 122. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_92.hex_de.Def_WeilConjectures_Etale_ColimitLocalCriterion
import Definitions.hex_2a.hex_ae.Def_WeilConjectures_Etale_HenselianGlobalSections
import Definitions.hex_2e.hex_e3.Def_WeilConjectures_Etale_SheafifiedColimitSections
import Definitions.hex_9d.hex_04.Def_WeilConjectures_Etale_GeneratorSheavesHeavy
import Definitions.hex_3f.hex_94.Def_WeilConjectures_Etale_TorsionPresentationDiagram

attribute [local instance] WeilConjectures.Etale.TorsionColim.hasFiniteBiproducts_sheaf'

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The stages of the presentation diagram are constructible -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {X : Scheme.{u}}

variable (F : SmallEtaleAbelianSheaf X)

variable {F}

variable [IsLocallyNoetherian X]

theorem isConstructibleTorsion_C (A : Finset (Gen F)) : IsConstructibleTorsion (C F A) :=
  isConstructibleTorsion_biproduct _ fun a ↦
    haveI := a.1.affine
    haveI : NeZero a.1.N := ⟨a.1.pos.ne'⟩
    isConstructibleTorsion_genSheaf a.1.V a.1.N

theorem isConstructibleTorsion_Rsum (k : Idx F) : IsConstructibleTorsion (Rsum k) :=
  isConstructibleTorsion_biproduct _ fun b ↦
    haveI := b.1.affine
    haveI : NeZero b.1.N := ⟨b.1.pos.ne'⟩
    isConstructibleTorsion_genSheaf b.1.V b.1.N

theorem isConstructibleTorsion_diagram (k : Idx F) : IsConstructibleTorsion ((diagram F).obj k) :=
  isConstructibleTorsion_cokernel _ (isConstructibleTorsion_Rsum k)
    (isConstructibleTorsion_C k.gens)

end WeilConjectures.Etale.TorsionColim


