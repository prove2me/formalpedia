-- Prove2me | Definitions.hex_67.hex_7d.Def_WeilConjectures_CurveTrace_PerfectFiniteHomConstructible
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomConstructible
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:11.356489+00:00
-- url     : https://prove2.me/theorems/677df3ca-9118-5ce6-b95a-ccb46b2dc0d9
-- title:
--   Equivariant homomorphisms into a constructible sheaf
-- statement:
--   For a finite monoid $G$ acting on a finite group $M$ by $\sigma$ and on a constructible torsion sheaf $A$, the sheaf of $G$-equivariant homomorphisms from $M$ to $A$ is constructible.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 71.6 (tag 03RZ): constructible abelian sheaves form a weak Serre subcategory, p. 118. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_92.hex_de.Def_WeilConjectures_Etale_ColimitLocalCriterion
import Definitions.hex_6f.hex_9c.Def_WeilConjectures_Etale_EtaleGenericFinitenessSchemes
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_23.hex_1b.Def_WeilConjectures_Etale_FiniteStrataStratification
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_2a.hex_ae.Def_WeilConjectures_Etale_HenselianGlobalSections
import Definitions.hex_2e.hex_e3.Def_WeilConjectures_Etale_SheafifiedColimitSections
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_3f.hex_94.Def_WeilConjectures_Etale_TorsionPresentationDiagram

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Equivariant homomorphisms into a constructible sheaf -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteHom

variable {X : Scheme.{0}} {G M : Type} [Monoid G] [Finite G]
  [AddCommGroup M] [Finite M] (σ : G →* AddMonoid.End M)
  (A : Action (SmallEtaleAbelianSheaf X) G)

theorem constructible (hA : IsConstructibleTorsion A.V) :
    IsConstructibleTorsion ((functor σ).obj A) := by
  have hp (I : Type) [Finite I] :
      IsConstructibleTorsion (∏ᶜ fun _ : I => A.V) :=
    ObjectProperty.prop_of_isLimit_fan
      (P := fun F : SmallEtaleAbelianSheaf X => IsConstructibleTorsion F)
      (limit.isLimit (Discrete.functor (fun _ : I => A.V))) (fun _ => hA)
  exact isConstructibleTorsion_kernel (relationMap σ A) (hp M) (hp (Relations G M))

end WeilConjectures.CurveTrace.FiniteHom


