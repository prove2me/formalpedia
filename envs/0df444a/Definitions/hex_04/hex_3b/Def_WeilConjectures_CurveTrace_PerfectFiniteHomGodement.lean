-- Prove2me | Definitions.hex_04.hex_3b.Def_WeilConjectures_CurveTrace_PerfectFiniteHomGodement
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomGodement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:19.701728+00:00
-- url     : https://prove2.me/theorems/043b674f-8110-5ebb-bbc2-d7ec6770864b
-- title:
--   Equivariant homomorphisms into a Godement step
-- statement:
--   `godementFamilyIso`, `godementHomIso`: the first Godement step of $A$ with its $G$-action is a product of skyscrapers at points, and so is the sheaf of equivariant homomorphisms into it; the latter is acyclic for global sections.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Equivariant homomorphisms into a Godement step -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {G M : Type} [Monoid G] [Finite G]
  [AddCommGroup M] [Finite M] (σ : G →* AddMonoid.End M)
  (A : Action (SmallEtaleAbelianSheaf X) G)

/-- The Godement step of a sheaf with action as skyscrapers at points. -/
def godementFamilyIso :
    ((Godement.step X).mapAction G).obj A ≅
      ((Godement.familySkyscrapers X).mapAction G).obj (((Godement.fibres X).mapAction G).obj A) :=
  Action.mkIso (Iso.refl _) (by
    intro g
    change (Godement.step X).map (A.ρ g) ≫ 𝟙 _ =
      𝟙 _ ≫ (Godement.familySkyscrapers X).map ((Godement.fibres X).map (A.ρ g))
    rw [Category.comp_id, Category.id_comp]
    apply Pi.hom_ext
    intro x
    simp [Functor.mapAction, Godement.step, Godement.familySkyscrapers, Godement.fibres,
      Godement.component])

/-- Equivariant homomorphisms into the Godement step as skyscrapers at points. -/
def godementHomIso :
    (functor σ).obj (((Godement.step X).mapAction G).obj A) ≅
      (Godement.familySkyscrapers X).obj
        ((functor σ).obj (((Godement.fibres X).mapAction G).obj A)) :=
  (functor σ).mapIso (godementFamilyIso A) ≪≫
    (comparisonIso σ (Godement.familySkyscrapers X)
      (((Godement.fibres X).mapAction G).obj A)).symm

theorem godement_acyclic :
    Abelian.IsExtAcyclic (Godement.integralSheaf X)
      ((functor σ).obj (((Godement.step X).mapAction G).obj A)) :=
  (Godement.family_extAcyclic X
    ((functor σ).obj (((Godement.fibres X).mapAction G).obj A))).of_iso (godementHomIso σ A).symm

end WeilConjectures.CurveTrace.FiniteHom


