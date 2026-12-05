-- Prove2me | Definitions.hex_dd.hex_df.Def_WeilConjectures_CurveTrace_ActionModulesStalks
-- name    : WeilConjectures_CurveTrace_ActionModulesStalks
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:47:08.232069+00:00
-- url     : https://prove2.me/theorems/dddf9483-13ea-4472-9ab6-2ee64cc968e8
-- title:
--   Fibres at a point of a site of presheaves with an action, and injectivity of the fibre module
-- statement:
--   Let $\mathcal C$ be a category in `Type 1` with morphisms in `Type 0`, $J$ a Grothendieck topology on it and $\Phi$ a point of the site $(\mathcal C,J)$. Let $P$ be a presheaf of abelian groups on $\mathcal C$ (values in `Ab.{1}`) with $n\cdot\mathrm{id}_P=0$ and an action $\rho:G\to\mathrm{End}(P)$ of a monoid $G$ (in `Type`).
--
--   - Each $P(U)$ and the fibre $P_\Phi$ are killed by $n$; the action induces actions on them, and $P_\Phi$ becomes a $(\mathbb Z/n)[G]$-module.
--   - The fibre is the colimit of the values of $P$ over the category of neighbourhoods of $\Phi$ (the opposite of the category of elements of the fibre functor); the corresponding cocone of $(\mathbb Z/n)[G]$-modules is a colimit cocone.
--   - **Injectivity.** If the ring $(\mathbb Z/n)[G]$ is finite and every $P(U)$ is an injective $(\mathbb Z/n)[G]$-module, then $P_\Phi$ is an injective $(\mathbb Z/n)[G]$-module.
--
--   The finiteness of $(\mathbb Z/n)[G]$ is an explicit hypothesis (it holds when $n>0$ and $G$ is finite). The statement concerns presheaves; no sheaf condition is used.
--
--   **Formalization Note.** The point and its fibre functor are Mathlib's `GrothendieckTopology.Point` and `presheafFiber`. Two local instances, not exported, record the AB5 property of `Ab.{1}` and the additivity of the fibre functor. Injectivity follows from the statement that filtered colimits of injective modules over a finite ring are injective (`FilteredColimitsInjectiveModules`).
-- source:
--   Auxiliary construction of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.RepresentationTheory.Intertwining
import Definitions.hex_0b.hex_c6.Def_WeilConjectures_CurveTrace_FilteredColimitsInjectiveModules
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibres at a point of a site of presheaves with an action, and injectivity of the fibre module -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.CurveTrace.TorsionActions

set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  (Φ : GrothendieckTopology.Point.{0} J)
  (n : ℕ) (P : Cᵒᵖ ⥤ Ab.{1}) (hP : n • 𝟙 P = 0)
  {G : Type} [Monoid G] (ρ : G →* End P)

include hP in
theorem sectionKilled (j : Cᵒᵖ) : n • 𝟙 (P.obj j) = 0 := by
  exact congrArg (fun f : P ⟶ P => f.app j) hP

/-- The action of `G` on the sections `P.obj j` induced by an action on the presheaf `P`. -/
def sectionAction (j : Cᵒᵖ) : G →* End (P.obj j) := actionAt P ρ j

local instance perfectStalkActionsAB5 : AB5OfSize.{0, 0} Ab.{1} := AB5OfSize_shrink.{0, 0, 1, 1} Ab.{1}

local instance perfectStalkActionsAdditive : (Φ.presheafFiber (A := Ab.{1})).Additive :=
  Functor.additive_of_preserves_binary_products _

include hP in
theorem fibreKilled : n • 𝟙 (Φ.presheafFiber.obj P) = 0 := by
  rw [← Φ.presheafFiber.map_id, ← Functor.map_nsmul, hP, Functor.map_zero]

/-- The action of `G` on the fibre of `P` at the point `Φ`. -/
def fibreAction : G →* End (Φ.presheafFiber.obj P) :=
  (Φ.presheafFiber.mapEnd P).comp ρ

/-- The fibre of `P` at the point `Φ`, as a `MonoidAlgebra (ZMod n) G`-module. -/
def fibreModule : ModuleCat.{1} (MonoidAlgebra (ZMod n) G) :=
  moduleObject n (Φ.presheafFiber.obj P) (fibreKilled Φ n P hP) (fibreAction Φ P ρ)

/-- Restriction of presheaves to the opposite of the category of elements of the fibre functor of `Φ`. -/
def neighbourhoodFunctor : (Cᵒᵖ ⥤ Ab.{1}) ⥤ (Φ.fiber.Elementsᵒᵖ ⥤ Ab.{1}) :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryOfElements.π Φ.fiber).op

/-- The action of `G` on the restriction of `P` to the neighbourhoods of `Φ`. -/
def neighbourhoodAction : G →* End ((neighbourhoodFunctor Φ).obj P) :=
  ((neighbourhoodFunctor Φ).mapEnd P).comp ρ

include hP in
theorem neighbourhoodKilled (j : Φ.fiber.Elementsᵒᵖ) :
    n • 𝟙 (((neighbourhoodFunctor Φ).obj P).obj j) = 0 :=
  sectionKilled n P hP (op j.unop.1)

/-- The cocone of modules exhibiting the fibre module as a colimit over the neighbourhoods of `Φ`. -/
def fibreModuleCocone : Cocone
    (diagram n ((neighbourhoodFunctor Φ).obj P) (neighbourhoodKilled Φ n P hP)
      (neighbourhoodAction Φ P ρ)) :=
  moduleCocone n _ _ _ (Φ.presheafFiberCocone P) (fibreKilled Φ n P hP)
    (fibreAction Φ P ρ)
    (fun g j => Φ.toPresheafFiber_naturality (ρ g) j.unop.1 j.unop.2)

/-- The cocone `fibreModuleCocone` is a colimit cocone. -/
def fibreModuleCoconeIsColimit : IsColimit (fibreModuleCocone Φ n P hP ρ) :=
  moduleCoconeIsColimit n _ _ _ _ _ _ _ (Φ.isColimitPresheafFiberCocone P)

variable [Finite (MonoidAlgebra (ZMod n) G)]

theorem fibre_injective
    (h : ∀ j, Module.Injective (MonoidAlgebra (ZMod n) G)
      (moduleObject n (P.obj j) (sectionKilled n P hP j) (sectionAction P ρ j))) :
    Module.Injective (MonoidAlgebra (ZMod n) G) (fibreModule Φ n P hP ρ) := by
  let D := diagram n ((neighbourhoodFunctor Φ).obj P) (neighbourhoodKilled Φ n P hP)
    (neighbourhoodAction Φ P ρ)
  let (j : Φ.fiber.Elementsᵒᵖ) : Module.Injective (MonoidAlgebra (ZMod n) G) (D.obj j) :=
    h (op j.unop.1)
  exact FiniteRingColimits.injective_colimit_small_homs D
    (fibreModuleCocone Φ n P hP ρ) (fibreModuleCoconeIsColimit Φ n P hP ρ)

end WeilConjectures.CurveTrace.TorsionActions


