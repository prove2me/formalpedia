-- Prove2me | Definitions.hex_e3.hex_52.Def_WeilConjectures_CurveTrace_ActionModulesProducts
-- name    : WeilConjectures_CurveTrace_ActionModulesProducts
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:46:55.014352+00:00
-- url     : https://prove2.me/theorems/e352b9b9-3fb2-584a-98eb-63eac9ae2ce0
-- title:
--   Products of injective modules, and products of $(\mathbb Z/n)[G]$-modules given by actions
-- statement:
--   - For a ring $A$ (in `Type`) and a family $(B_i)_{i\in I}$ of injective $A$-modules ($I$ in `Type`), the categorical product $\prod_iB_i$ in $A$-modules is injective.
--
--   Throughout, $n$ is a natural number, $G$ a monoid (in `Type`), and abelian groups live in `Ab.{1}`. An abelian group $B$ with $n\cdot\mathrm{id}_B=0$ and an action $\rho:G\to\mathrm{End}(B)$ (a monoid homomorphism) is viewed as a module over the monoid algebra $(\mathbb Z/n)[G]$.
--
--   - For a family $(B_i)$ of abelian groups killed by $n$ with actions $\rho_i$, and a fan $c$ over it whose vertex is killed by $n$ and carries an action $\kappa$ compatible with the projections: the corresponding fan of $(\mathbb Z/n)[G]$-modules, which is a limit fan if $c$ is a product in $\mathbf{Ab}$.
--   - In that case, if every module attached to $B_i$ is injective, so is the module attached to the vertex.
--
--   The file also declares, in a separate section, variables for cones over a diagram with an action that no declaration uses; they carry no statement.
--
--   **Formalization Note.** The first statement goes through Mathlib's `Module.Injective.pi` and the identification `ModuleCat.piIsoPi` of the categorical product with the product of modules.
-- source:
--   Auxiliary construction of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.RepresentationTheory.Intertwining
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Products of injective modules, and products of $(\mathbb Z/n)[G]$-modules given by actions -/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.TorsionActions

set_option backward.isDefEq.respectTransparency false

variable (n : ℕ) {G : Type} [Monoid G]
  {J : Type 1} [Category* J] (F : J ⥤ Ab.{1})
  (hF : ∀ j, n • 𝟙 (F.obj j) = 0) (ρ : G →* End F)
  (c : Cone F) (hC : n • 𝟙 c.pt = 0) (κ : G →* End c.pt)
  (hκ : ∀ g j, κ g ≫ c.π.app j = c.π.app j ≫ (ρ g).app j)

end WeilConjectures.CurveTrace.TorsionActions

namespace WeilConjectures.CurveTrace.ActionProducts

variable {A : Type} [Ring A] {I : Type} (B : I → ModuleCat.{1} A)

theorem injective_product (h : ∀ i, Injective (B i)) : Injective (∏ᶜ B) := by
  let (i : I) : Injective (B i) := h i
  let (i : I) : Module.Injective A (B i) := Module.injective_module_of_injective_object _ _
  let : Module.Injective A (∀ i, B i) := Module.Injective.pi A (fun i => B i)
  exact Injective.of_iso (ModuleCat.piIsoPi B).symm
    (Module.injective_object_of_injective_module _ _)

end WeilConjectures.CurveTrace.ActionProducts

namespace WeilConjectures.CurveTrace.ActionProducts

open TorsionActions
set_option backward.isDefEq.respectTransparency false

variable (n : ℕ) {G : Type} [Monoid G] {I : Type}
  (B : I → Ab.{1}) (hB : ∀ i, n • 𝟙 (B i) = 0) (ρ : ∀ i, G →* End (B i))

variable (c : Fan B) (hC : n • 𝟙 c.pt = 0) (κ : G →* End c.pt)
  (hκ : ∀ g i, κ g ≫ c.π.app ⟨i⟩ = c.π.app ⟨i⟩ ≫ ρ i g)

/-- The fan of `MonoidAlgebra (ZMod n) G`-modules attached to a fan of abelian groups killed by `n` with compatible actions. -/
def productModuleCone : Fan (fun i => moduleObject n (B i) (hB i) (ρ i)) :=
  Fan.mk (moduleObject n c.pt hC κ) fun i =>
    moduleMap n hC (hB i) κ (ρ i) (c.π.app ⟨i⟩) (fun g => (hκ g i).symm)

/-- If the fan of abelian groups is a product, the corresponding fan of modules is a limit. -/
def productModuleConeIsLimit (hc : IsLimit c) :
    IsLimit (productModuleCone n B hB ρ c hC κ hκ) := by
  let V := forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}
  let D := Discrete.functor (fun i => moduleObject n (B i) (hB i) (ρ i))
  let e : D ⋙ V ≅ Discrete.functor B := Discrete.natIso fun i =>
    letI := coefficientModule n (B i.as) (hB i.as)
    (representation n (B i.as) (hB i.as) (ρ i.as)).asModuleEquiv.toAddEquiv.toAddCommGrpIso
  have h := (IsLimit.postcomposeHomEquiv e.symm c).symm hc
  have h' : IsLimit (V.mapCone (productModuleCone n B hB ρ c hC κ hκ)) := by
    apply h.ofIsoLimit
    letI := coefficientModule n c.pt hC
    exact Cone.ext
      ((representation n c.pt hC κ).asModuleEquiv.toAddEquiv.toAddCommGrpIso)
      (by intro j; ext x; rfl)
  exact isLimitOfReflects V h'

include hκ in
theorem injective_of_product (hc : IsLimit c)
    (hi : ∀ i, Injective (moduleObject n (B i) (hB i) (ρ i))) :
    Injective (moduleObject n c.pt hC κ) := by
  let e := (productModuleConeIsLimit n B hB ρ c hC κ hκ hc).conePointUniqueUpToIso
    (limit.isLimit (Discrete.functor (fun i => moduleObject n (B i) (hB i) (ρ i))))
  exact Injective.of_iso e.symm (injective_product _ hi)

end WeilConjectures.CurveTrace.ActionProducts


