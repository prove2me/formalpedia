-- Prove2me | Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules
-- name    : WeilConjectures_CurveTrace_TorsionActionModules
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:42:27.736076+00:00
-- url     : https://prove2.me/theorems/6a9a1b5f-a765-427c-b4cb-13b97d7fd0f8
-- title:
--   Abelian groups killed by $n$ with a monoid action, as modules over $(\mathbb Z/n)[G]$, and colimits
-- statement:
--   Throughout, $n$ is a natural number, $G$ a monoid (in `Type`), and abelian groups live in `Ab.{1}`. An abelian group $B$ with $n\cdot\mathrm{id}_B=0$ and an action $\rho:G\to\mathrm{End}(B)$ (a monoid homomorphism) is viewed as a module over the monoid algebra $(\mathbb Z/n)[G]$.
--
--   - **Modules.** For $B$ with $n\cdot\mathrm{id}_B=0$: its $\mathbb Z/n$-module structure, the representation of $G$ on it, and the resulting $(\mathbb Z/n)[G]$-module. A $G$-equivariant homomorphism $f:B\to C$ (that is, $f\circ\sigma(g)=\rho(g)\circ f$ in the order of application, written `f ≫ σ g = ρ g ≫ f`) gives a module homomorphism.
--   - **Diagrams.** For a functor $F:J\to\mathbf{Ab}$ ($J$ a category in `Type 1`) with $n\cdot\mathrm{id}_{F(j)}=0$ for all $j$ and an action $\rho:G\to\mathrm{End}(F)$ by natural endomorphisms: the action at each $j$, the diagram $J\to(\mathbb Z/n)[G]\text{-}\mathrm{Mod}$, and an isomorphism between its underlying diagram of abelian groups and $F$.
--   - **Colimits.** For a cocone $c$ on $F$ whose vertex is killed by $n$ and carries an action $\kappa$ compatible with the legs, the corresponding cocone of modules; if $c$ is a colimit cocone in $\mathbf{Ab}$, this cocone is a colimit cocone of modules.
--
--   The vertex is assumed killed by $n$ and the compatible action $\kappa$ is given as data; neither is constructed here.
--
--   **Formalization Note.** The module structure is Mathlib's `AddCommGroup.zmodModule`, the module is `Representation.asModule` (an `instance_reducible` definition is used for the $\mathbb Z/n$-structure). The colimit statement is obtained because the forgetful functor from modules to abelian groups reflects colimits.
-- source:
--   Auxiliary construction of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.RepresentationTheory.Intertwining

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Abelian groups killed by $n$ with a monoid action, as modules over $(\mathbb Z/n)[G]$, and colimits -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.TorsionActions

set_option backward.isDefEq.respectTransparency false

variable (n : ℕ) {G : Type} [Monoid G]

/-- The `ZMod n`-module structure on an abelian group killed by `n`. -/
@[instance_reducible] def coefficientModule (B : Ab.{1}) (hB : n • 𝟙 B = 0) : Module (ZMod n) B :=
  AddCommGroup.zmodModule (fun b => by
    have h := congrArg (fun f : B ⟶ B => f.hom b) hB
    exact h)

/-- The representation of `G` over `ZMod n` given by an action of `G` on an abelian group killed by `n`. -/
def representation (B : Ab.{1}) (hB : n • 𝟙 B = 0) (ρ : G →* End B) :
    letI := coefficientModule n B hB
    Representation (ZMod n) G B := by
  letI := coefficientModule n B hB
  exact
    { toFun g := (ρ g).hom.toZModLinearMap n
      map_one' := by ext x; exact congrArg (fun f : End B => f.hom x) ρ.map_one
      map_mul' g h := by ext x; exact congrArg (fun f : End B => f.hom x) (ρ.map_mul g h) }

/-- An abelian group killed by `n` with an action of `G`, as a module over `MonoidAlgebra (ZMod n) G`. -/
def moduleObject (B : Ab.{1}) (hB : n • 𝟙 B = 0) (ρ : G →* End B) :
    ModuleCat.{1} (MonoidAlgebra (ZMod n) G) :=
  letI := coefficientModule n B hB
  ModuleCat.of (MonoidAlgebra (ZMod n) G) (representation n B hB ρ).asModule

/-- The module homomorphism given by a `G`-equivariant homomorphism of abelian groups killed by `n`. -/
def moduleMap {B C : Ab.{1}} (hB : n • 𝟙 B = 0) (hC : n • 𝟙 C = 0)
    (ρ : G →* End B) (σ : G →* End C) (f : B ⟶ C)
    (hf : ∀ g, f ≫ σ g = ρ g ≫ f) :
    moduleObject n B hB ρ ⟶ moduleObject n C hC σ := by
  letI := coefficientModule n B hB
  letI := coefficientModule n C hC
  exact ModuleCat.ofHom
    (Representation.IntertwiningMap.equivLinearMapAsModule
      (representation n B hB ρ) (representation n C hC σ)
      { toLinearMap := f.hom.toZModLinearMap n
        isIntertwining' g := by
          ext x
          exact (congrArg (fun a : B ⟶ C => a.hom x) (hf g)).symm })

variable {J : Type 1} [Category* J] (F : J ⥤ Ab.{1})
  (hF : ∀ j, n • 𝟙 (F.obj j) = 0) (ρ : G →* End F)

/-- The action of `G` on `F.obj j` induced by an action of `G` on the functor `F` by natural endomorphisms. -/
def actionAt (j : J) : G →* End (F.obj j) :=
  ((evaluation J Ab.{1}).obj j).mapEnd F |>.comp ρ

/-- The diagram of `MonoidAlgebra (ZMod n) G`-modules attached to a functor to abelian groups killed by `n` with an action of `G`. -/
def diagram : J ⥤ ModuleCat.{1} (MonoidAlgebra (ZMod n) G) where
  obj j := moduleObject n (F.obj j) (hF j) (actionAt F ρ j)
  map {j k} f := moduleMap n (hF j) (hF k) (actionAt F ρ j) (actionAt F ρ k)
    (F.map f) (fun g => (ρ g).naturality f)
  map_id j := by ext x; exact congrArg (fun f : F.obj j ⟶ F.obj j => f.hom x) (F.map_id j)
  map_comp f g := by ext x; exact congrArg (fun f => f.hom x) (F.map_comp f g)

/-- The underlying diagram of abelian groups of `diagram n F hF ρ` is isomorphic to `F`. -/
def forgetDiagramIso : diagram n F hF ρ ⋙
    forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1} ≅ F :=
  NatIso.ofComponents (fun j =>
    letI := coefficientModule n (F.obj j) (hF j)
    (representation n (F.obj j) (hF j) (actionAt F ρ j)).asModuleEquiv.toAddEquiv.toAddCommGrpIso)
    (by intro j k f; ext x; rfl)

variable (c : Limits.Cocone F) (hC : n • 𝟙 c.pt = 0) (κ : G →* End c.pt)
  (hκ : ∀ g j, c.ι.app j ≫ κ g = (ρ g).app j ≫ c.ι.app j)

/-- The cocone of modules attached to a cocone of abelian groups whose vertex is killed by `n` and carries a compatible action. -/
def moduleCocone : Limits.Cocone (diagram n F hF ρ) where
  pt := moduleObject n c.pt hC κ
  ι.app j := moduleMap n (hF j) hC (actionAt F ρ j) κ (c.ι.app j) (fun g => hκ g j)
  ι.naturality j k f := by
    ext x
    exact congrArg (fun a : F.obj j ⟶ c.pt => a.hom x) (c.w f)

/-- If the cocone of abelian groups is a colimit, so is the corresponding cocone of modules. -/
def moduleCoconeIsColimit (hc : Limits.IsColimit c) :
    Limits.IsColimit (moduleCocone n F hF ρ c hC κ hκ) := by
  let V := forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}
  let e := forgetDiagramIso n F hF ρ
  have h := (Limits.IsColimit.precomposeHomEquiv e c).symm hc
  have h' : Limits.IsColimit (V.mapCocone (moduleCocone n F hF ρ c hC κ hκ)) := by
    apply h.ofIsoColimit
    letI := coefficientModule n c.pt hC
    exact Limits.Cocone.ext
      ((representation n c.pt hC κ).asModuleEquiv.toAddEquiv.toAddCommGrpIso.symm)
      (by intro j; ext x; rfl)
  exact Limits.isColimitOfReflects V h'

end WeilConjectures.CurveTrace.TorsionActions


