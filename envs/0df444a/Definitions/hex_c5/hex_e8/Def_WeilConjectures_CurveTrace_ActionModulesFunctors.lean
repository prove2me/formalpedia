-- Prove2me | Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
-- name    : WeilConjectures_CurveTrace_ActionModulesFunctors
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:46:55.918806+00:00
-- url     : https://prove2.me/theorems/c5e8d7d5-5bef-4807-a415-0efaa2387b00
-- title:
--   Transporting an action along additive functors to abelian groups
-- statement:
--   Let $\mathcal C$ be a preadditive category, $F$ an object with $n\cdot\mathrm{id}_F=0$ and an action $\rho:G\to\mathrm{End}(F)$ of a monoid $G$ (in `Type`), and $H,K:\mathcal C\to\mathbf{Ab}$ additive functors (abelian groups in `Ab.{1}`).
--
--   - $H(F)$ is killed by $n$ and carries the action $H\circ\rho$, hence is a $(\mathbb Z/n)[G]$-module.
--   - A natural isomorphism $H\cong K$ gives an isomorphism of the modules $H(F)\cong K(F)$.
--   - For additive $H:\mathcal C\to\mathcal D$ and $K:\mathcal D\to\mathbf{Ab}$, the module attached to $(K\circ H)(F)$ equals (identity isomorphism) the one attached to $K$ applied to $H(F)$ with the action $H\circ\rho$.
-- source:
--   Auxiliary construction of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.RepresentationTheory.Intertwining
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transporting an action along additive functors to abelian groups -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.TorsionActions

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Preadditive C]
  (H K : C ⥤ Ab.{1}) [H.Additive] [K.Additive]
  (n : ℕ) (F : C) (hF : n • 𝟙 F = 0) {G : Type} [Monoid G]
  (ρ : G →* End F)

include hF in
theorem throughKilled : n • 𝟙 (H.obj F) = 0 := by
  rw [← H.map_id, ← Functor.map_nsmul, hF, Functor.map_zero]

/-- The action of `G` on `H.obj F` induced by an action on `F`. -/
def throughAction : G →* End (H.obj F) := (H.mapEnd F).comp ρ

/-- The `MonoidAlgebra (ZMod n) G`-module `H.obj F` with the induced action. -/
def throughModule : ModuleCat.{1} (MonoidAlgebra (ZMod n) G) :=
  moduleObject n (H.obj F) (throughKilled H n F hF) (throughAction H F ρ)

/-- The isomorphism of modules `H.obj F ≅ K.obj F` induced by a natural isomorphism `H ≅ K`. -/
def throughIso (e : H ≅ K) :
    throughModule H n F hF ρ ≅ throughModule K n F hF ρ where
  hom := moduleMap n (throughKilled H n F hF) (throughKilled K n F hF)
    (throughAction H F ρ) (throughAction K F ρ) (e.hom.app F)
    (fun g => (e.hom.naturality (ρ g)).symm)
  inv := moduleMap n (throughKilled K n F hF) (throughKilled H n F hF)
    (throughAction K F ρ) (throughAction H F ρ) (e.inv.app F)
    (fun g => (e.inv.naturality (ρ g)).symm)
  hom_inv_id := by
    ext x
    exact congrArg (fun f : H.obj F ⟶ H.obj F => f.hom x) (e.hom_inv_id_app F)
  inv_hom_id := by
    ext x
    exact congrArg (fun f : K.obj F ⟶ K.obj F => f.hom x) (e.inv_hom_id_app F)

end WeilConjectures.CurveTrace.TorsionActions

namespace WeilConjectures.CurveTrace.TorsionActions

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (H : C ⥤ D) (K : D ⥤ Ab.{1}) [H.Additive] [K.Additive]
  (n : ℕ) (F : C) (hF : n • 𝟙 F = 0) {G : Type} [Monoid G] (ρ : G →* End F)

include hF in
theorem mapKilled : n • 𝟙 (H.obj F) = 0 := by
  rw [← H.map_id, ← Functor.map_nsmul, hF, Functor.map_zero]

/-- The action of `G` on `H.obj F` induced by an action on `F`, for an additive functor `H` between preadditive categories. -/
def mappedAction : G →* End (H.obj F) := (H.mapEnd F).comp ρ

/-- The module attached to `(H ⋙ K).obj F` is the module attached to `K` at `H.obj F`; the isomorphism is the identity. -/
def compositionIso : throughModule (H ⋙ K) n F hF ρ ≅
    throughModule K n (H.obj F) (mapKilled H n F hF) (mappedAction H F ρ) :=
  Iso.refl _

end WeilConjectures.CurveTrace.TorsionActions


