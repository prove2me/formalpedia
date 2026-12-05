-- Prove2me | Definitions.hex_57.hex_99.Def_WeilConjectures_CurveTrace_LiftActionComplex
-- name    : WeilConjectures_CurveTrace_LiftActionComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T20:59:55.176047+00:00
-- url     : https://prove2.me/theorems/5799a09e-a938-4c64-b67e-03f31723cc77
-- title:
--   A complex of abelian groups killed by $n$ with a monoid action, as a complex of $(\mathbb Z/n)[G]$-modules
-- statement:
--   Let $K$ be a homological complex of abelian groups (values in `Ab.{1}`, any complex shape) with $n\cdot\mathrm{id}_{K^i}=0$ for all $i$, and $\rho:G\to\mathrm{End}(K)$ an action of a monoid $G$ (in `Type`) by endomorphisms of complexes.
--
--   - The induced action of $G$ on each term $K^i$.
--   - The complex of $(\mathbb Z/n)[G]$-modules with terms the modules attached to $(K^i,\rho)$ (as in `TorsionActionModules`) and the same differentials.
--   - An isomorphism between its underlying complex of abelian groups and $K$.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.RepresentationTheory.Intertwining
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A complex of abelian groups killed by $n$ with a monoid action, as a complex of $(\mathbb Z/n)[G]$-modules -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.TorsionActions

set_option backward.isDefEq.respectTransparency false

variable {I : Type*} {c : ComplexShape I} (n : ℕ) (K : HomologicalComplex Ab.{1} c)
  (hK : ∀ i, n • 𝟙 (K.X i) = 0) {G : Type} [Monoid G] (ρ : G →* End K)

/-- The action of `G` on the term `K.X i` induced by an action on the complex `K`. -/
def complexActionAt (i : I) : G →* End (K.X i) :=
  ((HomologicalComplex.eval Ab.{1} c i).mapEnd K).comp ρ

/-- The complex of `MonoidAlgebra (ZMod n) G`-modules attached to a complex of abelian groups killed by `n` with an action of `G`. -/
def liftComplex : HomologicalComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) c where
  X i := moduleObject n (K.X i) (hK i) (complexActionAt K ρ i)
  d i j := moduleMap n (hK i) (hK j) (complexActionAt K ρ i) (complexActionAt K ρ j)
    (K.d i j) (fun g => ((ρ g).comm i j).symm)
  shape i j h := by
    ext x
    exact congrArg (fun f : K.X i ⟶ K.X j => f.hom x) (K.shape i j h)
  d_comp_d' i j k _ _ := by
    ext x
    exact congrArg (fun f : K.X i ⟶ K.X k => f.hom x) (K.d_comp_d i j k)

/-- The underlying complex of abelian groups of `liftComplex n K hK ρ` is isomorphic to `K`. -/
def forgetLiftComplexIso :
    (((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex c).obj
      (liftComplex n K hK ρ)) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun i =>
    letI := coefficientModule n (K.X i) (hK i)
    (representation n (K.X i) (hK i) (complexActionAt K ρ i)).asModuleEquiv.toAddEquiv.toAddCommGrpIso)
    (by intro i j _; ext x; rfl)

end WeilConjectures.CurveTrace.TorsionActions


