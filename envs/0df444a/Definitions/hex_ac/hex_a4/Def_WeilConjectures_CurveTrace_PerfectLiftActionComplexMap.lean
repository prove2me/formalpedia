-- Prove2me | Definitions.hex_ac.hex_a4.Def_WeilConjectures_CurveTrace_PerfectLiftActionComplexMap
-- name    : WeilConjectures_CurveTrace_PerfectLiftActionComplexMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:59.676031+00:00
-- url     : https://prove2.me/theorems/aca49786-988a-5453-95ee-56ae74031cf8
-- title:
--   Equivariant maps between complexes of n-torsion abelian groups with a monoid action, as maps of module complexes
-- statement:
--   Let $K,H$ be complexes of abelian groups killed by $n$ in each degree, with actions $\rho,\sigma$ of a monoid $G$ by chain endomorphisms, and $\varphi:K\to H$ an equivariant chain map. `liftComplexMap` is the induced map between the corresponding complexes of $\mathbb Z/n[G]$-modules (`liftComplex`, from the published file of torsion actions).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.RepresentationTheory.Intertwining
import Definitions.hex_57.hex_99.Def_WeilConjectures_CurveTrace_LiftActionComplex
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Equivariant maps between complexes of n-torsion abelian groups with a monoid action, as maps of module complexes -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.TorsionActions

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I : Type*} {c : ComplexShape I} (n : ℕ)
  {K H : HomologicalComplex Ab.{1} c}
  (hK : ∀ i, n • 𝟙 (K.X i) = 0) (hH : ∀ i, n • 𝟙 (H.X i) = 0)
  {G : Type} [Monoid G] (ρ : G →* End K) (σ : G →* End H)
  (φ : K ⟶ H) (hφ : ∀ g, φ ≫ σ g = ρ g ≫ φ)

/-- The map of complexes of `ℤ/n[G]`-modules induced by an equivariant chain map. -/
def liftComplexMap : liftComplex n K hK ρ ⟶ liftComplex n H hH σ where
  f i := moduleMap n (hK i) (hH i) (complexActionAt K ρ i) (complexActionAt H σ i)
    (φ.f i) (fun g => congrArg (fun a : K ⟶ H => a.f i) (hφ g))
  comm' i j _ := by
    ext x
    exact congrArg (fun a : K.X i ⟶ H.X j => a.hom x) (φ.comm i j)

end WeilConjectures.CurveTrace.TorsionActions


