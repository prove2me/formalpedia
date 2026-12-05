-- Prove2me | Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules
-- name    : WeilConjectures_CurveTrace_PerfectFinitePointModules
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:21.327279+00:00
-- url     : https://prove2.me/theorems/529109fa-daad-5238-9eb6-51c17f63b659
-- title:
--   Sections and stalks at a finite point as $\mathbb Z/n$-modules
-- statement:
--   For $g:Z\to\operatorname{Spec}K$ finite, $K$ algebraically closed, and $T$ killed by $n$: `finitePointSectionsModule`: global sections of $T$ as a $\mathbb Z/n$-module; `finitePointFibreModule`: the stalk at a $K$-point $t$ as a $\mathbb Z/n$-module.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections
import Definitions.hex_c9.hex_ba.Def_WeilConjectures_CurveTrace_PerfectPullbackGroupFibres

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections and stalks at a finite point as $\mathbb Z/n$-modules -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open scoped DirectSum
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] fibre_additive
variable (K : Type) [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (T : SmallEtaleAbelianSheaf Z)
  (n : ℕ) (hT : n • 𝟙 T = 0)

/-- Global sections of an `n`-torsion sheaf as a `ZMod n`-module. -/
def finitePointSectionsModule : ModuleCat.{1} (ZMod n) :=
  letI := TorsionActions.coefficientModule n ((CompactSupportModel.sectionsFunctor (X := Z)).obj T)
    (TorsionActions.throughKilled CompactSupportModel.sectionsFunctor n T hT)
  ModuleCat.of (ZMod n) (ToType ((CompactSupportModel.sectionsFunctor (X := Z)).obj T))

/-- The stalk at a point as a `ZMod n`-module. -/
def finitePointFibreModule (t : FibPt g (𝟙 (Spec (.of K)))) : ModuleCat.{1} (ZMod n) :=
  letI := TorsionActions.coefficientModule n ((sf (Scheme.pointSmallEtale t.val)).obj T)
    (TorsionActions.throughKilled (sf (Scheme.pointSmallEtale t.val)) n T hT)
  ModuleCat.of (ZMod n) (ToType ((sf (Scheme.pointSmallEtale t.val)).obj T))

end WeilConjectures.CurveTrace


