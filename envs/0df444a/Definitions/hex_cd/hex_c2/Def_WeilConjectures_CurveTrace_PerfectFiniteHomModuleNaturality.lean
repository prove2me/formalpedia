-- Prove2me | Definitions.hex_cd.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFiniteHomModuleNaturality
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomModuleNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:09:08.925476+00:00
-- url     : https://prove2.me/theorems/cdc2248c-95f1-5071-b3d6-c7e3f45bd306
-- title:
--   Equivariant homomorphisms out of a finite group-ring module, naturally
-- statement:
--   For $G$ finite and a finite $\mathbb Z/n[G]$-module $P$, `moduleHomNatIso`: the equivariant homomorphisms from $P$ into the action underlying a $\mathbb Z/n[G]$-module $N$ are naturally the $\mathbb Z/n[G]$-linear maps $P\to N$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.RepresentationTheory.Intertwining
import Definitions.hex_5a.hex_14.Def_WeilConjectures_CurveTrace_PerfectFiniteHomTorsion
import Definitions.hex_55.hex_1f.Def_WeilConjectures_CurveTrace_PerfectModuleHomFunctor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Equivariant homomorphisms out of a finite group-ring module, naturally -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) (G : Type) [Monoid G] [Finite G]
  (P : ModuleCat.{0} (MonoidAlgebra (ZMod n) G)) [Finite P]

/-- Equivariant homomorphisms from `P` as linear maps, naturally in the target module. -/
def moduleHomNatIso : moduleActionFunctor n G ⋙ functor (moduleAction n G P) ≅ moduleLinearHom P :=
  NatIso.ofComponents (fun N => (moduleHomEquiv n G P N).toAddCommGrpIso) (by
    intro N Q f
    apply AddCommGrpCat.ext
    intro x
    apply LinearMap.ext
    intro p
    exact equiv_map (moduleAction n G P) ((moduleActionFunctor n G).map f) x p)

variable (B C : Ab.{1}) (hB : n • 𝟙 B = 0) (hC : n • 𝟙 C = 0)
  (κ : G →* End B) (τ : G →* End C)
  (f : (⟨B, κ⟩ : Action Ab.{1} G) ⟶ (⟨C, τ⟩ : Action Ab.{1} G))

end WeilConjectures.CurveTrace.FiniteHom


