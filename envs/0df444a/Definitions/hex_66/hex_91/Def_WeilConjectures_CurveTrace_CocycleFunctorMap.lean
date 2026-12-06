-- Prove2me | Definitions.hex_66.hex_91.Def_WeilConjectures_CurveTrace_CocycleFunctorMap
-- name    : WeilConjectures_CurveTrace_CocycleFunctorMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:28:45.073281+00:00
-- url     : https://prove2.me/theorems/6691e4cb-570e-4200-8c6f-da78a537023b
-- title:
--   Image of a cocycle of the Hom complex under an additive functor
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an additive functor between preadditive categories, $K,L$ cochain complexes in $\mathcal C$ indexed by $\mathbb Z$, and $z$ a cocycle of degree $q$ in the Hom complex $\mathrm{Hom}^\bullet(K,L)$.
--
--   - $F(z)$, obtained by applying $F$ to every component, is a cocycle of degree $q$ in $\mathrm{Hom}^\bullet(F(K),F(L))$.
--   - Viewing a degree-$q$ cocycle as a morphism of complexes $K\to L[q]$, the morphism attached to $F(z)$ is the image under $F$ (applied to complexes, compatibly with shifts) of the morphism attached to $z$.
--
--   **Formalization Note.** Cocycles are Mathlib's `CochainComplex.HomComplex.Cocycle`, the identification with morphisms to the shift is `Cocycle.equivHomShift`, and the image of a shifted morphism is `ShiftedHom.map` along `F.mapHomologicalComplex`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Image of a cocycle of the Hom complex under an additive functor -/

noncomputable section
open CategoryTheory CochainComplex HomComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive] {K L : CochainComplex C ℤ} {q : ℤ} (z : Cocycle K L q)

/-- The cocycle of `HomComplex (F K) (F L)` obtained by applying the additive functor `F` to a cocycle of `HomComplex K L`. -/
def cocycleFunctorMap : Cocycle ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) q :=
  Cocycle.mk (z.1.map F) (q + 1) rfl (by
    rw [δ_map, z.δ_eq_zero, Cochain.map_zero])

theorem cocycleFunctorMap_shift :
    Cocycle.equivHomShift.symm (cocycleFunctorMap F z) =
      ShiftedHom.map (Cocycle.equivHomShift.symm z) (F.mapHomologicalComplex (ComplexShape.up ℤ)) := by
  ext i : 1
  simp [cocycleFunctorMap, Cocycle.equivHomShift_symm_apply, ShiftedHom.map,
    Cochain.rightShift_v, CochainComplex.shiftFunctorObjXIso]

end WeilConjectures.CurveTrace


