-- Prove2me | Definitions.hex_81.hex_38.Def_WeilConjectures_CurveTrace_PerfectGroupRingOpposite
-- name    : WeilConjectures_CurveTrace_PerfectGroupRingOpposite
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:51.527902+00:00
-- url     : https://prove2.me/theorems/81385fba-3e65-594f-b8e5-8c5c1ffe0b1e
-- title:
--   The opposite of a group algebra and right modules as left modules through the antipode
-- statement:
--   Let $R$ be a commutative ring and $G$ a group.
--   - `antipode`: the ring isomorphism $R[G]^{\mathrm{op}}\cong R[G]$, $g\mapsto g^{-1}$ (computed on basis elements and on scalars).
--   - `rightFunctor`: restriction of scalars along it, turning a left $R[G]$-module $P$ into a left $R[G]^{\mathrm{op}}$-module (a right $R[G]$-module on which $g$ acts by $g^{-1}$); `rightEquiv` is the identity of underlying groups as a semilinear equivalence.
--   - Projectivity and finiteness of $P$ are preserved.
-- source:
--   Auxiliary material of this formalization (representation theory), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.Ring.Equiv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The opposite of a group algebra and right modules as left modules through the antipode -/

noncomputable section
open CategoryTheory MulOpposite

namespace WeilConjectures.CurveTrace.GroupRingOpposite

attribute [local instance] RingHomInvPair.of_ringEquiv

variable (R : Type) [CommRing R] (G : Type) [Group G]

/-- The ring isomorphism `R[G]ᵐᵒᵖ ≃ R[G]`, `g ↦ g⁻¹`. -/
def antipode : (MonoidAlgebra R G)ᵐᵒᵖ ≃+* MonoidAlgebra R G :=
  (MonoidAlgebra.opRingEquiv : (MonoidAlgebra R G)ᵐᵒᵖ ≃+* MonoidAlgebra Rᵐᵒᵖ Gᵐᵒᵖ).trans
    ((MonoidAlgebra.mapRingEquiv Gᵐᵒᵖ (RingEquiv.toOpposite R).symm).trans
      (MonoidAlgebra.mapDomainRingEquiv R (MulEquiv.inv' G).symm))

@[simp] theorem antipode_single (g : G) (r : R) :
    antipode R G (op (MonoidAlgebra.single g r)) = MonoidAlgebra.single g⁻¹ r := by
  simp [antipode, MonoidAlgebra.opRingEquiv_single, MonoidAlgebra.mapRingEquiv_single,
    MonoidAlgebra.mapDomainRingEquiv_single, MulEquiv.inv']

@[simp] theorem antipode_algebraMap (r : R) :
    antipode R G (algebraMap R (MonoidAlgebra R G)ᵐᵒᵖ r) = algebraMap R (MonoidAlgebra R G) r := by
  change antipode R G (op (MonoidAlgebra.single 1 r)) = MonoidAlgebra.single 1 r
  rw [antipode_single, inv_one]

/-- Restriction of scalars along the antipode: left `R[G]`-modules as `R[G]ᵐᵒᵖ`-modules. -/
abbrev rightFunctor : ModuleCat.{1} (MonoidAlgebra R G) ⥤ ModuleCat.{1} (MonoidAlgebra R G)ᵐᵒᵖ :=
  ModuleCat.restrictScalars (antipode R G).toRingHom

variable (P : ModuleCat.{1} (MonoidAlgebra R G))

local instance perfectGroupRingOppositeRingHomInvPairSymm : RingHomInvPair (antipode R G).symm.toRingHom (antipode R G).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (antipode R G)

local instance perfectGroupRingOppositeRingHomInvPair : RingHomInvPair (antipode R G).toRingHom (antipode R G).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (antipode R G)

/-- The identity of a module, as a semilinear equivalence with its image under `rightFunctor`. -/
def rightEquiv : LinearEquiv (antipode R G).symm.toRingHom
    (σ' := (antipode R G).toRingHom) P ((rightFunctor R G).obj P) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    change a • x = antipode R G ((antipode R G).symm a) • x
    rw [(antipode R G).apply_symm_apply]

theorem projective_right [Module.Projective (MonoidAlgebra R G) P] :
    Module.Projective (MonoidAlgebra R G)ᵐᵒᵖ ((rightFunctor R G).obj P) :=
  Module.Projective.of_equiv (rightEquiv R G P)

theorem finite_right [Finite P] : Finite ((rightFunctor R G).obj P) :=
  Finite.of_equiv P (rightEquiv R G P).toEquiv

end WeilConjectures.CurveTrace.GroupRingOpposite


