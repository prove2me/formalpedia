-- Prove2me | Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
-- name    : WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:29.78102+00:00
-- url     : https://prove2.me/theorems/f494bc75-c0f4-5990-9a3a-1ad298d3399a
-- title:
--   The group ring of the trivial group
-- statement:
--   `A n` $=\mathbb Z/n[1]$; `ringEquiv`: it is $\mathbb Z/n$; `scalarFunctor`: restriction of scalars, additive (instance), preserving projectivity; `scalarSemilinearEquiv`, `coefficientSemilinearEquiv`: the corresponding semilinear identifications.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_66.hex_aa.Def_WeilConjectures_CurveTrace_PerfectFiniteGroupModules
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The group ring of the trivial group -/

noncomputable section
set_option autoImplicit false
open CategoryTheory
namespace WeilConjectures.CurveTrace.TrivialGroupScalars
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ)
/-- The group ring of the trivial group over `ZMod n`. -/
abbrev A := MonoidAlgebra (ZMod n) PUnit

/-- The group ring of the trivial group is `ZMod n`. -/
def ringEquiv : A n ≃+* ZMod n := MonoidAlgebra.uniqueRingEquiv PUnit

local instance trivialScalarsForwardInvPair :
    RingHomInvPair (ringEquiv n).toRingHom (ringEquiv n).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (ringEquiv n)
local instance trivialScalarsBackwardInvPair :
    RingHomInvPair (ringEquiv n).symm.toRingHom (ringEquiv n).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (ringEquiv n)

/-- Restriction of scalars from the trivial group ring to `ZMod n`. -/
def scalarFunctor : ModuleCat.{1} (A n) ⥤ ModuleCat.{1} (ZMod n) :=
  ModuleCat.restrictScalars (ringEquiv n).symm.toRingHom

/-- Restriction of scalars is additive. Registered as an instance. -/
instance scalarFunctor_additive : (scalarFunctor n).Additive := by
  unfold scalarFunctor
  infer_instance

/-- A module over the trivial group ring and its restriction of scalars. -/
def scalarSemilinearEquiv (P : ModuleCat.{1} (A n)) :
    LinearEquiv (ringEquiv n).toRingHom (σ' := (ringEquiv n).symm.toRingHom) P ((scalarFunctor n).obj P) where
  toAddEquiv := AddEquiv.refl _
  map_smul' r x := by
    change r • x = (ringEquiv n).symm ((ringEquiv n) r) • x
    rw [RingEquiv.symm_apply_apply]

theorem scalar_projective (P : ModuleCat.{1} (A n)) [Module.Projective (A n) P] :
    Module.Projective (ZMod n) ((scalarFunctor n).obj P) :=
  Module.Projective.of_equiv (scalarSemilinearEquiv n P)

variable (B : Ab.{1}) (hB : n • 𝟙 B = 0) (ρ : PUnit →* End B)

/-- An `n`-torsion group and its trivial group-ring module. -/
def coefficientSemilinearEquiv :
    letI := TorsionActions.coefficientModule n B hB
    LinearEquiv (ringEquiv n).symm.toRingHom (σ' := (ringEquiv n).toRingHom) B
      (TorsionActions.moduleObject n B hB ρ) := by
  letI := TorsionActions.coefficientModule n B hB
  let r := TorsionActions.representation n B hB ρ
  exact
    { toAddEquiv := r.asModuleEquiv.symm.toAddEquiv
      map_smul' a x := by
        change r.asModuleEquiv.symm (a • x) = (ringEquiv n).symm a • r.asModuleEquiv.symm x
        rw [ringEquiv, MonoidAlgebra.uniqueRingEquiv_symm_apply]
        exact r.asModuleEquiv_symm_map_smul a x }

variable [NeZero n] [Finite B]

end WeilConjectures.CurveTrace.TrivialGroupScalars


