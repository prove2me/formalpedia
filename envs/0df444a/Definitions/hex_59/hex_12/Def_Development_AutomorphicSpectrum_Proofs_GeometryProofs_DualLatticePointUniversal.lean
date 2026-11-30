-- Prove2me | Definitions.hex_59.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticePointUniversal
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticePointUniversal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:29:13.629312+00:00
-- url     : https://prove2.me/theorems/591229ea-3d9d-58fd-bee5-b1b0934eecdb
-- title:
--   Dual Lattice Point Universal
-- statement:
--   Definitions and structural lemmas for Dual Lattice Point Universal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualLatticePointUniversal.lean

import Mathlib
import Definitions.hex_2f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Theorems.hex_56.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_SqAdd_dualMap_fst
import Theorems.hex_1b.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_SqAdd_dualMap_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.LieEx GlobalTheory.CompanionTheory.Ar.BT.Tan
section Ring
variable {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
def iota : TrivSqZeroExt R V →+* DualNumber (TrivSqZeroExt R V) where
  toFun a := TrivSqZeroExt.inl (TrivSqZeroExt.inl a.fst) + TrivSqZeroExt.inr (TrivSqZeroExt.inr a.snd)
  map_one' := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_zero' := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_add' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp
  map_mul' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · refine TrivSqZeroExt.ext ?_ ?_ <;> simp [add_comm, mul_comm]
theorem iota_fst (a : TrivSqZeroExt R V) : (iota a).fst = TrivSqZeroExt.inl a.fst := by simp [iota]
theorem iota_snd (a : TrivSqZeroExt R V) : (iota a).snd = TrivSqZeroExt.inr a.snd := by simp [iota]
theorem dualMap_fst {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (a : DualNumber A) :
    (dualMap f a).fst = f a.fst := by
  simp [dualMap]
theorem dualMap_snd {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (a : DualNumber A) :
    (dualMap f a).snd = f a.snd := by
  simp [dualMap]
end Ring
section Mor
variable {S : Scheme.{0}} {R : Type} [CommRing R] (x : Spec (CommRingCat.of R) ⟶ S)
  (V : Type) [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
abbrev xB : Spec (CommRingCat.of (TrivSqZeroExt R V)) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap R (TrivSqZeroExt R V))) ≫ x
def cMor : epsAt (xB x V) ⟶ ob x V :=
  Over.homMk (Spec.map (CommRingCat.ofHom iota)) (by
    change Spec.map _ ≫ Spec.map _ ≫ x = Spec.map _ ≫ Spec.map _ ≫ x
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext r : 2
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [iota_fst, TrivSqZeroExt.algebraMap_eq_inl]
    · simp [iota_snd, TrivSqZeroExt.algebraMap_eq_inl])
def dMor : epsAt x ⟶ epsAt (xB x V) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (dualMap (TrivSqZeroExt.fstHom R R V).toRingHom))) (by
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ ≫ x = Spec.map _ ≫ x
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext r : 2
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [dualMap_fst, TrivSqZeroExt.algebraMap_eq_inl]
    · simp [dualMap_snd, TrivSqZeroExt.algebraMap_eq_inl])
end Mor
section Alg
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {L L' : Type} [AddCommGroup L] [Module R L]
  [AddCommGroup L'] [Module B L'] [Module R L'] [IsScalarTower R B L'] {β : L →ₗ[R] L'}
  {J : Type} [Fintype J] {e : J → L} {w : J → Module.Dual R L}
def extForm (hβ : IsBaseChange B β) (f : Module.Dual R L) : L' →ₗ[B] B :=
  hβ.lift (Algebra.linearMap R B ∘ₗ f)
end Alg
section Sq
variable {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
  {L L' : Type} [AddCommGroup L] [Module R L]
  [AddCommGroup L'] [Module (TrivSqZeroExt R V) L'] [Module R L'] [IsScalarTower R (TrivSqZeroExt R V) L']
  {β : L →ₗ[R] L'} {J : Type} [Fintype J] {e : J → L} {w : J → Module.Dual R L}
end Sq
section Grp
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {R : Type} [CommRing R]
  {x : Spec (CommRingCat.of R) ⟶ S} {L : Type} [AddCommGroup L] [Module R L]
variable {J : Type} [Fintype J]
def univ (M : LieModel G x L) (e : J → L) (w : J → Module.Dual R L) : ob x (Module.Dual R L) ⟶ G :=
  ∏ k, hom x (LinearMap.toSpanSingleton R (Module.Dual R L) (w k)) ≫ M.pt (e k)
variable {V : Type} [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
variable {L' : Type} [AddCommGroup L'] [Module (TrivSqZeroExt R V) L'] [Module R L']
  [IsScalarTower R (TrivSqZeroExt R V) L'] {β : L →ₗ[R] L'}
end Grp
end GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ


