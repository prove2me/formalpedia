-- Prove2me | Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
-- name    : NRR_OddSphereDegree_Monodromy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:48:13.473149+00:00
-- url     : https://prove2.me/theorems/b9174731-b4ae-5f06-8c25-3a4795bd45ff
-- title:
--   Monodromy
-- statement:
--   Definitions and structural lemmas for Monodromy, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_c4.hex_d6.Thm_SphereOddDegree_inducedOnRP_comm
import Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
import Theorems.hex_46.hex_6b.Thm_SphereOddDegree_mem_proj_fiber
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
import Theorems.hex_77.hex_d2.Thm_SphereOddDegree_proj_isCoveringMap
attribute [local ext] SphereOddDegree.RP.hom_ext
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.inducedOnRP_proj
attribute [local simp] SphereOddDegree.mem_proj_fiber
attribute [local simp] SphereOddDegree.proj_antipodal
attribute [local simp] SphereOddDegree.proj_apply


set_option autoImplicit true
noncomputable section
namespace SphereOddDegree
open CategoryTheory unitInterval
def projMonodromy (n : ℕ) {x y : RP n} (γ : Path.Homotopic.Quotient x y) :
    (proj n ⁻¹' {x}) → (proj n ⁻¹' {y}) :=
  (proj_isCoveringMap n).monodromy γ
theorem projMonodromy_bijective (n : ℕ) {x y : RP n} (γ : Path.Homotopic.Quotient x y) :
    (projMonodromy n γ).Bijective :=
  (proj_isCoveringMap n).monodromy_bijective γ
def projMonodromyFunctor (n : ℕ) :
    FundamentalGroupoid (RP n) ⥤ Type _ :=
  (proj_isCoveringMap n).monodromyFunctor
theorem projMonodromy_refl (n : ℕ) (x : RP n) :
    projMonodromy n (Path.Homotopic.Quotient.refl x) = id :=
  (proj_isCoveringMap n).monodromy_refl
@[simp] theorem projMonodromy_refl_apply (n : ℕ) (x : RP n) (e : proj n ⁻¹' {x}) :
    projMonodromy n (Path.Homotopic.Quotient.refl x) e = e :=
  congrFun (projMonodromy_refl n x) e
theorem projMonodromy_trans_apply (n : ℕ) {x y z : RP n}
    (γ : Path.Homotopic.Quotient x y) (γ' : Path.Homotopic.Quotient y z)
    (e : proj n ⁻¹' {x}) :
    projMonodromy n (γ.trans γ') e = projMonodromy n γ' (projMonodromy n γ e) :=
  (proj_isCoveringMap n).monodromy_trans_apply γ γ' e
def projMonodromyPerm (n : ℕ) {x : RP n} (γ : Path.Homotopic.Quotient x x) :
    Equiv.Perm (proj n ⁻¹' {x}) :=
  Equiv.ofBijective _ (projMonodromy_bijective n γ)
@[simp] theorem projMonodromyPerm_apply (n : ℕ) {x : RP n}
    (γ : Path.Homotopic.Quotient x x) (e : proj n ⁻¹' {x}) :
    projMonodromyPerm n γ e = projMonodromy n γ e := rfl
@[simp] theorem projMonodromyPerm_refl (n : ℕ) (x : RP n) :
    projMonodromyPerm n (Path.Homotopic.Quotient.refl x) = 1 := by
  ext e
  simp [projMonodromyPerm]
theorem projMonodromyPerm_trans (n : ℕ) {x : RP n}
    (γ γ' : Path.Homotopic.Quotient x x) :
    projMonodromyPerm n (γ.trans γ') = projMonodromyPerm n γ' * projMonodromyPerm n γ := by
  ext e
  simp [projMonodromyPerm, Equiv.Perm.mul_apply, projMonodromy_trans_apply]
section PathLift
variable (n : ℕ) (γ : C(unitInterval, RP n)) (e : Sphere n) (h : γ 0 = proj n e)
def projLiftPath : C(unitInterval, Sphere n) :=
  (proj_isCoveringMap n).liftPath γ e h
end PathLift
def projMonodromyEquiv (n : ℕ) {x y : RP n} (γ : Path.Homotopic.Quotient x y) :
    (proj n ⁻¹' {x}) ≃ (proj n ⁻¹' {y}) :=
  Equiv.ofBijective _ (projMonodromy_bijective n γ)
def projMonodromyHom (n : ℕ) (x : RP n) :
    FundamentalGroup (RP n) x →* Equiv.Perm (proj n ⁻¹' {x}) where
  toFun a := projMonodromyPerm n (FundamentalGroup.toPath a)
  map_one' := projMonodromyPerm_refl n x
  map_mul' a b :=
    projMonodromyPerm_trans n (FundamentalGroup.toPath b) (FundamentalGroup.toPath a)
@[instance_reducible]
def projMonodromyMulAction (n : ℕ) (x : RP n) :
    MulAction (FundamentalGroup (RP n) x) (proj n ⁻¹' {x}) :=
  MulAction.compHom _ (projMonodromyHom n x)
def inducedOnRPFiberMap (n : ℕ) (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    {q : RP n} (e : proj n ⁻¹' {q}) : proj n ⁻¹' {inducedOnRP f hf q} :=
  ⟨f e.1, by
    have he : proj n e.1 = q := e.2
    show proj n (f e.1) = inducedOnRP f hf q
    rw [← inducedOnRP_comm f hf e.1, he]⟩
end SphereOddDegree


