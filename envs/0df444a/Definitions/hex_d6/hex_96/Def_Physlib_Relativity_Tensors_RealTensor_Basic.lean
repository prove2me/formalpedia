-- Prove2me | Definitions.hex_d6.hex_96.Def_Physlib_Relativity_Tensors_RealTensor_Basic
-- name    : Physlib_Relativity_Tensors_RealTensor_Basic
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:38:00.424179+00:00
-- url     : https://prove2.me/theorems/d6969f80-68f9-525f-a9ad-24b794d09605
-- title:
--   Real Lorentz tensor species
-- statement:
--   The tensor species formed from real Lorentz representations and their index colors, contraction pairings, and bases.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/Tensors/RealTensor/Basic.lean#L1-L261

import Definitions.hex_67.hex_b6.Def_Physlib_Mathematics_KroneckerDelta_Basic
import Definitions.hex_2d.hex_58.Def_Physlib_Relativity_LorentzGroup_Basic
import Definitions.hex_1f.hex_93.Def_Physlib_Relativity_MinkowskiMatrix
import Definitions.hex_63.hex_d7.Def_Physlib_Relativity_PauliMatrices_Basic
import Definitions.hex_10.hex_92.Def_Physlib_Relativity_PauliMatrices_SelfAdjoint
import Definitions.hex_1b.hex_08.Def_Physlib_Relativity_Tensors_Basic
import Definitions.hex_9a.hex_96.Def_Physlib_Relativity_Tensors_ComponentIdx_Basic
import Definitions.hex_cc.hex_8a.Def_Physlib_Relativity_Tensors_ComponentIdx_Contraction
import Definitions.hex_56.hex_ae.Def_Physlib_Relativity_Tensors_ComponentIdx_Product
import Definitions.hex_f1.hex_82.Def_Physlib_Relativity_Tensors_ComponentIdx_Single
import Definitions.hex_b4.hex_c7.Def_Physlib_Relativity_Tensors_Constructors
import Definitions.hex_9c.hex_21.Def_Physlib_Relativity_Tensors_Contraction_Basic
import Definitions.hex_2f.hex_e6.Def_Physlib_Relativity_Tensors_Contraction_Basis
import Definitions.hex_26.hex_42.Def_Physlib_Relativity_Tensors_Contraction_Pure
import Definitions.hex_bc.hex_e9.Def_Physlib_Relativity_Tensors_Contraction_SuccSuccAbove
import Definitions.hex_a0.hex_70.Def_Physlib_Relativity_Tensors_MetricTensor
import Definitions.hex_47.hex_88.Def_Physlib_Relativity_Tensors_Product
import Definitions.hex_73.hex_3b.Def_Physlib_Relativity_Tensors_RealTensor_Matrix_Pre
import Definitions.hex_18.hex_8d.Def_Physlib_Relativity_Tensors_RealTensor_Metrics_Pre
import Definitions.hex_a8.hex_79.Def_Physlib_Relativity_Tensors_RealTensor_Units_Pre
import Definitions.hex_0d.hex_83.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Basic
import Definitions.hex_9f.hex_89.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Contraction
import Definitions.hex_80.hex_2d.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Modules
import Definitions.hex_6d.hex_d7.Def_Physlib_Relativity_Tensors_Reindexing
import Definitions.hex_f1.hex_c0.Def_Physlib_Relativity_Tensors_TensorSpecies_Basic
import Definitions.hex_ea.hex_66.Def_Physlib_Relativity_Tensors_TensorSpecies_DualBasis
import Definitions.hex_b5.hex_2f.Def_Physlib_Relativity_Tensors_Tensorial
import Lean.Elab.Command
import Lean.Exception
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Tactic.Cases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!

## Real Lorentz tensors

Within this directory `Pre` is used to denote that the definitions are preliminary and
which are used to define `realLorentzTensor`.

-/

@[expose] public section

open Matrix

open MatrixGroups

open TensorProduct

namespace realLorentzTensor

set_option backward.isDefEq.respectTransparency false in
/-- The colors associated with real representations of O(1, 3) of interest to physics. -/
inductive Color
  /-- The color associated with contravariant Lorentz vectors. -/
  | up : Color
  /-- The color associated with covariant Lorentz vectors. -/
  | down : Color
deriving Fintype

/-- Color for real Lorentz tensors is decidable. -/
instance : DecidableEq Color := fun x y =>
  match x, y with
  | Color.up, Color.up => isTrue rfl
  | Color.down, Color.down => isTrue rfl
  /- The false -/
  | Color.up, Color.down => isFalse fun h => Color.noConfusion h
  | Color.down, Color.up => isFalse fun h => Color.noConfusion h

/-- The modules associated with each of the different types of real Lorentz vector space. -/
abbrev modules (d : ℕ) : Color → Type
  | Color.up => Lorentz.ContrMod d
  | Color.down => Lorentz.CoMod d

instance modulesAddCommGroup (d : ℕ) : ∀ c, AddCommGroup (modules d c)
  | Color.up => inferInstance
  | Color.down => inferInstance

instance modulesModule (d : ℕ) : ∀ c, Module ℝ (modules d c)
  | Color.up => inferInstance
  | Color.down => inferInstance

end realLorentzTensor

noncomputable section

open realLorentzTensor in
/-- The tensor structure for real Lorentz tensors. -/
def realLorentzTensor (d : ℕ := 3) : TensorSpecies
    ℝ realLorentzTensor.Color (LorentzGroup d)
    (fun | Color.up => Lorentz.ContrMod d | Color.down => Lorentz.CoMod d)
    (fun _ => Fin 1 ⊕ Fin d)
    (fun | Color.up => Lorentz.ContrMod.rep | Color.down => Lorentz.CoMod.rep)
    (fun | Color.up => Lorentz.contrBasis d | Color.down => Lorentz.coBasis d) where
  τ := fun c =>
    match c with
    | Color.up => Color.down
    | Color.down => Color.up
  τ_involution c := by
    match c with
    | Color.up => rfl
    | Color.down => rfl
  contr := fun c =>
    match c with
    | Color.up => Lorentz.ContrMod.contr
    | Color.down => Lorentz.CoMod.contr
  unit := fun c =>
    match c with
    | Color.up => Lorentz.ContrMod.unit d
    | Color.down => Lorentz.CoMod.unit d
  contr_tmul_symm := fun c =>
    match c with
    | Color.up => Lorentz.ContrMod.contr_tmul_symm
    | Color.down => Lorentz.CoMod.contr_tmul_symm
  contr_unit := fun c =>
    match c with
    | Color.up => Lorentz.ContrMod.contr_unit
    | Color.down => Lorentz.CoMod.contr_unit
  unit_symm := fun c =>
    match c with
    | Color.up => Lorentz.ContrMod.unit_symm
    | Color.down => Lorentz.CoMod.unit_symm

namespace realLorentzTensor

/-- The Minkowski metric of the real Lorentz tensors, on both vector colors. -/
instance instWithMetric (d : ℕ) : (realLorentzTensor d).WithMetric where
  metric := fun c =>
    match c with
    | Color.up => Lorentz.ContrMod.metric d
    | Color.down => Lorentz.CoMod.metric d
  contr_metric := fun c =>
    match c with
    | Color.up => Lorentz.ContrMod.contr_metric
    | Color.down => Lorentz.CoMod.contr_metric

set_option quotPrecheck false in
/-- Notation for a real Lorentz tensor. -/
scoped[realLorentzTensor] notation "ℝT(" d "," c ")" =>
  (realLorentzTensor d).Tensor c

/-!

## Basis and discrete functor objects

These re-express fields of `realLorentzTensor d` in terms of `Lorentz` data.

-/

/-!

## Simplifying τ

-/

/-!

## Contractions and to Field

-/

attribute [-simp] Fintype.sum_sum_type

open TensorSpecies Tensor

variable {d : ℕ}

/-- At every real Lorentz color, the bases at the color and its dual are dual bases, with
labels matched by the identity. -/
lemma isContrDualMatching_refl (c : realLorentzTensor.Color) :
    IsContrDualMatching (realLorentzTensor d) c (Equiv.refl _) := by
  intro x₁ x₂
  cases c
  · exact Lorentz.ContrMod.contr_basis x₁ x₂
  · exact Lorentz.CoMod.contr_basis x₁ x₂

/-- Real Lorentz tensors have dual bases under contraction, with the identity matching. -/
instance : HasContrDualBases (realLorentzTensor d) where
  exists_matching c := ⟨_, isContrDualMatching_refl c⟩

/-- The dual-label matching of real Lorentz tensors is the identity. -/
@[simp]
lemma contrDualIdxEquiv_eq_refl (c : realLorentzTensor.Color) :
    HasContrDualBases.contrDualIdxEquiv (realLorentzTensor d) c = Equiv.refl _ :=
  HasContrDualBases.contrDualIdxEquiv_eq_of_isContrDualMatching (isContrDualMatching_refl c)

open ComponentIdx in
lemma contrT_basis_repr_apply_eq_fin {n d: ℕ} {c : Fin (n + 1 + 1) → realLorentzTensor.Color}
    {i j : Fin (n + 1 + 1)}
    {h : i ≠ j ∧ (realLorentzTensor d).τ (c i) = c j}
    (t : ℝT(d,c)) (b : ComponentIdx (c ∘ Fin.succSuccAbove i j)) :
    (basis (c ∘ Fin.succSuccAbove i j)).repr (contrT n i j h t) b =
    ∑ (x : Fin 1 ⊕ Fin d), ((basis c).repr t
    (DropPairSection.ofFinEquiv h.1 b ⟨x, x⟩)) := by
  rw [contrT_basis_repr_apply_eq_sum_dual, contrDualIdxEquiv_eq_refl]
  rfl

end realLorentzTensor

end


