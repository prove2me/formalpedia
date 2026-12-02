-- Prove2me | Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
-- name    : GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T09:37:36.283511+00:00
-- url     : https://prove2.me/theorems/1bd162c3-e248-5a50-9a42-89fa54ede5f5
-- title:
--   Scalar
-- statement:
--   Definitions and structural lemmas for Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/Scalar.lean

import Mathlib
import Definitions.hex_4e.hex_00.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKTensor
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic
namespace UnitaryAdmissible
open Module Set GKTensor
attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {h : IsExpLieAlgebra G 𝔤} {K : Subgroup G}
section Scalar
variable [CompactSpace K] {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L] [TotallyDisconnectedSpace L] {V : Type*} [AddCommGroup V]
  [Module ℂ V]
end Scalar
section Casimir
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι]
noncomputable def casimirOp (M : h.GKModule K V) (b : Module.Basis ι ℝ h.lieSubalgebra) (ε : ι → ℝ) :
    Module.End ℂ V :=
  ∑ i, ε i • (M.ρ (b i) * M.ρ (b i))
end Casimir
section KType
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
def toSub (M : h.GKModule K V) (m : Submodule (MonoidAlgebra ℂ K) M.σ.asModule) :
    Submodule ℂ V where
  carrier := {v | M.σ.asModuleEquiv.symm v ∈ m}
  add_mem' {x y} hx hy := by
    show M.σ.asModuleEquiv.symm (x + y) ∈ m
    rw [map_add]
    exact m.add_mem hx hy
  zero_mem' := by
    show M.σ.asModuleEquiv.symm 0 ∈ m
    rw [map_zero]
    exact m.zero_mem
  smul_mem' c x hx := by
    show M.σ.asModuleEquiv.symm (c • x) ∈ m
    rw [Representation.asModuleEquiv_symm_map_smul]
    exact m.smul_mem _ hx
def ofStable (M : h.GKModule K V) (O : Submodule ℂ V) (hO : ∀ k, ∀ v ∈ O, M.σ k v ∈ O) :
    Submodule (MonoidAlgebra ℂ K) M.σ.asModule where
  carrier := {x | M.σ.asModuleEquiv x ∈ O}
  add_mem' {x y} hx hy := by
    show M.σ.asModuleEquiv (x + y) ∈ O
    rw [map_add]
    exact O.add_mem hx hy
  zero_mem' := by
    show M.σ.asModuleEquiv 0 ∈ O
    rw [map_zero]
    exact O.zero_mem
  smul_mem' a x hx := by
    induction a using MonoidAlgebra.induction_on with
    | of k =>
      show M.σ.asModuleEquiv (MonoidAlgebra.of ℂ K k • x) ∈ O
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
      exact hO k _ hx
    | add a b ha hb =>
      rw [add_smul]
      show M.σ.asModuleEquiv (a • x + b • x) ∈ O
      rw [map_add]
      exact O.add_mem ha hb
    | smul r a ha =>
      rw [smul_assoc]
      show M.σ.asModuleEquiv (r • (a • x)) ∈ O
      rw [map_smul]
      exact O.smul_mem r ha
end KType
end UnitaryAdmissible
end GroundTheory.Automorphic


