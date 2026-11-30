-- Prove2me | Definitions.hex_2c.hex_1d.Def_Carlson_Associated_LinearDependence
-- name    : Carlson_Associated_LinearDependence
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T00:12:00.046103+00:00
-- url     : https://prove2.me/theorems/2c1dbee0-a2a3-4b7a-b7c2-9e73099e3dc8
-- title:
--   Linear Dependence
-- statement:
--   Definitions and structural lemmas for Linear Dependence, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/Associated/LinearDependence.lean

module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.FiniteType
set_option autoImplicit true
@[expose] public section
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
def denominatorClosure {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] (P : Submodule A M) : Submodule A M where
  carrier := {v | ∃ d : A, d ≠ 0 ∧ d • v ∈ P}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro v w ⟨d, hd, hv⟩ ⟨e, he, hw⟩
    refine ⟨d * e, mul_ne_zero hd he, ?_⟩
    have h := P.add_mem (P.smul_mem e hv) (P.smul_mem d hw)
    rw [smul_comm e d v] at h
    simpa only [smul_add, mul_smul] using h
  smul_mem' := by
    rintro c v ⟨d, hd, hv⟩
    refine ⟨d, hd, ?_⟩
    rw [smul_comm d c v]
    exact P.smul_mem c hv
end DirichletTransform


