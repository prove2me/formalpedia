-- Prove2me | Definitions.hex_b2.hex_49.Def_WeilConjectures_ProjectiveProper
-- name    : WeilConjectures_ProjectiveProper
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:52.483906+00:00
-- url     : https://prove2.me/theorems/b2491558-1615-59d8-84c1-bc1ed214c707
-- title:
--   Projective schemes over a field are proper
-- statement:
--   For a field $k$: the degree-$0$ part of $k[X_0,\dots,X_N]$ is $k$ (the structure map is surjective), and a $k$-scheme with a closed immersion into $\mathbb P^N_k$ over $k$ (the published `IsProjectiveOver k f`) is proper over $k$.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Projective schemes over a field are proper -/

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WeilConjectures
attribute [local instance] MvPolynomial.gradedAlgebra

section Proper

variable {k : Type} [Field k]

theorem surjective_algebraMap_grade_zero (N : ℕ) :
    Function.Surjective (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)) := by
  intro x
  have hx : (x : MvPolynomial (Fin (N + 1)) k) ∈ (1 : Submodule k _) := by
    rw [← MvPolynomial.homogeneousSubmodule_zero]
    exact x.2
  obtain ⟨y, hy⟩ := Submodule.mem_one.mp hx
  exact ⟨y, Subtype.ext hy⟩

theorem isProper_of_isProjectiveOver {X : Scheme} (f : X ⟶ Spec (.of k))
    (h : IsProjectiveOver k f) : IsProper f := by
  obtain ⟨N, i, hi, rfl⟩ := h
  have : IsFinite (Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)))) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.Finite.of_surjective _ (surjective_algebraMap_grade_zero N)
  have : Algebra.FiniteType (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)
      (MvPolynomial (Fin (N + 1)) k) :=
    haveI : IsScalarTower k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)
        (MvPolynomial (Fin (N + 1)) k) :=
      IsScalarTower.of_algebraMap_eq (R := k)
        (S := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)
        (A := MvPolynomial (Fin (N + 1)) k) fun _ ↦ rfl
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  unfold projectiveSpace.toSpec
  infer_instance

end Proper

end WeilConjectures


