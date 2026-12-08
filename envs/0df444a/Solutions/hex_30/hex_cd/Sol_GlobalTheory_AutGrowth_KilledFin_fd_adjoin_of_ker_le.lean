-- Prove2me | solution 1 for GlobalTheory.AutGrowth.KilledFin.fd_adjoin_of_ker_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:41:37.05633+00:00
-- url     : https://prove2.me/submissions/134fc033-1914-42a7-baec-11ae812d8a81

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Complex.Basic

set_option autoImplicit false

theorem solution (M : Type) [AddCommGroup M] [Module ℂ M]
    (A : Type) [Ring A] [Algebra ℂ A]
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : A →ₐ[ℂ] Module.End ℂ M) (ev : A →ₗ[ℂ] V)
    (hev : FiniteDimensional ℂ (LinearMap.range ev))
    (hker : LinearMap.ker ev ≤ LinearMap.ker ρ.toLinearMap)
    (S : Set (Module.End ℂ M)) (hS : S ⊆ ρ.range) :
    FiniteDimensional ℂ (Algebra.adjoin ℂ S) := by
  letI := hev
  letI : FiniteDimensional ℂ (A ⧸ LinearMap.ker ev) :=
    FiniteDimensional.of_injective ev.quotKerEquivRange.toLinearMap
      ev.quotKerEquivRange.injective
  have hR : FiniteDimensional ℂ (LinearMap.range ρ.toLinearMap) := by
    rw [← (LinearMap.ker ev).range_liftQ ρ.toLinearMap hker]
    infer_instance
  letI := hR
  have hle : (Algebra.adjoin ℂ S).toSubmodule ≤ LinearMap.range ρ.toLinearMap :=
    Algebra.adjoin_le hS
  exact Submodule.finiteDimensional_of_le hle

#print axioms solution
