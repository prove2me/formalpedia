-- Prove2me | Definitions.hex_2a.hex_fc.Def_BoundedExp_Defs
-- name    : BoundedExp_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:19:37.138356+00:00
-- url     : https://prove2.me/theorems/2afc355d-2382-5f03-a950-2b135cc974ea
-- title:
--   Bounded self-adjoint semigroup exponential
-- statement:
--   For a bounded self-adjoint continuous linear operator $A$ and a real time $\tau$, this defines the continuous-functional-calculus operator obtained from the scalar function $x \\mapsto e^{-\tau x}$. It concerns only bounded continuous linear operators; it is not a spectral-resolution constructor for an unbounded `LinearPMap` or a Wilson Yang-Mills Hamiltonian.
-- source:
--   Direct local development `results/yang-mills-spectral/SpectralFunctionalCalculus.lean`, boundedExp definition, exact source SHA-256 69138ab9e3d87c19e2b5e3f720bab7f28d4d63bfe94d826b11e05c83e099472c. No full upstream Git commit supplied.

import Mathlib

namespace YangMills.SpectralAudit

open scoped ContinuousFunctionalCalculus
open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H]

/-- The real scalar exponential used for the bounded self-adjoint CFC
semigroup.  No domain condition on vectors occurs because the generator is
bounded. -/
noncomputable def boundedExp (A : H →L[ℂ] H) (τ : ℝ) : H →L[ℂ] H :=
  cfc (fun x : ℝ => Real.exp (-τ * x)) A

/-- The CFC expression is the usual bounded operator exponential. -/
theorem boundedExp_eq_normedSpace_exp (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (τ : ℝ) :
    boundedExp A τ = NormedSpace.exp ((-τ) • A) := by
  change cfc (Real.exp <| (-τ) * ·) A = NormedSpace.exp ((-τ) • A)
  rw [cfc_comp_const_mul (-τ) Real.exp A (by fun_prop) hA]
  exact CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.all (-τ)).smul hA)

end YangMills.SpectralAudit


