-- Prove2me | solution 1 for OAI.PiExponent.LogarithmicJetIdeals.finite_family_linear_functional_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-14T07:15:39.014593+00:00
-- url     : https://prove2.me/submissions/a1adf88e-f456-4b55-acc9-c89644efb39d

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Theorems.hex_32.hex_89.Thm_OAI_PiExponent_LogarithmicJetIdeals_finite_family_linear_functional_interpolation_over_field

theorem solution
    {ι V : Type} [Fintype ι] [AddCommMonoid V] [Module ℂ V]
    (L : ι → V →ₗ[ℂ] ℂ)
    (hL : LinearIndependent ℂ L)
    (values : ι → ℂ) :
    ∃ v : V, ∀ i, L i v = values i := by
  exact OAI.PiExponent.LogarithmicJetIdeals.finite_family_linear_functional_interpolation_over_field L hL values