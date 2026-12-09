-- Prove2me | solution 1 for DiazModulus.two_mul_finrank_isotropic_le_of_trace_form_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:30:43.761035+00:00
-- url     : https://prove2.me/submissions/97dfbcd9-7ce0-4b9e-beef-6b85a607b0ba

import Mathlib

open Polynomial

namespace DiazModulus

/-- Local copy of the orthogonality count (`finrank_add_finrank_le_of_trace_form_orthogonal`) used for the isotropic bound. -/
theorem two_mul_finrank_isotropic_le_of_trace_form_nondegenerate_aux_orth {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
    [FiniteDimensional k A] (ψ₀ : A →ₗ[k] k)
    (hψ₀ : ∀ x : A, (∀ y : A, ψ₀ (x * y) = 0) → x = 0) (I J : Submodule k A)
    (hIJ : ∀ x ∈ I, ∀ y ∈ J, ψ₀ (x * y) = 0) :
    Module.finrank k I + Module.finrank k J ≤ Module.finrank k A := by
  let Φ : A →ₗ[k] Module.Dual k A := (LinearMap.mul k A).compr₂ ψ₀
  have hΦ : ∀ x y, Φ x y = ψ₀ (x * y) := fun x y => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    apply hψ₀ x
    intro y
    rw [← hΦ, LinearMap.mem_ker.mp hx, LinearMap.zero_apply]
  have hle : J.map Φ ≤ I.dualAnnihilator := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    rw [hΦ, mul_comm]
    exact hIJ x hx y hy
  have h1 : Module.finrank k J = Module.finrank k (J.map Φ) :=
    (Submodule.equivMapOfInjective Φ hinj J).finrank_eq
  have h2 := Submodule.finrank_mono hle
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq I
  omega

/-- An isotropic subspace of a nondegenerate trace form `(x, y) ↦ ψ₀(xy)` has dimension
`≤ dim A / 2` (Step 3, third bullet). -/
theorem two_mul_finrank_isotropic_le_of_trace_form_nondegenerate {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (ψ₀ : A →ₗ[k] k)
    (hψ₀ : ∀ x : A, (∀ y : A, ψ₀ (x * y) = 0) → x = 0) (S : Submodule k A) (hS : ∀ s ∈ S * S, ψ₀ s = 0) :
    2 * Module.finrank k S ≤ Module.finrank k A := by
  have := two_mul_finrank_isotropic_le_of_trace_form_nondegenerate_aux_orth ψ₀ hψ₀ S S
    (fun x hx y hy => hS _ (Submodule.mul_mem_mul hx hy))
  omega

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (ψ₀ : A →ₗ[k] k)
    (hψ₀ : ∀ x : A, (∀ y : A, ψ₀ (x * y) = 0) → x = 0) (S : Submodule k A) (hS : ∀ s ∈ S * S, ψ₀ s = 0) :
    2 * Module.finrank k S ≤ Module.finrank k A :=
  DiazModulus.two_mul_finrank_isotropic_le_of_trace_form_nondegenerate ψ₀ hψ₀ S hS
