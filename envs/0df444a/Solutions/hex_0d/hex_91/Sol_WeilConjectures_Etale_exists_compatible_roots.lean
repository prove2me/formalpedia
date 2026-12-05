-- Prove2me | solution 1 for WeilConjectures.Etale.exists_compatible_roots
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:47.360239+00:00
-- url     : https://prove2.me/submissions/71c4b409-9a32-4de2-96e2-edb643928856

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Definitions.hex_85.hex_87.Def_WeilConjectures_Etale_CompatRoots

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_compatible_roots`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

namespace WeilConjectures.Etale

variable {K : Type*} [Field K] [IsAlgClosed K] {ℓ : ℕ} [hℓp : Fact ℓ.Prime]

variable (K) in

/-- Compatible systems of primitive ℓ-power roots of unity exist in an algebraically closed field -/
theorem _root_.solution (hℓ : (ℓ : K) ≠ 0) :
    ∃ ζ : ℕ → K, (∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1))) ∧ ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν := by
  have : NeZero (ℓ : K) := ⟨hℓ⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K ℓ
  let next : K → K := fun z ↦ (IsAlgClosed.exists_pow_nat_eq z hℓp.out.pos).choose
  have hnext : ∀ z, next z ^ ℓ = z := fun z ↦
    (IsAlgClosed.exists_pow_nat_eq z hℓp.out.pos).choose_spec
  let ζ : ℕ → K := fun ν ↦ next^[ν] ζ₀
  refine ⟨ζ, fun ν ↦ ?_, fun ν ↦ ?_⟩
  · induction ν with
    | zero => simpa [ζ] using hζ₀
    | succ ν ih =>
      apply isPrimitiveRoot_of_pow_eq ih
      change (next^[ν + 1] ζ₀) ^ ℓ = next^[ν] ζ₀
      rw [Function.iterate_succ_apply']
      exact hnext _
  · change (next^[ν + 1] ζ₀) ^ ℓ = next^[ν] ζ₀
    rw [Function.iterate_succ_apply']
    exact hnext _

end WeilConjectures.Etale

end
