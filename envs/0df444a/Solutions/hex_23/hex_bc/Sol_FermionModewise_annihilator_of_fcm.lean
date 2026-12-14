-- Prove2me | solution 1 for FermionModewise.annihilator_of_fcm
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:07.194114+00:00
-- url     : https://prove2.me/submissions/befd96c3-e200-4a87-b28c-024a9de6eb19

import Mathlib
import Definitions.hex_4c.hex_77.Def_FermionModewise_fcm

open Matrix FermionModewise
open scoped ComplexOrder

private lemma recover_two_point (z w d : ℂ) (hsum : z + w = 2 * d) (hw : w = star z) :
    z = d + Complex.I * (((1 / (2 * Complex.I)) * (z - w)).re : ℂ) := by
  rw [hw, Complex.star_def] at hsum ⊢
  have hr : (z.re : ℂ) = d := by
    rw [Complex.re_eq_add_conj, hsum, mul_div_cancel_left₀ _ two_ne_zero]
  rw [one_div, ← div_eq_inv_mul, ← Complex.im_eq_sub_conj, Complex.ofReal_re,
    ← hr, mul_comm Complex.I, Complex.re_add_im]

theorem solution {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    (γ : ν → Matrix ι ι ℂ) (hherm : ∀ α, (γ α)ᴴ = γ α)
    (hcliff : ∀ α β, γ α * γ β + γ β * γ α = (if α = β then (2 : ℂ) else 0) • (1 : Matrix ι ι ℂ))
    (ψ : ι → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (∀ α β, star ψ ⬝ᵥ ((γ α * γ β) *ᵥ ψ) =
        (if α = β then (1 : ℂ) else 0) + Complex.I * (fcm γ ψ α β : ℂ)) ∧
      ∀ x : ν → ℂ, (fcm γ ψ).map (fun r : ℝ => (r : ℂ)) *ᵥ x = Complex.I • x →
        (∑ α, x α • γ α) *ᵥ ψ = 0 := by
  have hinner (α β : ν) : star (γ α *ᵥ ψ) ⬝ᵥ (γ β *ᵥ ψ) =
      star ψ ⬝ᵥ ((γ α * γ β) *ᵥ ψ) := by
    rw [star_mulVec, hherm, ← dotProduct_mulVec, mulVec_mulVec]
  have htwo (α β : ν) : star ψ ⬝ᵥ ((γ α * γ β) *ᵥ ψ) =
      (if α = β then (1 : ℂ) else 0) + Complex.I * (fcm γ ψ α β : ℂ) := by
    rw [fcm, of_apply, sub_mulVec, dotProduct_sub]
    apply recover_two_point
    · rw [← dotProduct_add, ← add_mulVec, hcliff, smul_mulVec, one_mulVec,
        dotProduct_smul, hψ, smul_eq_mul, mul_one]
      split <;> simp
    · rw [← hinner, ← hinner]
      exact Matrix.star_dotProduct _ _
  refine ⟨htwo, ?_⟩
  intro x hx
  let A : Matrix ι ν ℂ := Matrix.of fun i α => (γ α *ᵥ ψ) i
  have hgram : Aᴴ * A = 1 + Complex.I • (fcm γ ψ).map (fun r : ℝ => (r : ℂ)) := by
    apply Matrix.ext
    intro α β
    change star (γ α *ᵥ ψ) ⬝ᵥ (γ β *ᵥ ψ) = _
    rw [hinner, htwo, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply]
  have hv : A *ᵥ x = 0 := by
    apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero A x).mp
    rw [hgram, add_mulVec, one_mulVec, smul_mulVec, hx, smul_smul, Complex.I_mul_I,
      neg_one_smul, add_neg_cancel]
  have hcol (α : ν) : Aᵀ α = γ α *ᵥ ψ := rfl
  rw [mulVec_eq_sum] at hv
  simpa only [sum_mulVec, smul_mulVec, op_smul_eq_smul, hcol] using hv
