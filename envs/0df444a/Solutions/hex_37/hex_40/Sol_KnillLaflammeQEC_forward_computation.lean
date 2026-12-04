-- Prove2me | solution 1 for KnillLaflammeQEC.forward_computation
-- status  : ACCEPTED   (prove)
-- author  : @utkuokur
-- created : 2026-12-04T19:04:29.375787+00:00
-- url     : https://prove2.me/submissions/7bd682e4-dcf4-45a2-936c-859b66bdba66

import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_68.hex_26.Def_KnillLaflammeQEC_IsCorrecting
import Theorems.hex_7a.hex_e7.Thm_KnillLaflammeQEC_theorem_3_1

set_option autoImplicit false

open QAlgorithms
open scoped Matrix ComplexConjugate

namespace KnillLaflammeQEC.AuxFwd

variable {ι : Type*} [Fintype ι]

theorem add_act (M N : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (M + N) x = act M x + act N x := by
  simp [act, Matrix.add_mulVec]

theorem zero_act (x : EuclideanSpace ℂ ι) : act (0 : Matrix ι ι ℂ) x = 0 := by
  simp [act]

theorem act_mul (M N : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (M * N) x = act M (act N x) := by
  simp [act, Matrix.mulVec_mulVec]

theorem one_act [DecidableEq ι] (x : EuclideanSpace ℂ ι) : act (1 : Matrix ι ι ℂ) x = x := by
  simp [act]

theorem sum_act {K : Type*} (s : Finset K) (M : K → Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (∑ k ∈ s, M k) x = ∑ k ∈ s, act (M k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_act]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_act, ih]

/-- The conjugate transpose is the adjoint. -/
theorem inner_act_left (M : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    inner ℂ (act M x) y = inner ℂ x (act Mᴴ y) := by
  classical
  have h1 : ∀ (N : Matrix ι ι ℂ) (z : EuclideanSpace ℂ ι),
      act N z = Matrix.toEuclideanLin N z := fun N z => rfl
  rw [h1, h1, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

end KnillLaflammeQEC.AuxFwd

open KnillLaflammeQEC KnillLaflammeQEC.AuxFwd in
theorem solution {ι K α κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype K]
    [DecidableEq κ]
    (C : Submodule ℂ (EuclideanSpace ℂ ι)) (R : K → Matrix ι ι ℂ) (A : α → Matrix ι ι ℂ)
    (hR : QAlgorithms.IsKrausFamily R) (hA : IsCorrecting C R A)
    (e : κ → EuclideanSpace ℂ ι) (he : Orthonormal ℂ e)
    (hspan : Submodule.span ℂ (Set.range e) = C) :
    ∃ c : α → α → ℂ, ∀ (a b : α) (i j : κ),
      inner ℂ (e i) (QAlgorithms.act ((A a)ᴴ * A b) (e j)) = if i = j then c a b else 0 := by
  -- Theorem 3.1: each `R_r A_a` is a scalar on the code
  have hsc : ∀ a r, ∃ l : ℂ, ∀ ψ ∈ C, act (R r * A a) ψ = l • ψ := fun a =>
    ((theorem_3_1 C R).1 (A a)).mp (hA a)
  choose lam hlam using hsc
  have heC : ∀ i, e i ∈ C := fun i => hspan ▸ Submodule.subset_span (Set.mem_range_self i)
  refine ⟨fun a b => ∑ r, conj (lam a r) * lam b r, fun a b i j => ?_⟩
  -- insert `Σ_r R_r† R_r = 1`
  have h1 : inner ℂ (e i) (act ((A a)ᴴ * A b) (e j)) =
      ∑ r, inner ℂ (act (R r * A a) (e i)) (act (R r * A b) (e j)) := by
    have hone : act (A b) (e j) = act (∑ r, (R r)ᴴ * R r) (act (A b) (e j)) := by
      rw [show ∑ r, (R r)ᴴ * R r = 1 from hR, one_act]
    rw [act_mul, ← inner_act_left, hone, sum_act, inner_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [act_mul (R r)ᴴ, ← inner_act_left, ← act_mul, ← act_mul]
  have h2 : ∀ r, inner ℂ (act (R r * A a) (e i)) (act (R r * A b) (e j)) =
      conj (lam a r) * lam b r * (if i = j then 1 else 0) := by
    intro r
    rw [hlam a r _ (heC i), hlam b r _ (heC j), inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp he i j, mul_assoc]
  rw [h1, Finset.sum_congr rfl fun r _ => h2 r, ← Finset.sum_mul]
  split_ifs <;> simp
