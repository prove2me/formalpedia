-- Prove2me | solution 1 for DiazModulus.exists_algHom_of_mul_sub_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:35:07.156083+00:00
-- url     : https://prove2.me/submissions/2301ba0f-9a08-4045-9c44-831a9ee720c9

import Mathlib

open Polynomial

namespace DiazModulus

theorem exists_algHom_of_mul_sub_smul_mem_aux_unique {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
    (M : Subalgebra k A) (a : A) (ha : a ∉ M) (x : A) (c c' : k)
    (h : x * a - c • a ∈ M) (h' : x * a - c' • a ∈ M) : c = c' := by
  by_contra hne
  have hsub : (c' - c) • a ∈ M := by
    have := M.sub_mem h h'
    rw [show x * a - c • a - (x * a - c' • a) = (c' - c) • a by rw [sub_smul]; abel] at this
    exact this
  have hne' : c' - c ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  apply ha
  have := M.smul_mem hsub (c' - c)⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hne', one_smul] at this

/-- Lemma K: `xa = ε(x)a + δ(x)` with `δ(x) ∈ S₀` defines a character `ε` of `S₀`. -/
theorem exists_algHom_of_mul_sub_smul_mem {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] (M : Subalgebra k A) (a : A)
    (ha : a ∉ M) (hMa : ∀ x ∈ M, ∃ c : k, x * a - c • a ∈ M) :
    ∃ ε : M →ₐ[k] k, ∀ x : M, (x : A) * a - ε x • a ∈ M := by
  choose e he using fun x : M => hMa x x.2
  have uniq := exists_algHom_of_mul_sub_smul_mem_aux_unique M a ha
  have hmap : ∀ (c : k), e (algebraMap k M c) = c := by
    intro c
    refine (uniq _ _ _ (he _) ?_)
    simp [Algebra.algebraMap_eq_smul_one, M.zero_mem]
  let ε : M →ₐ[k] k :=
    { toFun := e
      map_one' := by
        have := hmap 1
        rwa [map_one] at this
      map_mul' := by
        intro x y
        refine uniq _ _ _ (he (x * y)) ?_
        have h := M.add_mem (M.mul_mem x.2 (he y)) (M.smul_mem (he x) (e y))
        convert h using 1
        simp only [Subalgebra.coe_mul, smul_sub, mul_sub, smul_smul, mul_smul_comm]
        rw [mul_comm (e y) (e x)]
        ring_nf
      map_zero' := by
        have := hmap 0
        rwa [map_zero] at this
      map_add' := by
        intro x y
        refine uniq _ _ _ (he (x + y)) ?_
        have h := M.add_mem (he x) (he y)
        convert h using 1
        simp only [Subalgebra.coe_add, add_mul, add_smul]
        abel
      commutes' := hmap }
  exact ⟨ε, fun x => he x⟩

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] (M : Subalgebra k A) (a : A)
    (ha : a ∉ M) (hMa : ∀ x ∈ M, ∃ c : k, x * a - c • a ∈ M) :
    ∃ ε : M →ₐ[k] k, ∀ x : M, (x : A) * a - ε x • a ∈ M :=
  DiazModulus.exists_algHom_of_mul_sub_smul_mem M a ha hMa
