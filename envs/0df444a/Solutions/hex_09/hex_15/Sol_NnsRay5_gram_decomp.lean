-- Prove2me | solution 1 for NnsRay5.gram_decomp
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T09:25:40.671228+00:00
-- url     : https://prove2.me/submissions/81570da6-47ab-4a74-aec7-41c37b5c2241

import Mathlib
set_option autoImplicit false
open Matrix Polynomial

namespace GdecAux

theorem eigs (t : ℝ) (l : Fin 5 → ℝ)
    (hr : Multiset.map l Finset.univ.val = {3 + t, 3, -2, -2, -2}) :
    ∃ j1 j2 : Fin 5, j1 ≠ j2 ∧ l j1 = 3 + t ∧ l j2 = 3 ∧ ∀ k, k ≠ j1 → k ≠ j2 → l k = -2 := by
  have h1 : (3 + t) ∈ Multiset.map l Finset.univ.val := by rw [hr]; simp
  obtain ⟨j1, -, hj1⟩ := Multiset.mem_map.mp h1
  have hc : Finset.univ.val = j1 ::ₘ (Finset.univ.erase j1).val := by
    rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ j1)]
  have hr1 : Multiset.map l (Finset.univ.erase j1).val = {3, -2, -2, -2} := by
    rw [hc, Multiset.map_cons, hj1] at hr
    have : (3 + t) ::ₘ Multiset.map l (Finset.univ.erase j1).val = (3 + t) ::ₘ {3, -2, -2, -2} := by
      rw [hr]; rfl
    exact Multiset.cons_inj_right _ |>.mp this
  have h2 : (3:ℝ) ∈ Multiset.map l (Finset.univ.erase j1).val := by rw [hr1]; simp
  obtain ⟨j2, hj2m, hj2⟩ := Multiset.mem_map.mp h2
  have hj2m' : j2 ∈ Finset.univ.erase j1 := hj2m
  have hne : j2 ≠ j1 := (Finset.ne_of_mem_erase hj2m')
  have hc2 : (Finset.univ.erase j1).val = j2 ::ₘ ((Finset.univ.erase j1).erase j2).val := by
    exact (Multiset.cons_erase hj2m).symm
  have hr2 : Multiset.map l ((Finset.univ.erase j1).erase j2).val = {-2, -2, -2} := by
    rw [hc2, Multiset.map_cons, hj2] at hr1
    have : (3:ℝ) ::ₘ Multiset.map l ((Finset.univ.erase j1).erase j2).val = (3:ℝ) ::ₘ {-2, -2, -2} := by
      rw [hr1]; rfl
    exact Multiset.cons_inj_right _ |>.mp this
  refine ⟨j1, j2, hne.symm, hj1, hj2, ?_⟩
  intro k hk1 hk2
  have hk : k ∈ (Finset.univ.erase j1).erase j2 := by simp [hk1, hk2]
  have : l k ∈ Multiset.map l ((Finset.univ.erase j1).erase j2).val :=
    Multiset.mem_map_of_mem l hk
  rw [hr2] at this
  simpa using this

end GdecAux

namespace GdecAux
theorem main (t : ℝ) (ht : 0 ≤ t) (A : Matrix (Fin 5) (Fin 5) ℝ) (hsym : Aᵀ = A)
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C (3 + t)) * (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C (-2)) ^ 3) :
    ∃ a c : Fin 5 → ℝ, (∑ i, a i ^ 2 = 5 + t) ∧ (∑ i, c i ^ 2 = 5) ∧ (∑ i, a i * c i = 0) ∧
      ∀ i j, A i j + (if i = j then 2 else 0) = a i * a j + c i * c j := by
  have hA : A.IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hsym j) i).symm
  set l : Fin 5 → ℝ := hA.eigenvalues with hl
  set v : Fin 5 → Fin 5 → ℝ := fun j i => hA.eigenvectorBasis j i with hv
  have hO : ∀ j k, ∑ i, v j i * v k i = if j = k then 1 else 0 := by
    intro j k
    have := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal j k
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
    simpa [hv, mul_comm] using this
  have hP : ∀ x y : Fin 5 → ℝ, ∑ j, (∑ i, v j i * x i) * (∑ i, v j i * y i) = ∑ i, x i * y i := by
    intro x y
    have := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
    simpa [hv, mul_comm] using this
  have hE : ∀ j i, ∑ k, A i k * v j k = l j * v j i := by
    intro j i
    have := congrFun (hA.mulVec_eigenvectorBasis j) i
    simpa [hv, hl, Matrix.mulVec, dotProduct] using this
  have hrec : ∀ (x : Fin 5 → ℝ) (i : Fin 5), x i = ∑ j, (∑ k, v j k * x k) * v j i := by
    intro x i
    have := hP x (Pi.single i 1)
    simp [Pi.single_apply] at this
    rw [← this]
  -- A i j = ∑ k, l k * v k i * v k j
  have hAij : ∀ i j, A i j = ∑ k, l k * (v k i * v k j) := by
    intro i j
    have h := hrec (fun m => A i m) j
    -- A i j = ∑ k (∑ m v k m * A i m) * v k j
    have : ∀ k, ∑ m, v k m * A i m = l k * v k i := by
      intro k
      rw [← hE k i]
      exact Finset.sum_congr rfl fun m _ => by ring
    simp only [this] at h
    rw [h]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hδ : ∀ i j, (if i = j then (1:ℝ) else 0) = ∑ k, v k i * v k j := by
    intro i j
    have := hP (Pi.single i 1) (Pi.single j 1)
    simp [Pi.single_apply] at this
    rw [this]; exact if_congr eq_comm rfl rfl
  -- eigenvalues
  have hroots := hA.roots_charpoly_eq_eigenvalues
  have hr : Multiset.map l Finset.univ.val = {3 + t, 3, -2, -2, -2} := by
    have h2 : A.charpoly.roots = {3 + t, 3, -2, -2, -2} := by
      rw [hchar, Polynomial.roots_mul, Polynomial.roots_mul, Polynomial.roots_pow]
      · rw [Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
        have : (3:ℕ) • ({-2} : Multiset ℝ) = {-2, -2, -2} := by
          simp [Multiset.insert_eq_cons, Multiset.nsmul_cons]
          rfl
        rw [this]; rfl
      · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
      · exact mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
          (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
    rw [hroots] at h2
    simpa using h2
  obtain ⟨j1, j2, hne, e1, e2, e3⟩ := eigs t l hr
  have ht5 : 0 ≤ 5 + t := by linarith
  refine ⟨fun i => Real.sqrt (5 + t) * v j1 i, fun i => Real.sqrt 5 * v j2 i, ?_, ?_, ?_, ?_⟩
  · have := hO j1 j1
    simp only [if_true] at this
    simp only [mul_pow, ← Finset.mul_sum, Real.sq_sqrt ht5]
    have h' : ∑ i, v j1 i ^ 2 = 1 := by rw [← this]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h']; ring
  · have := hO j2 j2
    simp only [if_true] at this
    simp only [mul_pow, ← Finset.mul_sum, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    have h' : ∑ i, v j2 i ^ 2 = 1 := by rw [← this]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h']; ring
  · have := hO j1 j2
    rw [if_neg hne] at this
    have h' : ∑ i, (Real.sqrt (5 + t) * v j1 i) * (Real.sqrt 5 * v j2 i)
        = Real.sqrt (5 + t) * Real.sqrt 5 * ∑ i, v j1 i * v j2 i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h', this]; ring
  · intro i j
    have hd : (if i = j then (2:ℝ) else 0) = 2 * (if i = j then (1:ℝ) else 0) := by split_ifs <;> simp
    rw [hAij, hd, hδ, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hs : ∑ k, (l k * (v k i * v k j) + 2 * (v k i * v k j))
        = ∑ k, (l k + 2) * (v k i * v k j) := Finset.sum_congr rfl fun k _ => by ring
    rw [hs, Finset.sum_eq_add j1 j2 hne]
    · rw [e1, e2]
      have s1 := Real.mul_self_sqrt ht5
      have s2 := Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 5)
      show _ = Real.sqrt (5 + t) * v j1 i * (Real.sqrt (5 + t) * v j1 j) + Real.sqrt 5 * v j2 i * (Real.sqrt 5 * v j2 j)
      have : Real.sqrt (5 + t) * v j1 i * (Real.sqrt (5 + t) * v j1 j) = (Real.sqrt (5 + t) * Real.sqrt (5 + t)) * (v j1 i * v j1 j) := by ring
      have h2 : Real.sqrt 5 * v j2 i * (Real.sqrt 5 * v j2 j) = (Real.sqrt 5 * Real.sqrt 5) * (v j2 i * v j2 j) := by ring
      rw [this, h2, s1, s2]; ring
    · intro k _ hk
      rw [e3 k hk.1 hk.2]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
end GdecAux

theorem solution (t : ℝ) (ht : 0 ≤ t) (A : Matrix (Fin 5) (Fin 5) ℝ) (hsym : Aᵀ = A)
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C (3 + t)) * (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C (-2)) ^ 3) :
    ∃ a c : Fin 5 → ℝ, (∑ i, a i ^ 2 = 5 + t) ∧ (∑ i, c i ^ 2 = 5) ∧ (∑ i, a i * c i = 0) ∧
      ∀ i j, A i j + (if i = j then 2 else 0) = a i * a j + c i * c j :=
  GdecAux.main t ht A hsym hchar
