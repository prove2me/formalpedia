-- Prove2me | solution 1 for DetSupportRank.DeterminantSupport.claim_3_5
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-01T09:02:12.975591+00:00
-- url     : https://prove2.me/submissions/7d4b55b0-6d88-4123-9abe-8eabae3823ac

import Definitions.hex_4c.hex_76.Def_DetSupportRank_DeterminantSupport_DegreeVarieties

noncomputable section
open scoped BigOperators
namespace DetSupportRank.DeterminantSupport
attribute [local instance] Classical.propDecidable Classical.decEq

theorem c35_shift {K : Type*} [Field K] {d m N : ℕ}
    (f : MvPolynomial (Fin d × Fin m) K) (a b : Fin N → Fin d → ℕ)
    (h : DegreeRelation f a b) (c : Fin d → ℕ) :
    DegreeRelation f (fun i => a i + c) (fun i => b i + c) := by
  obtain ⟨e, A, hA, k, hk⟩ := h
  refine ⟨e, A, ?_, k, hk⟩
  intro i j
  have : (fun t => (((a (e.symm j) + c) t : ℕ) : ℤ) - (((b i + c) t : ℕ) : ℤ))
      = (fun t => ((a (e.symm j) t : ℕ) : ℤ) - ((b i t : ℕ) : ℤ)) := by
    funext t; simp only [Pi.add_apply]; push_cast; ring
  simpa [this] using hA i j

theorem c35_dot_add {d : ℕ} (a c : Fin d → ℕ) (y : Fin d → ℂ) :
    degreeDot (a + c) y = degreeDot a y + degreeDot c y := by
  unfold degreeDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]; push_cast; ring

theorem c35_part1 {K : Type*} [Field K] {d m : ℕ}
    (f : MvPolynomial (Fin d × Fin m) K) (r : ℕ) (hr : 2 ≤ r) :
    degreeVariety f r ⊆ degreeVariety f (r - 1) := by
  intro y hy N a b hR
  by_cases hy0 : ∀ t, y t = 0
  · have h0 : ∀ v : Fin d → ℕ, degreeDot v y = 0 := by
      intro v; unfold degreeDot; simp [hy0]
    simp only [h0]
  push Not at hy0
  obtain ⟨t, ht⟩ := hy0
  set α : Fin N → ℂ := fun i => degreeDot (a i) y
  set β : Fin N → ℂ := fun i => degreeDot (b i) y
  let P : Polynomial ℂ := ∑ i, ((Polynomial.X + Polynomial.C (α i)) ^ r
      - (Polynomial.X + Polynomial.C (β i)) ^ r)
  have hroot : ∀ n : ℕ, P.IsRoot ((n : ℂ) * y t) := by
    intro n
    have hrel := hy N _ _ (c35_shift f a b hR (Pi.single t n))
    have hs : degreeDot (Pi.single t n) y = (n : ℂ) * y t := by
      unfold degreeDot
      rw [Finset.sum_eq_single t]
      · simp
      · intro u _ hu; simp [Pi.single_apply, hu]
      · simp
    simp only [c35_dot_add, hs] at hrel
    simp only [P, Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    simpa [α, β, add_comm] using hrel
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℂ) * y t)
    · intro n1 n2 h
      have := mul_right_cancel₀ ht h
      exact_mod_cast this
    · intro n; exact hroot n
  have hc := congrArg (fun p => Polynomial.coeff p 1) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_sub,
    Polynomial.coeff_X_add_C_pow, Polynomial.coeff_zero, Finset.sum_sub_distrib] at hc
  rw [sub_eq_zero, Nat.choose_one_right] at hc
  have hr0 : ((r : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [← Finset.sum_mul, ← Finset.sum_mul] at hc
  simpa [α, β] using mul_right_cancel₀ hr0 hc

theorem c35_part2 {K : Type*} [Field K] {d m : ℕ}
    (f : MvPolynomial (Fin d × Fin m) K)
    (hml : SetMultCost.IsSetMultilinearOn Prod.fst Finset.univ f) :
    degreeVariety f 1 ⊆ subsetHyperplane Finset.univ := by
  intro y hy
  have hrel : DegreeRelation f (fun _ : Fin 1 => fun _ : Fin d => 1)
      (fun _ : Fin 1 => fun _ : Fin d => 0) := by
    refine ⟨Equiv.refl _, Matrix.of fun _ _ => f, ?_, 1, ?_⟩
    · intro i j e he
      funext u
      have h1 := hml e he u
      simp only [Finset.mem_univ, if_true] at h1
      unfold monomialDegree
      simp only [Finsupp.sum]
      rw [Finset.sum_apply]
      simp only [Nat.cast_one, Nat.cast_zero, sub_zero]
      have h2 := congrArg (fun z : ℕ => (z : ℤ)) h1
      simp only [Finsupp.sum, Nat.cast_sum, Nat.cast_one] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Matrix.of_apply, rowWeight, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    · simp [Matrix.det_unique]
  have := hy 1 _ _ hrel
  simpa [degreeDot, subsetHyperplane] using this

end DetSupportRank.DeterminantSupport

open DetSupportRank.DeterminantSupport in
theorem solution {K : Type*} [Field K] {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (f : MvPolynomial (Fin d × Fin m) K) (hf : f ≠ 0)
    (hml : SetMultCost.IsSetMultilinearOn Prod.fst Finset.univ f) :
    (∀ r : ℕ, 2 ≤ r → degreeVariety f r ⊆ degreeVariety f (r - 1)) ∧
    degreeVariety f 1 ⊆ subsetHyperplane Finset.univ :=
  ⟨fun r hr => c35_part1 f r hr, c35_part2 f hml⟩
