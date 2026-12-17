-- Prove2me | solution 1 for GlobalTheory.JR.DenseMatch.finite_not_separable_add_C
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:34:45.448677+00:00
-- url     : https://prove2.me/submissions/fefb88bb-6ff1-4d07-859f-0bc8786d82c2

import Mathlib
set_option maxHeartbeats 400000

open Matrix MeasureTheory Filter Topology Polynomial

theorem solution {F : Type} [Field F] [CharZero F] (P : F[X]) :
    {t : F | ¬ (P + C t).Separable}.Finite := by
  classical
  by_cases hd : Polynomial.derivative P = 0
  · -- P constant
    have hP : P = C (P.coeff 0) := by
      have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero hd
      exact Polynomial.eq_C_of_natDegree_eq_zero this
    refine (Set.finite_singleton (-(P.coeff 0))).subset ?_
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    simp only [Set.mem_singleton_iff]
    by_contra hne
    apply ht
    rw [hP, ← C_add]
    have : P.coeff 0 + t ≠ 0 := fun h => hne (by linear_combination h)
    exact (Polynomial.separable_C _).2 (isUnit_iff_ne_zero.2 this)
  · let K := AlgebraicClosure F
    have hfin : {a : K | aeval a (Polynomial.derivative P) = 0}.Finite := by
      have : (Polynomial.derivative P).map (algebraMap F K) ≠ 0 := by
        simpa using hd
      refine (Polynomial.rootSet_finite (Polynomial.derivative P) K).subset ?_
      intro a ha
      simpa [Polynomial.mem_rootSet, hd] using ha
    have himg := hfin.image (fun a : K => -(aeval a P))
    refine (himg.preimage (f := algebraMap F K) (fun x _ y _ h => (algebraMap F K).injective h)).subset ?_
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    unfold Polynomial.Separable at ht
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := F) K (P + C t) (Polynomial.derivative (P + C t))] at ht
    push_neg at ht
    obtain ⟨a, h1, h2⟩ := ht
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, add_zero] at h2
    refine ⟨a, h2, ?_⟩
    simp at h1
    simp only [Set.mem_preimage]
    linear_combination -h1

